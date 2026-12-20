use a_engine::{Board, PIECES, Piece, movegen::placements};

const BASELINE: &str = "b3405051b8c2e7159b6413bbe4f7346de913eec6";
const TERRAIN_COUNT: u32 = 3_000;
const EXPECTED_PLACEMENTS: u32 = 514_569;
const FIXTURE: &[u8] = include_bytes!("fixtures/movegen-b340505.bin");

type PlacementKey = [(i8, i8); 4];

fn take<const N: usize>(input: &mut &[u8]) -> [u8; N] {
    let (head, tail) = input
        .split_at_checked(N)
        .expect("truncated movegen regression fixture");
    *input = tail;
    head.try_into().unwrap()
}

fn terrain(seed: u64) -> Board {
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut board = Board::default();
    for column in &mut board.cols {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        *column = state & ((1_u64 << 18) - 1);
    }
    board
}

fn placement_key(mut cells: PlacementKey) -> PlacementKey {
    cells.sort_unstable();
    cells
}

fn actual_placements(board: &Board, piece: Piece) -> Vec<PlacementKey> {
    let mut keys: Vec<_> = placements(board, piece)
        .into_iter()
        .map(|placement| placement_key(placement.state.cells()))
        .collect();
    keys.sort_unstable();
    keys.dedup();
    keys
}

fn decode_placement(input: &mut &[u8]) -> PlacementKey {
    let encoded = take::<5>(input);
    let mut padded = [0_u8; 8];
    padded[..5].copy_from_slice(&encoded);
    let packed = u64::from_le_bytes(padded);
    std::array::from_fn(|index| {
        let cell = (packed >> (index * 10)) & 0x3ff;
        ((cell >> 6) as i8, (cell & 0x3f) as i8)
    })
}

// Slow exhaustive regression. It is excluded from normal `cargo test` by the
// `slow-movegen-regression` required feature.
#[test]
fn placements_match_pre_optimization_corpus() {
    let mut fixture = FIXTURE;
    assert_eq!(take::<8>(&mut fixture), *b"TMGSET01");
    assert_eq!(
        std::str::from_utf8(&take::<40>(&mut fixture)).unwrap(),
        BASELINE
    );
    assert_eq!(u32::from_le_bytes(take::<4>(&mut fixture)), TERRAIN_COUNT);
    assert_eq!(usize::from(take::<1>(&mut fixture)[0]), PIECES.len());
    assert_eq!(
        u32::from_le_bytes(take::<4>(&mut fixture)),
        EXPECTED_PLACEMENTS
    );

    let mut total = 0_u32;
    for seed in 0..u64::from(TERRAIN_COUNT) {
        let board = terrain(seed);
        for piece in PIECES {
            let count = usize::from(u16::from_le_bytes(take::<2>(&mut fixture)));
            let expected: Vec<_> = (0..count).map(|_| decode_placement(&mut fixture)).collect();
            assert!(
                expected.windows(2).all(|pair| pair[0] < pair[1]),
                "fixture is not a sorted set at seed {seed}, piece {piece:?}"
            );

            let actual = actual_placements(&board, piece);
            if actual != expected {
                let missing: Vec<_> = expected
                    .iter()
                    .copied()
                    .filter(|key| actual.binary_search(key).is_err())
                    .collect();
                let added: Vec<_> = actual
                    .iter()
                    .copied()
                    .filter(|key| expected.binary_search(key).is_err())
                    .collect();
                panic!(
                    "seed {seed}, piece {piece:?} differs from pre-212dafb baseline {BASELINE}: \
                     missing {} {missing:?}; added {} {added:?}",
                    missing.len(),
                    added.len()
                );
            }
            total += u32::try_from(actual.len()).unwrap();
        }
    }

    assert!(
        fixture.is_empty(),
        "{} trailing fixture bytes",
        fixture.len()
    );
    assert_eq!(total, EXPECTED_PLACEMENTS);
}
