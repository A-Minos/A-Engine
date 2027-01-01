# A-Engine

A-Engine 是一个 Rust 编写的 TETR.IO Season 2 Tetra League（All-Mini+）规则引擎。你可以用它枚举一手棋的所有落点、找出对应的按键路径，也可以按时间戳重放输入，模拟从方块出生到双方攻击结算的过程。

原生程序和浏览器中的 WebAssembly 模块共用同一套规则。运行时依赖仅有 `serde` 和 `smallvec`。

## 快速开始

将 A-Engine 放在你的 Rust 项目旁边，在项目的 `Cargo.toml` 中添加：

```toml
[dependencies]
a-engine = { path = "../A-Engine" }
```

### 从落点找按键

下面的例子从空场开局，找出一个贴左墙的落点，打印每次操作后的方块姿态，再结算这一手。

```rust
use a_engine::{Game, Time, input_path};

fn main() {
    let mut game = Game::new(42);
    let mv = game
        .legal_moves()
        .into_iter()
        .find(|mv| {
            let cells = mv.placement().state.cells();
            !mv.uses_hold() && cells.iter().any(|&(x, _)| x == 0)
        })
        .expect("空场可达左墙");

    let path = input_path(&game, mv).unwrap();
    for (key, state) in path.keys.iter().zip(&path.states) {
        println!("{key:?} → {:?}", state.cells());
    }

    game.apply_move(mv, Time::from_logic_frame(1)).unwrap();
}
```

棋盘宽 10 格、高 40 格，左下角为 `(0, 0)`。`Game::legal_moves()` 同时考虑当前块和可用的 Hold 分支。在 All-Mini+ 下，同样的四个格子可能因最后一次旋转得到不同的 Spin 判定，进而影响攻击和 B2B。引擎会保留这些不同的走法。

`input_path` 按离散动作数求最短路径：横移一格、软降一行、旋转一次各算一步。`keys` 和 `states` 一一对应，包含实际用到的 Hold 和最后的硬降。若关心按住方向键多久能到墙，或某个时刻能否完成锁定，请用实时模拟。

### 按时间戳模拟输入

`RealtimeGame` 接收按下和松开事件。下面在第一个逻辑帧按下硬降，并读取锁定结果。

```rust
use a_engine::Time;
use a_engine::realtime::{Handling, InputEvent, InputKey, KeyEdge, RealtimeGame, RuntimeEvent};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut game = RealtimeGame::new(42, Handling::default())?;
    let events = game.input(InputEvent {
        at: Time::from_logic_frame(1),
        key: InputKey::HardDrop,
        edge: KeyEdge::Down,
    })?;

    for event in events {
        if let RuntimeEvent::Locked { placement, .. } = event {
            let state = placement.state;
            println!("{:?} 锁定在 {:?}", state.piece, state.cells());
        }
    }
    Ok(())
}
```

一个逻辑帧为 1/60 秒（50 tick），一个回放子帧为 5 tick。同一时间戳的输入按调用顺序处理。空闲帧也要调用 `advance_to` 推进重力和锁定计时，并处理它返回的事件。

天梯基础重力从 `0.02G` 开始。第 7201 个逻辑帧起，每帧结算完下落、锁定和出块后，重力增加 `0.0035 / 60`，到第 14400 帧约为 `0.44G`。Hold 和出块沿用本局重力。`RealtimeGame::restore` 从快照的 `now` 和 `gravity` 继续累加。`ReplayInput` 将 `ReplayHandling::gravity` 作为开局值，按同一时间表递增。

`Handling` 可配置 DAS、ARR、DCD、SDF 和 `may_20g`。开启 May20G 并按住无限软降时，成功横移或换入新块会在同一时间戳落到支撑。初始输入设置支持 `irs = Off`、`ihs = Off`。浏览器接入时，由应用提供 WASM 绑定、键盘映射和棋盘渲染。

### 枚举最早首锁

`RealtimeGame::first_locks()` 从一个实时快照出发，为每个可达的「方块、四格、Spin、是否用过 Hold」组合返回一条最早首锁路径。`state` 是实际锁定姿态，`at` 是绝对时间，`inputs` 包含全部按下和松开事件。每条路径都从原快照开始，执行时选一条：

```rust
use a_engine::realtime::{Handling, RealtimeGame, RuntimeEvent};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut game = RealtimeGame::new(42, Handling::default())?;
    let locks = game.first_locks();
    let target = locks.iter().find(|l| l.used_hold).unwrap();
    for &event in &target.inputs {
        for result in game.input(event)? {
            if let RuntimeEvent::Locked { at, placement, .. } = result {
                assert_eq!((at, placement.state, placement.spin),
                           (target.at, target.state, target.spin));
            }
        }
    }
    Ok(())
}
```

搜索采用绝对回放子帧网格（每 5 tick 一次），同一时间戳内允许任意有限次有序操作。起点在网格之间时，已按住的键持续到第一个输入或帧末。它使用实时引擎支持的全部 Handling，包括有限软降和安全锁。搜索期间假定没有外部输入和网络事件。已用过 Hold 的快照沿用该标记。

`first_locks_until(deadline)` 接受包含端点的绝对截止时刻，返回截至该时刻的最早结果。搜索比较满蓄转到达入口或向下踢墙起点的最早时间，以及动态重力首次允许瞬降的时间。两者都晚于截止时刻时即可跳过该落点。复杂高栈可能需要长时间等待才能避开强制锁定，实时决策可以按剩余时间选择截止时刻。

批量查询可以在循环外创建 `a_engine::realtime::FirstLockTable::default()`。每次调用 `game.first_locks_into(deadline, &mut table)` 都会重写整张表，用 `table.iter()` 读取结果。每个结果的 `inputs` 是已生成的 `&[InputEvent]`，各盘复用底层数组的容量。需要保留各条路径的所有权时可用前两个接口。

出生区域空旷时，搜索按列求出直落高度。七种当前块各有八种 Hold 分支配置（七种换入块或本次已用过 Hold），在编译时映射到 36 种直落指法。换入块使用整段按键，当前块直接取后缀。例如「Hold、左、左、顺转、硬降」的后缀也能完成「左、顺转、硬降」。靠墙时需要先旋转才能平移的列保留原顺序。每盘重新计算落点，写入本次的绝对时间戳和额外路径。迭代时直接读取完整结果。

钻洞时，搜索先反推最后一次平移或旋转。短路径进不去，就继续沿横移、踢墙和瞬降反推。相同原点的合法朝向可以原地互转，最后一按决定 Spin，因此中间只需记录原点。若起手允许瞬降，[同拍入口](experiments/first-lock/Ingress.lean)全部低于出生行、又都接不到从上方直落的支撑，就至少要等一次重力结算。此时可以从井沿蓄转离开支撑，逐键验证下一拍入洞的路径。

无限软降、起手允许瞬降且重力至多 3G 时，还可以再反推一拍。自然下落即使蓄满转也至多跨两行，软降则会直接落到支撑。搜索据此向上检查空中的两行和支撑上方的整段通路，再反推这一拍内的全部操作。如果仍接不到出生行或直落支撑，最早入井时间就至少是第 2 拍。同一分支上，另一个落点的全部末击起点都在原闭包内时，可以沿用这个时间下界。

有限软降可以分段蓄转。每段取重力落距和 0.05 格保底值中的较大者，乘以 SDF 后加上蓄转的额外落距。搜索先尝试每帧连续蓄转，落距不足时再拆分，按最后一段还差的高度选转数。若舍入可能影响最早到达时间，搜索从帧内各个可能的切点出发，按实时引擎的舍入规则计算每拍最多能落到哪一行。

窄井里也可以借相邻列下降并蓄转，最后一段开始前移回，或用一对互逆的水平踢墙。搜索把藏在阻挡下的最高入口、额外落点的等价朝向和向下踢墙的起点一起考虑。上方净空足够时，可以跳过中间的空中层，直接从最早可能到达的入口展开。同一分支里，若几个落点在同一拍从同一原点出井，它们可以共用已验证的飞行按键，再分别接上换向、横移、旋转和硬降。有限软降还会尝试从前一拍已到达的原点进井，补一段蓄转软降到支撑，整条路径通过实时引擎验证后才采用。

基础重力在 0.5G 及以下时，SDF 7 和 27 的单拍满蓄转软降分别正好落 2 格和 3 格。整格步长保留格内相位。对于从零蓄转出发、途中没有瞬降的方块，若单靠软降每拍至多落一格，却用更少的拍数穿过出生区到达堆顶，就能确定累计旋转已超过 30 次，此后的踢墙也会保留相位。

例如开启 May20G、SDF 40 时，基础重力达到 0.5G 的帧界就可以触发瞬降。搜索可以提前对齐并按住软降，在帧界横移最后一列。`shelf-40` 的 L 和换入的 I 在帧界各多一个落点，L 进入另一个洞口还需要一拍。

高堆和移动后的方块从当前姿态展开。即使出块行有障碍，通往某个入口的竖列也可能畅通。搜索从井口反查横移路线，找出两种朝向都能通过的转向点，先横移、原地转向，再沿这条竖列下降。[起飞前的对齐证明](experiments/first-lock/Charge.lean)核对这段按松键：高度、历史最低点和时钟保持不变，横移和旋转都计入锁定重置，只有旋转计入蓄转。

遇到重力跨越 20G 时，搜索按每个切点的规则判定横移和 Hold 是否立即落到底。恢复快照时，当前蓄转决定下落速度，累计旋转次数决定踢墙能否重置小数高度；刷新历史最低点后仍保留累计旋转次数。

安全锁还剩一步时，对于当下就能进入的落点，搜索先完成横移和旋转，再按实际重力推进一拍。若方块已自然锁定，就用松键标记这一拍；其余路径在这一拍硬降。空中的初始 Spin 可能被下落清除。`window-safe-s` 覆盖了这两种锁法，两个分支共 220 个首锁。

在时间下界找到实际路径的落点直接写入结果表。其余目标按最早可能到达的拍数分组。反推表按剩余拍数共享后缀，开头几层再加入起始高度、瞬降许可和重置次数的约束。目标变化、安全锁到期或重力上界改变时重新计算。末次等待用 64 位掩码同时反推所有蓄转档位，区分仍可重置、已用完重置和锁定延迟即将到期三种情况。

精确搜索先试窗口内最早可行的一拍，再按最早可能完成的时刻分桶，一次搜索余下的区间。状态仍按实际输入时刻去重。跨越多拍的等待可能先给出较晚的自然锁；等更早的桶都排空后才能采纳它。`window-forced` 在第 3 拍跨入软降 20G，先发现第 6 拍的自然锁，最早路径在第 5 拍。`climb-L` 在第 451 拍新增 12 个落点，第 452 拍仍有 126 个，第 453 拍再新增 7 个。

### 批量搜索与计时

只关心落点集合时，用 `geometry(board, spawn)` 获取去重后的四格位置，或用 `landings(board, spawn)` 区分 Spin。两种结果都支持 `len()` 和 `iter()`。传入 `game.active()` 可保留 Clutch 抬升或移动后的起点。引擎根据出生净空自动选择 32 位或 64 位列位图。相同四格的等价朝向在位图中统一表示；若需要最短操作对应的朝向、步数和稳定顺序，用 `Game::legal_moves()`。

`RealtimeGame::timed_moves()` 用当前时钟、实际重力和小数高度计算每个动作的首锁耗时下界 `lower_bound`。当前块沿用已有的下落进度，Hold 换入的方块从出生进度 0.96 格开始。如果第一步必须踢墙，搜索还会根据累计旋转次数判断这次踢墙是否会把进度重置为 0.1 格。

树内搜索可用 `Game::timed_moves(may_20g)`，它按新块的出生进度和最近一次锁定时的天梯重力计算。单独分析开局低重力下的一个分支，可用 `timed_landings(board, spawn, hold, may_20g)`，按四格、Spin 和耗时下界遍历。以下示例选择一个当拍就能执行的动作：

```rust
use a_engine::{Duration, realtime::{Handling, RealtimeGame}};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let handling = Handling {
        sdf: 41.0,
        may_20g: true,
        safelock: false,
        ..Handling::default()
    };
    let mut runtime = RealtimeGame::new(42, handling)?;
    let candidates = runtime.timed_moves()
        .into_iter()
        .filter(|m| m.lower_bound == Duration::ZERO)
        .map(|m| m.action);
    let inputs = runtime.timed_input_paths(candidates)
        .flatten()
        .next()
        .expect("空场可当拍锁定");
    for event in inputs {
        runtime.input(event)?;
    }
    assert_eq!(runtime.game().pieces_placed(), 1);
    Ok(())
}
```

时间模型采用 SDF ∞（41）、关闭安全锁，同一回放子帧内允许任意有限次有序输入。每拍里，超过 30 次的旋转每次增加 0.05 格落距，最多增加 1.65 格。搜索按这个步长和逐帧变化的重力估算能带到下一个洞口的小数进度。普通几何搜索与离散最短路径独立于这套计时假设。

`timed_input_path` 从当前实时状态恢复按键，沿用该块的历史最低点、旋转加速和锁定重置计数。引擎沿候选路线逐段计算小数高度。遇到需要连续转弯的路线时，后面的洞口会影响前面各段的输入时刻和补转次数。需要多转一次时，引擎可以经过第三个朝向，把一次原地旋转拆成两次。横移贴底会保留小数高度；踢墙可能重置它。

若无限软降会提前锁定，引擎会尝试用自然重力落到支撑上，留出下一次操作的机会。如果第二拍要在历史最低点或更高处落一格再横移或旋转，搜索会检查第一拍和攀升途中至少要积累多少转。若这些转数也会触发提前锁定，引擎会尝试给第一段下落多留一拍，降低接触支撑时的速度。

引擎试跑按键，确认首锁时间、四格、Hold 和 Spin 后返回绝对时间戳事件。请在子帧边界调用，按原顺序执行，保留同一时刻按下又松开的事件：这些事件会切分重力计算，影响舍入结果。返回 `None` 表示这次未找到通过验证的路径；可继续尝试其他候选。

如果沿首选路线和其他最后一步都赶不上下界，引擎会尝试从更早的位置换路。即使两条路线在同一时刻到达相同姿态，小数高度、旋转加速和锁定重置状态也可能不同。窄槽里还可以用一对能回到原姿态的踢墙旋转来积累转数。

同一实时状态下要试多个目标时，把 `LegalMove` 序列传给 `runtime.timed_input_paths(moves)`。迭代器按输入顺序逐个返回 `Option<Vec<InputEvent>>`，保留重复目标，失效的动作返回 `None`。当前块和 Hold 分支各自按需搜索，同一分支的目标共享已探索的备选路线。可以像上例那样找到可用路径就停止，也可以用 `.collect::<Vec<_>>()` 保留所有结果。每条路径都从同一状态出发，执行时选其中一条。

`RealtimeGame::receive_ige` 按来包顺序记录垃圾，每包从自身确认时刻起独立等待 20 帧。抵消按当前队列顺序进行，包含尚未确认的来包。未消行落锁时，已激活的包按顺序进场，最多 8 行；剩余已激活的包排在本次跳过的包之前。读取快照时以队列顺序为准，包编号用于跟踪身份。

## 其他入口

| 用途 | 接口 |
| --- | --- |
| 分析指定棋盘上的单个块 | `placements(&board, piece)` 枚举从出生位置可达的落点 |
| 为 AI 提供玩家可见信息 | `Game::public_state_v2()` 返回公开盘面、预览队列、袋信息和待接收垃圾 |
| 模拟双人对局 | `Match` 按双方时钟结算攻击、抵消、垃圾入场和胜负 |

## 验证

```sh
cargo test --locked
cargo test --locked --release --features slow-movegen-regression
cargo build --locked --target wasm32-unknown-unknown
```

[实时规则测试](tests/realtime_rules.rs)核对官方客户端 31 个场景的 374 个子帧检查点，并覆盖重力增长起点、长局软降和跨帧首锁。可选的[落点回归测试](tests/movegen_regression.rs)覆盖 3,000 个地形和全部 7 种方块，比较优化前后的落点集合。

[首锁参考模型](experiments/first-lock/Start.lean)在 Lean 4.8 中证明了有限状态搜索的正确性、最优性、完备性和不可达判据。模型用整数实现逐次二进制浮点舍入。每段重力之前的自动横移可以展开成同拍显式操作，按键恢复时松开方向键即可消除额外重复。Rust 使用时序下界、逆向搜索和真实转移来加速求解。[结果检查器](experiments/first-lock/Check.lean)独立验证 Rust 按键，完整闭包模式还检查每个后继和报告中缺失的落点。

```sh
# LEAN 可指定 Lean 4.8 可执行文件；FIRST_LOCK_PROBE 指向本地离线客户端探针
bash experiments/first-lock/verify.sh lean
bash experiments/first-lock/verify.sh replay
bash experiments/first-lock/verify.sh bench
```

`lean` 编译模型、核查核心定理的公理清单并检查小状态空间的完整 Rust 菜单。[内核实例](experiments/first-lock/Kernel.lean)直接读入本次运行生成的 `closure-spin` 快照与路径，对有普通锁、Mini 和 Hold 撞顶的局面用 `decide` 证明整张菜单与参考搜索一致。`replay` 对差分集逐条执行 Rust、Lean 和本地官方核心，覆盖全部 56 种直落配置，以及同一洞口在无限和有限软降下的最早路径。批量检查器使用同一份 Lean 4.8 发行版的 `leanc` 编译，分别统计首锁路径、完整闭包和限时闭包。

Lean 检查器在 `replay` 中默认同时处理 8 张菜单，`lean` 和 `check` 默认每次处理 1 张。用 `FIRST_LOCK_JOBS` 设置并发菜单数（正整数），用 `LEAN_NUM_THREADS` 设置各菜单共享的计算线程池大小。例如 `FIRST_LOCK_JOBS=2 LEAN_NUM_THREADS=4 bash experiments/first-lock/verify.sh replay`。大状态空间可先降低菜单并发数以节省内存。串行复核已生成的语料可用 `FIRST_LOCK_JOBS=1 LEAN_NUM_THREADS=0 target/first-lock/validate < target/first-lock/replay.jsonl`。

`bench` 在 48 个种子各取 4 个不同堆高的实战盘面，测量 SDF 5、默认 6、20、39、40 和无限软降。SDF 40 还对照 May20G 开关，并在第 7200 帧末拍用 0.4999G、0.49996G 和 0.5G 分别覆盖下一帧仍低于阈值、下一帧跨线、当前已达阈值。

每组先核对几何全集并试跑所有按键，再用单线程 release 构建交替测量 `first_locks`（独立路径）、`first_locks_into`（复用表）和 `+iter`（生成后逐条读取结果并借用按键切片）。无限软降另测 `timed_moves` 加 `timed_input_paths`。复用表的计时包含每轮建表和释放，轮内 192 盘共享存储空间。每盘重新搜索，计入两分支的所有结果和按键生成，统计 21 轮每盘平均耗时的中位数。逐键回放在计时前完成。

`straight` 从这 192 盘中选取当前块和换入块都只有直落的 161 盘，每轮遍历 500 遍，取 25 轮每盘平均耗时的中位数。`climb-*` 逐盘测量六个高堆关卡，各取 11 次调用的中位数。两者都使用 `first_locks_into`。

有 Teronya `experiments/sdf-timing/worst-menu` 生成的 `branches.jsonl` 和 `menus.jsonl` 时，可用下列命令对 11,576 个实战出生局面逐档测量 `first_locks_into`。每盘保留原始重力、出生高度、软降按键和 May20G 设置，关闭安全锁。SDF 5 至 40 和无限软降各核对 560,890 个落点的四格、Spin、Hold，逐键回放到报告的首锁时刻；无限软降另对照冻结客户端的最早时间。计时口径与 `bench` 的复用表相同。

尾延迟单独逐盘计时。每档按语料原顺序遍历 11 轮，合并 37 档的 4,711,432 次调用，按最近秩统计 P99、P99.9。最慢盘先取每个局面在每档的 11 次中位数，再报告其中的最大值、SDF 和从 0 开始的局面编号。

```sh
TIMING_CORPUS=/path/to/worst-menu-final cargo test --release --locked \
  --lib movegen::timed::compare_menus -- --ignored --nocapture --test-threads=1
```

用 `bash experiments/first-lock/verify.sh check < queries.jsonl` 可独立核对自己的快照。每行是 `{"snapshot": …, "deadline": 50}`，其中 `snapshot` 为 `RealtimeGame::snapshot()` 的 JSON，`deadline` 为绝对 tick，省略时检查整个剩余时钟。检查器优先尝试几何和时间证书，必要时枚举状态。枚举中一旦发现漏报或能更早锁定的落点，就报告该次锁定的 tick、方块、四格坐标、Spin 和 Hold 标记。复杂长局的状态表可能消耗大量内存和时间，建议先选短窗口。

每张通过检查的菜单都带有同一份 [Lean 证明 `Verified`](experiments/first-lock/Check.lean)。它把输入快照对应的模型、Rust 返回的按键和本次截止时刻关联起来，保证结果无重复，且各个时刻列出的落点与参考搜索的最早解一致。批量输出按查询范围分组：

- `full`：整张菜单的落点、Spin、Hold、最早时间、实际按键以及其余结果不可达。
- `bounded`：同样的保证覆盖传入的截止时刻，含端点。

[高度证明](experiments/first-lock/Height.lean)用间距为 $2^{-20}$ 格的二进制格点包住浮点舍入，证明带足够余量的高度在旋转、下落和换块后仍保留该余量。[几何闭包](experiments/first-lock/Spatial.lean)由此覆盖整个剩余时钟。[空中时间证书](experiments/first-lock/Flight.lean)逐段检查所有合法切分、软降状态和 64 档转数的落距上界，排除更早解。需要精确计数器时，可用 `checkCover` 检查最晚一条路径之前的状态，或用 `checkMenu` 检查全时域。

[整数高度证书](experiments/first-lock/Boundary.lean)保留原始位模式，直到实际下落进入可用几何闭包的范围。[强锁证书](experiments/first-lock/Gates.lean)为每个姿态核实历史最低点上界和当前蓄转下界；当下一行已有支撑、落下后仍在历史最低点或更高处且蓄转达到 50 时，还要核对重力、重置计数及[剩余落距](experiments/first-lock/Pressure.lean)。最后一转从哪个姿态出发决定了某些同格 Mini 和 Full 的可达性。

[蓄转归约](experiments/first-lock/Charge.lean)证明：在同一时刻反复执行一对互逆旋转，若两个姿态都能原地通过 SRS 首项测试，则可以合并前面各对的计数更新，再执行最后一对按键。这样得到的完整模型状态与逐键回放一致，包括小数高度、Spin、锁定延迟和横移控制器。[低重力跳步](experiments/first-lock/Micro.lean)证明有限软降的逐拍落距上界每拍增加固定的 0.05 格整数倍时，偏离该网格的相位可以直接算出首次越界的拍数和剩余落距。

[踢墙反查](experiments/first-lock/KickSources.lean)与几何枚举共用一套逐列 SRS 算法。每列用 64 位表示合法高度，把更早的测试能到达的行移回起点坐标并排除。给定合法终点，再用 16 位中的 15 位记录三种转向各自最多五次踢墙。Lean 的 `rowHit_eq` 证明列移位与逐项排除等价，`exact_sources` 证明从命中位还原的起点和测试序号与模型的正向旋转一致，保留第 5 次测试对 T 旋的 Full 升级。

[踢墙跨行下界](experiments/first-lock/KickBand.lean)检查首次可能向下踢墙的那一拍。若此时仍未启用瞬降，从飞行能到的最低位置到目标最高入口，每条行边界都要有合法踢墙能跨过。缺一条就至少再等一拍。一次向下两行的踢墙会标记两条边界；`window-double-kick` 验证 Z 在第 5 tick 通过这种旋转进入 Mini。

[同拍连行](experiments/first-lock/Layer.lean)证明：有限软降下，压缩的空中段展开后，若同一拍、同一列、同一朝向的连续多行都可达，从最低行继续下落就能覆盖上方各行的后继相位。对于[非 T 方块](experiments/first-lock/Crown.lean)，若分支起点可移动且未携带 Spin，后续 Spin 由姿态和四邻碰撞唯一确定。硬降后占用相同四格的等价朝向也有相同的 Spin，因此常规时间投影只需在首次遇到这四格时判断一次。

[自然 20G 门槛](experiments/first-lock/ForcedClock.lean)按实际到达时间切换可达集合。完成升至 20G 的那一帧后，横移和 Hold 都会立即落至支撑，搜索可排除依赖悬空横移的路线。`window-before-20g` 和 `window-at-20g` 从同一井口出发：前者能在升速前横移，得到 9 个落点；后者起手已达 20G，得到 6 个。

[分层时间证书](experiments/first-lock/Schedule.lean)检查每个切点的姿态、相位区间、历史最低点和计数器。它用 $2^{-36}$ 格的二进制区间包住客户端取整后的[百万分之一格高度](experiments/first-lock/Micro.lean)，在半微格边界保留两侧的候选。检查器核对各层全部按键和重力转移，并按最密切分估计剩余安全锁步数的下界。限时查询把未列出的落点标在截止时刻之后，验证窗口内每个可能的首锁都有一条同样早或更早的实际路径。长时间攀升时，已证明后续落点都能更早实现的状态可以退出传播。

恢复的高度可能位于一格内部，却尚未对齐百万分之一格。检查器先用较宽的初始区间包住原始值，并收紧落距的舍入余量。成功下落后恢复窄区间。超出初始区间的高度沿用精确浮点状态，直到实际转移进入相位区间。回归用例 `window-double-t` 从 `17.64999949` 开始，当前 T 的两个 Mini 在第 10 拍到达，Hold 换入的 T 在第 9 拍到达。

同一张完整菜单内，构表和核验共用按键转移与碰撞距离，`Timed.compile_eq` 证明查表与直接计算一致。自然下落和软降分别合并整格行程相同的连续蓄转档位，检查器逐一核对 64 档的两种落距；需要精确转数时直接取对应档位。连续整格下降只计算一次落点，[`Timed.arrive_eq`](experiments/first-lock/Travel.lean) 证明结果与逐行下落一致，包括刚好落到支撑和继续下探触发碰撞的区别。各层不同重力切点并行传播，`Timed.checks_eq` 证明分组核验与逐项检查一致。

[状态支配](experiments/first-lock/Dominance.lean)证明了重置次数较少的状态何时可以代替次数较多的状态。处于规则高度、其余状态相同且安全锁至多剩一步时，如果少用的重置使一次自然锁变成了接触，就能在同一拍硬降到相同的四格与 Spin。安全锁剩零步和一步仍分别处理，因为当前拍的硬降许可不同。

[相位等价](experiments/first-lock/Phase.lean)给出了精确搜索共用访问记录的条件。把百万分之一格记为一微格。首先要求起点高度规则，且离最近的微格中心小于 0.25 微格。重力还要满足两个条件之一：已经达到 10G；或窗口内各次出发重力恒定，单拍自然落距与整微格的差至多 0.0001 微格。此时访问键可以清除高度二进制表示的低 24 位。[同桶高度](experiments/first-lock/PhaseCell.lean)属于同一微格区间，同拍操作保持等价，[首次成功下落](experiments/first-lock/PhaseRate.lean)后两者高度完全一致。每个实际节点都保留原始浮点高度，其他窗口也用全部 64 位去重。

[末拍自然锁](experiments/first-lock/Natural.lean)处理另一种情形：只剩一拍，等完仍有安全锁。对于规则高度，同一时刻、姿态、Spin 和 Hold 分支上的两条路径，如果一条的历史最低点更低或相同，且蓄转、重置次数和锁定延迟都至少和另一条一样大，就能沿用后者的按键，在相同时刻自然锁到相同位置。搜索按姿态保留互不支配的记录。

[空中重置等价](experiments/first-lock/FreeRow.lean)覆盖安全锁还剩多拍的情况。若当前行就是历史最低行、锁定计时为零，而且该行所有可达姿态都悬空、旋转也留在本行，旧的重置次数就可以合并。首次下落换行会一起清空这些次数。

[跨列自由下落](experiments/first-lock/SharedFall.lean)只共享高度计算。同一拍、同种方块、相同原始高度与软降状态，在未加速、处于历史最低行且有足够净空时，等到同一切点会得到相同的行和小数高度。每条路径独立更新安全锁、Spin 和计数器。

[入井行数下界](experiments/first-lock/Route.lean)从目标反推最高可达锁定行和至少要靠重力下降的行数。若刷新最低行会清空重置次数，且锁定计时来不及到期，就必须在最后一次等待之前抵达。搜索按当前块和 Hold 分别计算两个高度：最高能用同拍动作完成接近的位置，以及最高能向下踢墙的位置。若必须先踢墙才能继续接近，还需留出至少一拍下落。换块的行程从实际出生姿态重新计算。

[分段落距](experiments/first-lock/ApproachHeight.lean)给每拍最多 10 格的有限软降加上 1.65 格蓄转预算。[速度上界](experiments/first-lock/ApproachRate.lean)按实际转数、帧内起止时刻和浮点舍入核对每段落距。若当前蓄转数至多等于累计转数，第一次加速后踢墙就会保留相位；此前未加速的等待足以抵消下一次踢墙刷新的收益。因此只需在起点允许相位升至 0.1 格。对于恢复后蓄转数更高、踢墙仍能刷新相位的快照，逐拍另留 0.1 格。

[预留末拍](experiments/first-lock/LastWait.lean)还会检查触地前是否必须操作。若以当前转速来不及落到列底，第一次成功移动或旋转又会清空锁定计时器，那么需要刷新最低行的路线必须提前到达，给自然锁留出最后一次等待。

[末拍落距](experiments/first-lock/TurnTravel.lean)和[位集队列](experiments/first-lock/TurnQueue.lean)核对重力区间、相位和转数掩码如何覆盖最后一次等待及之前的同拍操作。每个姿态有三个 64 位字，每次重新入队都要新增至少一个可行位。含 $V$ 个顶点的一张表至多出队 $192V$ 次。满足低相位条件的 Hold 分支可以另算一张更紧的表。

[时间桶调度](experiments/first-lock/Agenda.lean)证明了父桶下界的继承、两次探测、强锁延后提交及窗口内的最早解和无解判据。固定一组目标和反推条件，设最远检查到第 $T$ 拍，每次搜索每个物理时间层最多展开 $B$ 个状态。窗口上界从起始拍倍增，每窗至多两次试探和两次精确搜索，合计最多展开 $12B(T+1)$ 个状态。

每个精确状态至多尝试 3 个旋转、6 个横移或 Hold 动作、20 种等待和一次满蓄转。保守地取 $B = (4 × 13 × 43 × 3 × 2) × 2^{154}$：前一项是姿态、Spin 和 Hold 槽位，指数包括两个 64 位累加器和 26 位历史最低点及计数器。新目标组重新计数；建图、反推、存活检查和输出按键另计。

若快照位于第 9 子帧，第一次等待必在帧末结束。对于非规则高度、仍有多步安全锁且起手无法瞬降的长窗口，[首拍前沿](experiments/first-lock/FirstCut.lean)保留首次进入规则高度的同拍路径和第一次等待后的存活路径。首拍自然锁直接收录，后续各个截止拍共用这一批起点。

[共享后缀](experiments/first-lock/Suffix.lean)核对临时探测、截断与重建得到的时间层和从头构造一致。[单步检查](experiments/first-lock/Admission.lean)将同拍动作、等待、末拍掩码和 Hold 条件接到时间桶调度上。`scan_correct` 给出固定窗口内最早命中或无解的判据。其前提包括起点时间下界、几何边与计数器覆盖，以及反推标签在活状态闭包内通过单步检查。

若转数和重置界已稳定，连续一整帧的反推阈值又在同一区间等量移动，[相位平移](experiments/first-lock/SliceDrift.lean)允许多拍共享一张表，每拍只记偏移量。缩短窗口时，[截止拍复用](experiments/first-lock/MinElapsed.lean)只追踪实际改善过阈值的瞬降。这些动作在新时刻仍然可用时，反推结果与从头计算一致。

Lean 定理覆盖参考求解器、上述归约和通过检查器的具体菜单。Rust 的标签生成、数据表示、快照转换及官方核心行为通过差分和逐键回放核对。模型接收实际换块得到的候选块，未知垃圾行按引擎的保守碰撞规则视为整行占用。

## 来源与许可

A-Engine 源自 Teronya-Mino-AI 的 `crates/engine`（提交 `d4c86214a3cc723b92f7551d6433ce5a11e16456`）。规则依据见 [引擎源码](src/lib.rs)、[SRS+ 踢墙表](src/kicks.rs)和[攻击结算](src/attack.rs)。

A-Minos 对其有权授权的内容采用 [MIT + NO CLAUDE（MITNC-1.0）](LICENSE)。允许商业使用、修改和分发，授权范围排除 Anthropic 及第 2 条定义的相关方。再分发时须保留版权声明、许可声明和第 2 条，衍生作品也须遵守该条款。
