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

`first_locks_until(deadline)` 接受包含端点的绝对截止时刻，返回截至该时刻的最早结果。复杂高栈可能需要长时间等待才能避开强制锁定，实时决策可以按剩余时间选择截止时刻。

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

`lean` 编译模型、核查核心定理的公理清单并检查小状态空间的完整 Rust 菜单。`replay` 对差分集逐条执行 Rust、Lean 和本地官方核心，输出完整闭包检查数量。`bench` 对相同的实战输入样本用单线程 release 构建交替测量两种接口，统计 21 轮每盘平均耗时的中位数，计入两分支的完整按键生成。

## 来源与许可

A-Engine 源自 Teronya-Mino-AI 的 `crates/engine`（提交 `d4c86214a3cc723b92f7551d6433ce5a11e16456`）。规则依据见 [引擎源码](src/lib.rs)、[SRS+ 踢墙表](src/kicks.rs)和[攻击结算](src/attack.rs)。

A-Minos 对其有权授权的内容采用 [MIT + NO CLAUDE（MITNC-1.0）](LICENSE)。允许商业使用、修改和分发，授权范围排除 Anthropic 及第 2 条定义的相关方。再分发时须保留版权声明、许可声明和第 2 条，衍生作品也须遵守该条款。
