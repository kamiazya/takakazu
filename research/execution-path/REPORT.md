# P3: 呼び出しごとの実行経路の記録(研究の試作。採用ではない)

環境:
- rustc/cargo 1.97.1、Python 3、naga 30.0.2
- wgpu =30.0.2 と pollster =1.0.3 は型の確認だけ
- Linux x86-64、CPU 4 個

Rust は研究用の生成器(E1 の `e1gen` と X1 の `x1gen` の写し)と、固定の runtime の文から作った。どれにも Evidentc の保証は当たらない。

証拠の水準の印:
- **証明**: この記録にはない
- **測定(CPU、テストダブル)**: この機械で実行した。GPU のモジュールは手書きのテストダブル(偽の装置)
- **測定(型の確認)**
- **コードを読んで**
- **推論**
- **予測**(GPU のチームへ)
- **未実行**

この記録は、独立したレビューの「直せば合格」を受けて直した。レビューを受けて変えたところには、すべて **[レビュー後]** と付けた。直した後に、run・対照・型の確認・決定性の確認をやり直した。§3 の結果はそのやり直しのもの。費用の測定(§3.5)はやり直していない。

## 0. 要約

- **GPU では何も動かしていない。この記録で数えた GPU の証拠は 0 件。**
  - 本物の runtime は、対照の書き換えがあるものもないものも、型の確認だけ。
  - この機械での「送った」「読み戻した」の出来事はテストダブルが出したもの。記録の仕組みと検査器を試すためのもので、GPU の証拠ではない。検査器はこれを `harness_only` と表示する。
- 設計:
  - 生成した root と固定の runtime の文が、出来事を**呼び出し側が持つ受け口**(`&mut S`、`S: path::Sink`)に出す。
  - 型は固定のモジュール `path.rs`。生成器が、どの root の crate もすでに依存している生成 crate に置く。新しい crate も外の依存も増えない。
  - いまの入口は signature を変えず、`*_traced(.., &mut ())` を呼ぶ。
- X1 の数え直し [測定(CPU、テストダブル)]: 宣言した CPU の実現を持つ X1 の計画で、308 回の呼び出しについて
  - 生成した `Ran` の印は 308 回とも `Gpu` だった。
  - 記録では `host_early:validation` 62、`host_early:empty_input` 9、`device_read_back_used` 237(テストダブル)。
  - 送って読み戻していないのに GPU と主張した 71 件を検査器が示した。

  装置を失った状態では、検証のエラーの 62 件に印が `Gpu` と付いた。記録はこれを `host_early:validation` に、残りの 246 件を `declared_cpu:after_gpu_error` に分ける。X1 の 2 つの欠陥を両方とも再現した。
- **事前登録した陰性対照 7 つ(run は 8 つ。N3 は 2 つの run)をすべて**、事前登録どおりの規則と件数で捕まえた。N2b は 237 件のうち 236 件で捕まえた。残る 1 件は、許すと事前に説明しておいた例外(§3.6)。
- 値は変わらない [測定(CPU、テストダブル)、標本]:
  - 記録ありと記録なしの結果は、すべての run のすべての呼び出しで等しい。
  - Lean の参照値との不一致は 0。
  - 生成は決定的。
- **H5 は反証(記録なし 対 E1 の部分は成立)** [測定、release、CPU]:
  - 記録なしの P3 は E1 の元と比べて、308 件すべてで −4.9%。±5% の基準には入るが、試行のばらつきが約 ±15% あるので、言えるのは「否定されない」まで。
  - **記録ありの CPU の経路は記録なしの 2.08 倍。事前登録の上限は 2.0 倍だった**(§3.5)。

## 1. 事前登録

- `PREREG.md` sha256 `4596793f267320f3d2268cddbcc748d29fb1fe89a007b2a37e959713c2973f66`、2026-12-18T02:03:44Z(`PREREG-SHA256.txt`)。どちらも読み取り専用にした。
- **[レビュー後]** この時刻は自己申告。手元の時計とファイルの mtime だけで、このディレクトリの外の誰も見ていない。hash は https://github.com/kamiazya/takakazu/issues/764#issuecomment-7828013445 に公開した。ただし公開は試作と最初のレビューの後なので、ファイルを固定できるのは公開した時点からで、書いてある時刻からではない。
- その前にしたこと: issue、X1 と E1 の記録とコードを読んだ。参照ベクトルの空の入力(9 件)とエラーの件(62 件)を `grep` で数えた。
- その前に P3 のコードはなかった。

## 2. 設計

### 2.1 出来事と分類 [コードを読んで: `tools/path_record.rs`]

出来事:
- `GpuEntry`
- `CpuEntry(caller_chose | no_device | after_gpu_error)`
- `HostReturn(validation | empty_input | device_lost | too_large | unknown_stage)`
- `Dispatched{stages, len}`: `queue.submit` の後
- `ReadBack{len, digest}`: map した範囲を写し終えた後
- `DeviceError`(種類なし。PREREG からのずれ、§5)
- `ResultUsed{len, digest}`: segment から受け取った値について、生成した root が出す
- `Exit(ok{len, digest} | model_err | device_err)`

digest は u32 の語にかける 64 ビットの FNV-1a。

経路の分類(Rust の `path::class` と検査器が、それぞれ別に計算する):

| 頼まれた分類 | 表し方 |
|---|---|
| GPU の入口が呼ばれた | 出来事 `GpuEntry`。下のすべての分類に含まれる(`declared_cpu:caller_chose/no_device` を除く) |
| host での早い戻り + 理由 | `host_early:validation`、`host_early:empty_input`、`host_early:other:<device_lost/too_large/unknown_stage>` |
| 装置に送った | `Dispatched`。送ったが読み戻していない呼び出しは `dispatched_not_read` |
| 装置の結果を読み戻して使った | `device_read_back_used`: `Dispatched` → `ReadBack` → digest の等しい `ResultUsed` |
| 宣言した CPU の実現を使った、その理由 | `declared_cpu:<caller_chose/no_device/after_gpu_error>`。その前の GPU の試みも記録に残る |

ほかに、欠けた記録の分類が 2 つある。検査器の `dispatched_not_used` と Rust の `Class::Incomplete`。どちらも PREREG の用語にない(§5)。

**GPU の証拠**は `device_read_back_used` の呼び出しで、次をすべて満たすもの。
- 規則の違反が 1 つもない run の中にある。
- runtime が本物の装置で、テストダブルではない。**[レビュー後]** header にビルドの印 `p3_double: false` と `runtime: device` があること(§2.4)。
- adapter の名前を添える。ソフトウェアの Vulkan(wgpu の device type が `Cpu`、例: lavapipe)は、その環境に限ると表示する。

### 2.2 記録をどこに置くか [コードを読んで。ほかの案は推論]

- **出すのは生成したコードと runtime。**
  - 検証での戻りと「使った」は、生成した root にしか見えない。
  - 空の入力の飛ばし、送る、読み戻す、装置のエラーは、runtime にしか見えない。
  - runtime だけに記録を置くと、runtime が呼ばれる前に起きる 62 件の検証の戻りを見落とす。これがちょうど X1 の欠陥。
- **持つのは呼び出し側。** 受け口は `<root>_traced` に渡す generic な `&mut S`。記録とその寿命は呼び出し側が持つ。これは「所有と寿命は runtime か下流が持つ」という決定に合う。大域の状態はない。
- **呼び出し側に返さない。** 返すと、X1 の `Ran` のように、すべての root の戻り値の型が変わる。呼び出し側はみな記録を持ち運ぶことになる。
- **型は生成した共有の crate に置く。** 生成器は、どの root の crate もその crate 自身であるか依存している crate(ここでは `pipe`)を選ぶ。CPU の crate も GPU の crate も 1 つの型を出す。新しい crate も依存もない。`cargo tree -e normal -p cpu_only` は {cpu_only, pipe_cpu, pipe} [測定]。
- **値が記録に依存することはできない。** 生成したコードは受け口を読まない。何もしない受け口 `()` は `ON = false` なので digest も計算しない [コードを読んで]。E1・X1 との差分で変わったのは次のところ。
  1. エラーの枝: 同じ `return` の前に出来事を足した。
  2. segment の呼び出し: `?` の代わりに `match` にした。エラーの伝え方は同じ。
  3. **[レビュー後]** runtime の、送った後の待ちと読み戻し。`DeviceError` を出してからエラーを返すために、`?` の連なりを確かめる `match` にした。sync の runtime では、その連なりを closure に入れた(`gpu.rs` の `queue.submit` より後の部分)。

  WGSL はバイト単位で同じ [測定: `diff`]。
- **[レビュー後]** これらの書き換えで値が変わらないという根拠は、**コードを読んで**と、**テストダブル**で測った値の一致(§3.3)だけ。書き換えた runtime のコードそのものは一度も実行していない。
- 分類は出来事から導く。試すコード自身には分類を持たせない。持たせると `Ran` と同じ自己申告になる。検査器が計算し直す。

### 2.3 生成器と runtime の変更 [コードを読んで]

- `tools/e1gen.py`(E1 の写し): `root_template` が、両方の場所について `<root>` と `<root>_traced` を出す。`generate` が `path.rs` を共通の crate に書き、`@@PATH@@` を置き換える。
- `tools/x1gen.py`(X1 の写し): `"fallback": "cpu"` のときだけ変える。選ぶ部分とその `Ran` の印は X1 のまま残す。この印が、試す主張だから。`_on_gpu` と `_on_cpu` が受け口を受け取る。
- **[レビュー後]** どちらの生成器も、`path` という名前の項目をすでに持つ crate を断る。モジュールとぶつかるため。確かめたのは文字列でだけ(§4)。
- `tools/gpu_runtime_async.rs` と `tools/gpu_runtime.rs`(写し): `run_segment` = `run_segment_traced(.., &mut ())`。
- `m3gen.py` は変えていない。
- `orig/SOURCES.sha256` に、写した生成器と runtime の sha256 がある。`orig/E-kernel` と `orig/X1-Bfb` に元の生成 crate がある。**[レビュー後]** 足したもの: E1 の `M-prekernel` を `orig/E-prekernel` として、E1 の `hand/app` と `hand/cpu_only` とその run の hash。`hand/` の写しは E1 とバイト単位で同じ。
- **[レビュー後]** `orig/SOURCES.sha256` のパスは元のパス。このディレクトリとの対応は次のとおり。
  - `e1-case-e/tools/{e1gen,x1gen,m3gen}.py` → `tools/`(e1gen と x1gen は変えた。m3gen は変えていない)
  - `e1-case-e/tools/gpu_runtime_async.rs` と `x1/tools/gpu_runtime.rs` → `tools/`(変えた)
  - `e1-case-e/gen/M-prekernel/*` → `orig/E-prekernel/*`(変えていない)
  - `e1-case-e/hand/{app,cpu_only}/*` → `hand/{app,cpu_only}/*`(変えていない)

  そのため、変えた写しはその hash と合わない。hash が示すのは元のファイル。

### 2.4 検査器 [コードを読んで: `tools/check_paths.py`]

記録の規則(事前登録したもの):
- `missing`/`dup`: どの呼び出しの番号もちょうど 1 回ある
- `frame`: 最初に入口、最後に 1 つだけの `Exit`
- `exit`: 結果・長さ・digest が、harness が見たものと合う(harness は自分の FNV のコードで計算する)
- `host-vs-dispatch`
- `dispatch-len`: `len ≥ 1` で、入力の長さと等しい
- `empty`
- `model-error`: モデルのエラーには `HostReturn(validation)` が要り、送っていてはいけない(r2 による)
- `dispatch-unresolved`
- `readback`
- `used-without-readback` / `used-digest-mismatch`
- `cpu-why`

主張の段: `device_read_back_used` 以外の分類に付いた GPU の主張(`Ran::Gpu`、または呼び出し側が名指しした場所 `gpu`)は **claim-unsupported**(裏付けのない主張)。run を無効にはしない。

fixture の 2 つの事実は harness が header に書くもので、仮定であって導いたものではない。segment の前の段は長さを変えない。segment の後に失敗しうる段はない。

**[レビュー後]** header の項目:
- `p3_double`: harness を Cargo の feature `p3_double` 付きでコンパイルしたとき true。この feature を既定にするのは `tools/assemble.sh double` だけ。
- `stages`: コンパイルした crate の stage の名前。E は `pipe_gpu::STAGES` から、X1 はコンパイルした WGSL から取る。

検査器が証拠と数えるのは、`p3_double` があって false、`runtime` が `device`、adapter がテストダブルでないときだけ。`tools/verdict.py` は `stages` を予想の一覧と比べる。

run の script は次のようにした。
- ビルドの前に harness のバイナリを消す。
- ビルドが失敗したら止める(`pipefail`、`PIPESTATUS`)。

直す前は、ビルドが失敗すると古いバイナリが残り、別の fixture の名前で動くことがありえた。

**[レビュー後・2 回目]** さらに次のようにした。
- 始めに、前の記録・まとめ・check・verdict のファイルを消す。
- ビルドが 1 つでも失敗したら、check も verdict も書かずに 0 でない値で終わる。

このディレクトリの写しで `hand/run_e` に `compile_error!` を入れて試した。script は 1 で終わった。E のビルド 8 つはすべて `NOT RUN` と出て、E の記録も check や verdict のファイルも残らず、X1 の run は動いた(`out/failtest.log`)。写しはその後消した。続けて本当にやり直した結果は、前の出力とバイト単位で同じだった(43 ファイル。`run.log` はビルドの時間と空き容量だけが違う)。

## 3. 結果

レビュー後のやり直しの結果(`out/cpu/run.log`、`check.txt`、`verdict.txt`)。直す前も同じ件数だった。

### 3.1 記録がそろい、矛盾しない(H1 成立)[測定(CPU、テストダブル)]

書き換えのない 9 つの run は、どれも記録が 308/308 件で、違反は 0。
- E-kernel・E-prekernel の `gpu`、`gpu`+装置を失った状態、`cpu`
- X1-Bfb の `device`、`device`+装置を失った状態、`none`

header には予想どおりの stage が書いてある: `["stage_kernel"]`、E-prekernel は `["stage_kernel", "stage_pre"]`。

### 3.2 経路ごとの数え直し(H2 成立)[測定(CPU、テストダブル)、308 件の標本]

| run | X1 の印 / 呼び出し側の主張 | 記録から導いた分類 | 裏付けのない主張 |
|---|---|---|---|
| X1-Bfb `device` | `gpu` 308 | `host_early:validation` 62、`host_early:empty_input` 9、`device_read_back_used` 237(テストダブル) | 71 |
| X1-Bfb `device`、装置を失った | `gpu` 62、`cpu:after_gpu_error` 246 | `host_early:validation` 62、`declared_cpu:after_gpu_error` 246 | 62 |
| X1-Bfb `none` | `cpu:no_device` 308 | `declared_cpu:no_device` 308 | 0 |
| E-kernel / E-prekernel `gpu` | `gpu` 308 | 62 / 9 / 237(テストダブル) | 71 |
| E-kernel / E-prekernel `gpu`、装置を失った | `gpu` 308 | `host_early:validation` 62、`host_early:other:device_lost` 246 | 308 |
| E-kernel / E-prekernel `cpu` | `cpu` 308 | `declared_cpu:caller_chose` 308 | 0 |

- 数えた GPU の証拠は、どの run でも 0(`harness_only`)。
- E-prekernel の 237 回の送りは `stages: 2`(GPU の段 2 つを 1 つの segment にしたもの)。
- 装置を失った E の run の「裏付けのない主張 308」は PREREG に書いていなかった。PREREG の定義から導かれる(§5)。

### 3.3 値(H3 成立)[測定(CPU、テストダブル)、標本。差分はコードを読んで]

- すべての呼び出しで、記録ありの結果 = 記録なしの結果(9 run × 308。X1-Bfb は `Ran` の印も比べた)。
- 装置のエラーでない呼び出しはすべて、Lean の参照値との不一致が 0。
- 2 回の生成はバイト単位で同じ。レビューの前も後も同じで、直したことで生成したファイルは変わっていない。

### 3.4 依存と API(H4 成立)[測定]

- `cpu_only`: {cpu_only, pipe_cpu, pipe}。
- `app` の既定の features: GPU のパッケージはない。`--features gpu` で wgpu、wgpu-core、wgpu-hal、wgpu-types、naga、naga-types、wgpu-naga-bridge、wgpu-core-deps-windows-linux-android が入る。`blocking` ではさらに pollster が入る。
- E1 の `hand/app` と `hand/cpu_only` は E1 とバイト単位で同じ。
  - 本物の runtime と一緒に、既定・`gpu`・`blocking` の features で**型の確認**(`cargo check`)をした。
  - **[レビュー後の訂正]** テスト(2 + 2)を動かしたのは、既定の features で、テストダブルの workspace でだけ。

### 3.5 費用(H5 は反証。記録なし 対 E1 の部分は成立)[測定、release、CPU。`out/bench/bench.txt`]

7 回の試行の中央値(ns/呼び出し)と [最小, 最大]。レビューの前に測り、やり直していない。直したことでテストダブルに boolean の枝が 1 つ増えた。影響するのはテストダブルを使う 2 つの行だけ。

| 行 | 308 件すべて | 小さい 307 件(探索) |
|---|---|---|
| E1 `pipe_cpu::normalize`(基準) | 1293.9 [1149.0, 1450.0] | 147.9 [146.0, 156.8] |
| P3 `pipe_cpu::normalize`(記録なし) | 1230.1 [1147.7, 1473.8] | 146.6 [145.3, 153.6] |
| P3 `pipe_cpu::normalize_traced`(Record) | 2564.3 [2464.4, 2715.1] | 279.9 [278.2, 286.4] |
| P3 `pipe_gpu::normalize`(記録なし、テストダブル) | 1338.9 [1278.6, 1470.0] | 181.8 [165.5, 186.2] |
| P3 `pipe_gpu::normalize_traced`(Record、テストダブル) | 5280.3 [5095.4, 5886.8] | 510.4 [491.8, 538.2] |

- 記録なし 対 E1、全件: −4.9%。±5% の基準を満たす。**[レビュー後の言い方]** 試行のばらつき(約 ±15%)が基準より大きいので、確かめたとは言わず、「否定されない」とする。
- 記録あり 対 記録なし(CPU)、全件: **2.08 倍**。事前登録の基準は 2.0 倍以下なので、この部分は**反証**。
- **[レビュー後]** 小さい 307 件への分け方は事前登録していないので探索: −0.9% と 1.91 倍。
- 原因 [推論。別に測ってはいない]:
  - 出力にバイト単位の FNV-1a をかけていること
  - 記録ごとに `Vec` を 1 つ作ること

  テストダブルでの GPU の経路は digest を 3 回(読み戻し・使った・出口)かけるので 3.9 倍。こちらに基準はない。本物の送りと比べた比は分からない [未実行]。
- 直し方の候補(試していない): 語単位の digest にする。または digest を `ReadBack` だけにする。

### 3.6 陰性対照: 7 つの対照、8 つの run(H6 成立)[測定(CPU、テストダブル)。N4a は記録のファイルだけ]

| 対照(run) | 書き換え(tools/mutate.py) | 捕まえた形 | 事前登録 |
|---|---|---|---|
| N1a 空の入力での戻りを「送った」と報告 | runtime/テストダブル | `dispatch-len` 9 | 9 |
| N1b 検証での戻りを「送った」と報告 | 生成した root | `model-error` 62(+ `dispatch-unresolved` 62) | 62 |
| N2a 送ったが読み戻さず、出力を使った | runtime/テストダブル | `used-without-readback` 237(+ `dispatch-unresolved` 237) | 237 |
| N2b 読み戻しを報告し、別の配列を使った | runtime/テストダブル | `used-digest-mismatch` 236 | 1..237(説明つき) |
| N3 の run 1: fallback を GPU の実行と報告(`none`) | X1 の選ぶ部分 | 裏付けのない主張 308(`declared_cpu:no_device`) | 308 |
| N3 の run 2:(`device`、装置を失った) | X1 の選ぶ部分 | 裏付けのない主張 308(62 `host_early:validation` + 246 `declared_cpu:after_gpu_error`) | 308 |
| N4a 記録の欠け | 記録のファイル | `missing` 1 | 1 |
| N4b 出口の欠け | 生成した root | `frame` 62 | 62 |

- どの対照でも、数えた GPU の証拠は 0。
- N2b で捕まらなかった 1 件は呼び出し 1(入力 `[0]`、k = 0)。そこでは `kernel(0, 0) = 0` なので、差し替えた配列が読み戻した値と等しい。これは本当の死角で、同じ値への差し替えは見えない。値としては害がない。
- runtime の対照はテストダブルで動かした。テストダブルは、書き換える箇所で runtime と同じ文を使っている。装置では本物の `gpu.rs` に当てる。型の確認は通った(exit 0)が、実行していない。
- **[レビュー後]** N4a は、書き換えた記録のファイルの header にも `control: "N4a"` と書く。

### 3.7 2 つの分類器が一致する(H7 成立)[測定(CPU、テストダブル)]

すべての run の有効な記録すべてで、Rust の `path::class` と検査器の分類が等しい(不一致 0)。

### 3.8 GPU のコードの型が通る(H8 成立)[測定(型の確認)]

- `cargo check` が exit 0、警告 0:
  - 本物の async runtime を使う E-kernel と E-prekernel(`--workspace`、`app/gpu`、`app/blocking`)。`run_e` を含む。
  - 本物の sync runtime を使う X1-Bfb。`run_x1` を含む。
- 書き換えた本物の runtime の workspace: exit 0。
  - N1b: 警告 1(使っていない import)
  - N2a: 警告 2(届かない文、使っていない変数)
  - ログの件数には cargo のまとめの行も入っている。
- `naga` は 3 つの `kernel.wgsl` を受け付けた(E1・X1 とバイト単位で同じ)。
- レビュー後にやり直して、同じ結果だった(`out/types/check.log`)。

### 3.9 [レビュー後] 探索、PREREG の外: 送った後の装置のエラー [測定(CPU、テストダブル)]

`P3_DOUBLE=fail_after_dispatch` にすると、テストダブルは `Dispatched` の後に `DeviceError` を出し、装置のエラーを返す。予想(`tools/expect-exploratory.json`)は、PREREG の後、これらの run の前に書いた。
**[レビュー後]** 「run の前」の根拠は手元のファイルの時刻だけで、自己申告(予想のファイルが記録のファイルより古い)。外の誰も見ていない。

| run | 分類 | 裏付けのない主張 | 違反 |
|---|---|---|---|
| E-kernel `gpu` | `host_early:validation` 62、`host_early:empty_input` 9、`dispatched_not_read` 237 | 308 | 0 |
| X1-Bfb `device` | `host_early:validation` 62、`host_early:empty_input` 9、`declared_cpu:after_gpu_error` 237 | 71 | 0 |

どちらの run も予想と一致した。これらの run が検査器と生成したコードの中で通すもの:
- `DeviceError`
- `dispatched_not_read`
- `DeviceError` の後の `after_gpu_error`
- `device_err` の出口の規則

本物の runtime のエラーの経路は通していない。

## 4. 確かめていないこと / 限界

- **GPU での実行**はどれもしていない [未実行]:
  - 記録を出す runtime
  - 本物の装置での空回りの `block_on`
  - WGSL の意味
  - `vkQueueSubmit` と `Dispatched` の記録が合うか。確かめ方は `HANDOFF.md` §5 に書いたが、試していない。
- **[レビュー後]** 送った後の装置のエラーの経路は、事前登録の範囲では**試していない**。`DeviceError`、`dispatched_not_read`、`DeviceError` の後の `after_gpu_error`、`device_err` の出口の規則がこれに当たる。動かしたのは §3.9 の探索のテストダブルの mode でだけで、本物の runtime では一度も動かしていない。
- すべての出来事と戻り値で辻褄を合わせて嘘をつく記録は、見つけられない。検査器が見つけるのは、矛盾と、harness が自分で見た事実(入力の長さ、結果、結果の自前の digest)との食い違い。
  - **[レビュー後]** 見つけられない具体的な例: 生成した root が `ResultUsed` を出した*後で* segment の値を差し替える(`pipe_gpu/lib.rs` の `ResultUsed` の行と `post` の段の間)。`ReadBack` と `ResultUsed` は合い、`Exit` は戻り値と合うので、検査器は通してしまう。
- **[レビュー後]** テストダブルと装置の境目は、harness が自分の header に書く印でしかない。
  - Cargo の feature `p3_double`
  - `runtime` の表示
  - adapter の文字列

  `p3_double: false` と `runtime: device` を持つ偽の header や手で直した header は、証拠と数えられてしまう。テストダブルのデータに偽の header を付けて試すと、`false` で 237 件、`true` か項目なしで 0 件を数えた(`out/cpu/scope-test.txt`。作るのは `tools/scope-test.py` [レビュー後・2 回目]。前のファイルをバイト単位で再現した)。この印が防ぐのは間違いで、不正直な harness は防げない。
- `Dispatched` の意味は「submit した」。shader が buffer に書いたかは値の問題で、値の確認が受け持つ。経路の問題ではない。
- fixture の事実(segment の前は長さを変えない、後に失敗しうる段がない)は harness の header に直接書いてあり、生成器の報告から導いていない。
- **[レビュー後]** `path` という名前の項目を断る確かめは、文字列でだけ試した。そういう項目を持つ fixture はない。
- FNV-1a は衝突に強くない。
- generic な future が `Send` かは確かめていない。
- レビューで直した後に、費用を測り直していない。
- モデル 1 つ、root 1 つ、標本の 308 件、計画 2 つ。

## 5. 事前登録からのずれ

1. `tools/expect.json` は PREREG の後に書いた。H1・H2・H6 を写したもので、PREREG に書いていなかった数を 1 つ足した: E `gpu`+装置を失った状態の裏付けのない主張 308(PREREG の定義から導かれる)。
2. 違反が 1 つでもある run からは、GPU の証拠をすべて差し引く。PREREG の書き方より厳しい。
3. 情報のための run を 1 つ足した: X1-Bfb `device` + N3。fallback が起きないので、書き換えは何も変えない(裏付けのない主張 71)。
4. `--features gpu` の代わりに `--features app/gpu` を使った(workspace での書き方)。
5. ログの絶対パスは `<target-dir>` か相対パスに置き換えた。
6. `x1gen` の写しが記録を出すのは `fallback: cpu` の形の計画だけ。X1 のほかの形の計画は記録なしで生成される。
7. **[レビュー後。前は書いていなかった]** PREREG では `DeviceError(kind)` だったが、実装は種類なしの `DeviceError`。記録からはどの装置のエラーだったか分からない。呼び出し側には `GpuError` が届く。
8. **[レビュー後。前は書いていなかった]** 検査器の分類 `dispatched_not_used` と Rust の `Class::Incomplete` は、PREREG の用語にない。どちらも有効な記録には一度も出ていない。Rust の `Incomplete` が出たのは、N4b の無効な記録 62 件。
9. **[レビュー後]** レビューの後に足したもの:
   - ビルドの印 `p3_double`、header と予想の `stages`、ビルドの失敗への備え
   - N4a の header の直し、`path` の名前がぶつかるかの確かめ
   - 探索のテストダブルの mode `fail_after_dispatch` と、その 2 つの run

## 6. 環境とディスク

- 共有の target ディレクトリには E1 の wgpu 一式の metadata があり、`cargo check` はそれを使い回した。
- P3 のビルドはそこに 206 ファイル(11.5 MB)を足した。レビュー後のやり直しの後に、`PREREG.md` より新しいファイルとして数えた。消していない。
- 空き容量はずっと 337 MB 以上だった(下限は 150 MB)。wgpu の rlib は作っていない。
- 組み立てた workspace(`build/`)は run の後に消した。`tools/assemble.sh` で作り直せる。

## 7. ファイル

英語版の §7 と同じ。

`gen/`・`orig/`・`hand/` の各 `Cargo.toml` の隣の `Cargo.lock` は、レビューの後にリポジトリの管理のためだけに足した。生成したソースと記録した出力は変えていない。
