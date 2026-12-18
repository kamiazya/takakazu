# X1: ライブラリの構成と計算の実行場所の独立性（研究記録、採用ではない）

作業場所: このディレクトリ（Lean core だけの Lake プロジェクト、Lean v4.36.0、rustc/cargo 1.97.1、Python 3.13.18、naga 30.0.2）。
前段の M3 のディレクトリは読んで写しただけで、変えていない。commit なし。
**どの出力にも Evidentc の保証は及ばない。** Rust と WGSL は研究用の printer と研究用の生成器だけで出した。

## 0. 結論（先に）

- **GPU では 1 回も実行していない。** wgpu 30.0.2 の rlib はキャッシュに無く（rmeta だけ）、build を始めると 15 秒で 249 MB 増えた
  （ash の rlib と rmeta で 139 MB、naga を別の feature で作り直して 36 MB）。決めた上限の 250 MB を超えるため止めて、作った分を消した。
  GPU 経路は `cargo check`（型検査、警告 0）、`naga` による WGSL の検証、**CPU の test double（偽の device）**を使った host 側の実行の 3 つまでで確かめた。
- H1（plan は Export と Layout を変えない）: 成立（範囲を読み替えた上で）。同じ `export.json` と `layouts/single.json`（sha256 が同じ）から、A・B・B-fb・F を生成した。入力ファイルと、導出したクレートの構成（クレートの集合、クレート間の依存、Export の根）は同じだった。**根の公開 signature は変わる**（`&Gpu` と `GpuError` の層。H3）。
  - 事前登録は「すべての Lean 宣言の割り当て」が同じことを求めていた。実際に比べたのは「両方の Rust に出る宣言（共通部分）の crate/module」で、範囲を読み替えた。B では kernel と rot13 が Rust から消える（H5 と整合）。
- H2（意味）: A と D は**測定**で 307 ケース + 長さ 70000 の 1 入力で不一致 0。B・F・B-fb は**偽の device でだけ**不一致 0。WGSL の実行結果は確かめていない。
- H3（plan で変わるもの）: 予測した制約はすべて、生成コードに現れた（コードを読んだ結果と型検査）。予測していなかった欠陥を 3 つ見つけた（§5）。
- H4: **全体として未達（判定できない）。** 事前登録は「各対照を検出すること」を求めていた。(b)(c)(d) は検出したが、**(a)「誤った WGSL を H2 で捕まえる」は実行していない**（GPU を実行できないため）。naga は誤った WGSL を「Validation successful」として通した。
- H5（plan による tree shaking）: 予測どおり（全件一致）。
- 後から届いた前提（用語と fallback の方針）により、**B-fb で実装した実行時の自動の振り替えは見送り候補**とする（§6）。

## 1. 事前登録

- `PREREG.md` sha256 `69a7726045f38c0cd0739e52a78ff8e0eece6ebb2a6993f9c73d8adcfa9f8bf3`、固定時刻 2026-12-18T00:17:32Z（`PREREG-TIME.txt`）。fixture の `Fixtures/Pipe.lean` も `PREREG-SHA256.txt` で固定した。PREREG.md は書き込み禁止にした。
- 事前登録の前にしたこと: fixture の作成と型検査、`normalize`・`validate`・`kernel` の elaborate 後の項を 1 回表示した。生成器はまだ無かった。
- **事後の注記**（事前登録の後に coordinator から届いた前提。結果の判定は変えず、解釈に使う）:
  1. 用語: "placement" は takakazu で結果の置き場所とデータの所在にすでに使われている。この記録では「execution plan」（成果物）＝各計算の「compute site」＋各バッファの「residency」＋転送と同期、と呼ぶ。入力ファイルの鍵は `realize`（M3 の layout の道具が出す報告の `placements` という鍵は、M3 から引き継いだ layout の用語で、decl → crate/module の割り当てを指す。本文では「layout の割り当て」と書く）。
  2. 方針: 使えない能力は「拒否」し、別のターゲットへ黙って振り替えない。CPU fallback は plan に宣言した別の realization としてだけ許す。実行時の切り替えは範囲外とする（2 つの名前付き関数を生成する）。
  3. 下流の実例: CPU 版と GPU 版は同じ関数とは限らない（要素単位と packed word 単位。定理で結ぶ）。GPU に渡す値の前提はホストの型で守る。uniform のレイアウトを 1 か所から出す。
  4. C・E・F は表現可能性の確認までで足りる。

## 2. 方法

入力（既存の概念だけを使った。DSL も新しい IR も無く、Evident/Evidentc は変えていない）:

| 入力 | 中身 | 既存の概念 |
|---|---|---|
| モデル `Fixtures/Pipe.lean` | `normalize xs k = (xs.mapM validate).map (fun ys => ((ys.map pre).map (kernel · k)).map post)`。補助関数は `rot13`（kernel だけが使う）と `fold16`（kernel と post が使う）。未使用の `legacy`、定理 `pre_zero` | Lean の宣言 |
| Export `export.json` | `{"roots": ["Pipe.normalize"]}` | M3 と同じ（宣言名のリスト） |
| Layout `layouts/single.json`・`shared.json` | Lean の名前の接頭辞 → crate/module | M3 と同じ形式 |
| 実行計画 `plans/*.json` | 下の形式 | 新しい入力ファイル（概念は「どの宣言をどの compute site で realize するか」だけ） |

実行計画のファイル形式（実装したもの）:

```json
{"name": "gpu-kernel", "realize": {"Pipe.kernel": "gpu"}, "fallback": "none"}
```

- `realize`: Lean の宣言名 → `"cpu"` | `"gpu"`。書いていない宣言は CPU で realize する。
- `fallback`: `"none"` | `"cpu"`（`"cpu"` なら GPU の stage の CPU realization も出し、選ぶ関数を生成する。§6 で見送り候補とした）。
- 生成器が検査する規則（違反は終了コード 3 で拒否し、理由を `reject.json` に書く）:
  - r1: `gpu` にできるのは、Export の閉包にある pipeline の `map` stage で、型が `u32 × u32^n → u32`、かつ閉包が WGSL に印字できるものだけ
  - r2: 失敗しうるもの（`mapM` の stage、結果の型が `Except`）は `gpu` にできない
  - r3: 補助関数は plan で決めない（呼び出し元に従う。CPU と GPU の両方で realize されることがある）
  - r4: Export の閉包の外の名前は拒否する
- 設計: 連続する `gpu` の stage は 1 つの device segment にまとめ、生成した host コードは segment ごとに `run_segment` を 1 回呼ぶ。本物の runtime（`tools/gpu_runtime.rs`）は、upload 1 回、stage ごとに dispatch 1 回、readback 1 回で、中間の値を device に残すように書いた（コードを読んだ結果。実行していない）。

道具:

- `X1/Print.lean`（M3 の printer の写しを拡張した）:
  - Rust の印字: `Except` → `Result`、`ite (a = b)` → `if`、`Except.ok/error` → `Ok/Err` を足した
  - **WGSL の印字**を足した: 同じ断片から `u32` だけ。`let`・`ite`・構造体は受け付けない
  - **pipeline を読む関数**を足した: `Except.map g (Array.mapM v xs)` の形で、`g` が `Array.map` の入れ子のものだけを読み、stage のリストを JSON で返す。形が違えば読まない
- `tools/x1gen.py`:
  - plan を検査する
  - plan に従って、pipeline の根の Rust の雛形を作る（CPU の stage は `@@fn:@@` の穴、GPU の segment は `gpu.run_segment(...)` の呼び出し）。根の辺も、その雛形が名指すものに置き換える
  - その後は **M3 の `m3gen.plan`/`render` をそのまま**使う（閉包、layout の割り当て、可視性）
  - GPU の stage があれば、WGSL の閉包から `kernel.wgsl`（関数、binding、stage ごとの entry point）を作る
  - `gpu.rs` を置く。これは**生成器が持ち運ぶ固定の手書き runtime** で、`tools/gpu_runtime.rs` にある
  - `Cargo.toml` の外部依存（wgpu、pollster）を足す
- 参照値: Lean のインタプリタ（`scripts/Vectors.lean`）で出した。境界の 7 ケース（`[]`、`[0]`、`[1]`、`[2^32-1]`（検証エラー）、`[0,1,2,0xEFFFFFFF]`、有効と無効の混在、`[0xEFFFFFFF,0,0x0FFFFFFF]`）、xorshift（seed 2463534242、長さ 0〜64、4 本に 1 本は bit 28 を消さないのでエラーが混ざる）の 300 ケース、長さ 70000 の 1 入力（FNV-1a で比べる）。期待されるエラーは 62 ケース。
- 照合: ハーネスは手書き（`hand/common/check.rs`、fixture ごとに `work/*/src/main.rs`）。

## 3. 結果

### H1（plan は Export と Layout を変えない）: 成立(範囲を読み替えた上で。根の signature は変わる)

`out/h1-h5.txt` より（測定。生成器の報告 `gen/*/x1-report.json` を比べた）:

| fixture | layout と export の sha256 | クレート間の依存 | 根 | Rust に出る宣言の layout の割り当て |
|---|---|---|---|---|
| A（cpu） | 04b3afc6969c… / 34f75cb6de0d… | `pipe: []` | normalize | 基準 |
| B（gpu-kernel） | 同じ | 同じ | 同じ | A の部分集合（kernel と rot13 が Rust に無い） |
| B-fb | 同じ | 同じ | 同じ | A と同じ |
| F（gpu-pre-kernel） | 同じ | 同じ | 同じ | A の部分集合（pre、kernel、rot13 が無い） |

- plan で変わったもの（予測どおりで、H1 を否定しない）:
  - クレートの中のファイル（`gpu.rs`、`kernel.wgsl`）
  - `Cargo.toml` の外部依存（wgpu =30.0.2、pollster =1.0.3）
  - 根の Rust の signature（H3）
- **補足**: H1 の前半（入力ファイルのバイト一致）は、組み立てから当然そうなる。意味があるのは、Layout を書き換えずに生成とクレートの型検査が通ったことと、導出したクレートの構成が変わらないことのほう。

### H2（意味）

| fixture | どう実行したか | 結果 |
|---|---|---|
| A | cargo build（`RUSTFLAGS=-D warnings`）、ハーネスを実行 | 307 + 1 入力、不一致 0（測定） |
| D app_a / app_b | 共有クレート `pipe_core`（生成）と手書きの利用側 2 つ、`-D warnings` | どちらも不一致 0（測定） |
| B | **偽の device**（`hand/mock/gpu_mock.rs`）。生成した B の `lib.rs` の `pub mod gpu;` だけを偽物に差し替え、rustc の `-D warnings` で作った | 不一致 0。GPU では実行していない |
| F | 同上 | 不一致 0。測れたのは、生成した host コードが `run_segment` を 1 回、2 stage で呼ぶこと。upload 1・dispatch 2・readback 1 という数は、偽の device の作り（呼び出しごとに upload と readback を 1 つずつ数える）から必ずそうなる |
| B-fb | 同上。偽の device あり / 失敗する偽の device / device なし の 3 通り | どれも不一致 0 |
| B の WGSL（GPU 上） | — | **実行していない** |

- WGSL の検証: `naga` で B、B-fb、F の `kernel.wgsl` を検証し、どれも Validation successful だった。
- 偽の device は、stage の名前ごとに CPU の realization を呼ぶ。中身は gen/A の生成コードの写し（`hand/mock/cpu_stages.rs`）。
  - 確かめられるのは、**生成した host 側の順番、引数（`params`）の対応付け、エラーの層**だけ
  - WGSL の意味と、u32 の wrap が CPU と同じになることは、確かめていない
- 全部の入力は抜き出したもの（サンプル）で、全数ではなく、証明でもない。

### H3（plan で変わるもの）: 予測どおりに現れた（コードを読んだ結果と型検査。GPU の実行時の挙動は測っていない）

B の生成コードの API:

```rust
pub fn normalize(gpu: &crate::gpu::Gpu, xs_p0: &[u32], k_p1: u32)
    -> Result<Result<Vec<u32>, u32>, crate::gpu::GpuError>
```

A は `pub fn normalize(xs_p0: &[u32], k_p1: u32) -> Result<Vec<u32>, u32>`。違いを制約として記録する:

1. **引数と型**: device の文脈 `&Gpu` を受け取るようになり、新しい型 `Gpu`、`GpuError` が増えた（B-fb では `Ran` も）。
2. **エラーの層**: 外側が realization のエラー、内側がモデルの `Except`。偽の device での実行（観察）:
   - 注入した device のエラー → `Err(Mock("injected"))`
   - device に行く前の検証エラー → `Ok(Err(4294967295))`
3. **エラーの種類**（`tools/gpu_runtime.rs`）: NoAdapter、RequestDevice、TooLarge{len,max}（`max_compute_workgroups_per_dimension × 64` と `max_storage_buffer_binding_size/4` の小さいほう）、UnknownStage、Device（validation scope）、DeviceLost、Map。どれも**実際には起こしていない**。
4. **同期か非同期か**: wgpu は非同期。生成した API は pollster で待つ同期の窓口にした（選んだこと）。非同期の API にすると、利用者の型（`async fn`、実行器）が変わる。
5. **空の配列**: 大きさ 0 の storage binding は作れないので、ホストで特別扱いした（モデルには無い場合分け）。
6. **資源**:
   - Vulkan の driver が要る
   - 外部依存が増え、debug build で 250 MB を超えた（測定。上限で止めた）。型検査だけなら 50 MB だった（測定。消した）
7. **uniform**: `vec4<u32>` を 1 つ使い、ホストの `[u32; 4]` と WGSL の宣言を同じ生成器から出している（下流の実例 3 の「1 か所から出す」に当たる、いちばん小さい例）。16 byte の埋め草は、この形では問題にならない。

### H4（陰性対照）: 未達（判定できない）

事前登録は各対照の検出を求めていた。(a) を実行していないので、H4 全体は判定できない。偽の device は stage の名前で CPU の realization を呼び、WGSL を使わない。そのため Bwrong も通してしまい、(a) の代わりにならない。

| 対照 | 結果 |
|---|---|
| (a) 誤った WGSL（`rot13(x*C)+k` → `rot13(k*C)+x`、`gen/Bwrong`） | **実行していない**（GPU を実行できない）。cargo check は通り、**naga も Validation successful**。意味の誤りは naga では見つからないので、実行して比べるほかない |
| (b) `{"Pipe.validate": "gpu"}` | 拒否（r2、r1×2。WGSL の断片の外の `Except`） |
| (c) `{"Pipe.fold16": "gpu"}` / `{"Pipe.legacy": "gpu"}` | それぞれ r3 / r4 で拒否 |
| (d) 参照値を 1 つ変える | A の照合で不一致 1 として検出（`out/neg/result.txt`） |

### H5（plan による tree shaking）: 予測どおり

`// lean:` の印を数えた（測定）:

| fixture | Rust | WGSL |
|---|---|---|
| A | fold16、kernel、normalize、post、pre、rot13、validate | — |
| B | fold16、normalize、post、pre、validate | fold16、kernel、rot13 |
| B-fb | A と同じ | B と同じ |
| F | fold16、normalize、post、validate | fold16、kernel、pre、rot13 |

- `legacy` と `pre_zero` は、どこにも出なかった。
- `fold16` は CPU と GPU の両方で realize された（1 つの宣言が 2 つの realization を持つ）。
- GPU の plan で CPU の kernel を残すには、plan に `"fallback": "cpu"` が要る。
- 決定性: 4 つの plan で 2 回ずつ生成し、バイト一致した。

## 4. C・E・F の表現可能性（設計の確認。F だけは偽の device で実行した）

**C（同じ kernel の CPU 版と GPU 版）**

- 実装した B-fb は、`normalize(gpu: Option<&Gpu>, ..) -> (Result<..>, Ran)` で、GPU のエラーのとき CPU で計算し直す。
- これは後から届いた方針（黙って振り替えない、実行時の切り替えは範囲外）に反するので、**見送り候補**とする。
- 代わりの案 `plans/design/C-two-entries.json`: 名前付きの関数を 2 つ生成し（`normalize_gpu`、`normalize_cpu`）、どちらを呼ぶかは利用者（手書きのコード）が決める。
- 生成器に要るもの: entry ごとの plan、同じ根から複数の Rust の関数を作ること。
- [推論] リスク: この案は「新しい概念は要らない」とは言えない。`entries` は Rust の関数名（API）を plan に書かせるので、Export の責務が plan に漏れる（E で退けた「plan にクレートの名前を書く」と同じ形）。`realize` の値の型も、文字列からリストに変わる。
- **表現できないこと**: CPU 版と GPU 版が別の Lean の関数で、定理で結ばれている場合（要素単位と packed word 単位）。いまの plan は「1 つの宣言 → compute site」しか言えない。`{"Pipe.kernel": {"gpu": "Pipe.kernelPacked", "by": "<定理名>"}}` のように、realization の代わりの宣言と、それを結ぶ定理を名指す必要がある。定理名は既存の Lean の概念だが、「この定理で置き換えてよい」という関係は新しい概念になる。

**E（複数クレート: 共有モデルを CPU と GPU で別々のクレートが realize する）**

- 必要なのは、`Pipe.kernel` の GPU 版と host の合成を `pipe_gpu` クレートに、CPU の stage を `pipe_core` に置くこと。
- M3 の layout は「Lean の接頭辞 → 1 つのクレート」なので、**同じ宣言の realization ごとに別のクレートを割り当てられない**。plan にクレートの名前を書くと、Layout の責務が plan に漏れる。
- 必要になるのは、layout の割り当てを realization（compute site）で修飾する拡張。これは新しい概念に当たる。作者の判断を待つ。
- M3 の B と同じく、`pipe_gpu` が `pipe_core` の validate、pre、post を使うので、API でないものが `pub` になると予想する（推論）。

**F（GPU の kernel を 2 つ続け、中間の値を device に残す）**

- **実装した**（plan `gpu-pre-kernel`）。測れたのは、生成した host コードが 1 回の呼び出しで `run_segment` を 1 回、2 stage で呼ぶこと（偽の device で測定）。偽の device が数える upload 1・dispatch 2・readback 1 は、偽物の作りから必ずそうなる数で、証拠にならない。本物の runtime が中間を device に残すことは、コードを読んだ結果だけ（`gpu_runtime.rs` の `run_segment`）。実際の device では未確認。
- residency はファイルに書かず、「連続する gpu の stage」から導いた。
- **表現できないこと**:
  - 2 回の API 呼び出しをまたいで buffer を device に残すこと
  - 別の根どうしで buffer を共有すること
  - どちらも、device 上にある値の handle 型が API に必要になる。新しい概念で、作者の判断を待つ。

## 5. 予測していなかった欠陥と注意（観察）

1. **B-fb の `Ran::Gpu` の表示が誤っていた**: 失敗する偽の device で、検証エラーで device に行かなかった 62 ケースが `Ran::Gpu` と表示された。「GPU で計算した」ではなく「GPU の経路を選び、device のエラーが無かった」の意味になっている。空の配列も device を使わない。
2. **stage の追加の引数が 4 つを超える場合を検査していない**（uniform は `vec4<u32>` 1 つ）。超えると壊れた Rust が出るはず（未確認）。本来は r1 で拒否すべき。
3. **WGSL の auto layout の都合**: 追加の引数が無い stage では binding 2 が layout から消える。`_ = params;` を entry point に足して保った。生成器が target ごとの癖を持つ例。
4. **WGSL の定数式**: WGSL では定数式どうしの u32 の overflow がシェーダの作成エラーになる。リテラルどうしの積を含むモデルなら CPU と GPU で扱いが割れるはず（推論、未確認）。
5. **pipeline を読む関数は、決まった形しか読めない**: `Except.map` と `Array.mapM` と `Array.map` の入れ子だけ。別の書き方（do 記法、match）は読めない。JSON の stage のリストは、事実上の小さな IR になりつつある（リスク）。

## 6. 採用候補と見送り候補（この実験の範囲での提案。決めない）

- **採用候補**:
  - Export と Layout は M3 のまま、実行計画を独立した入力にする
  - plan は Lean の宣言名で compute site を指し、規則 r1〜r4 で拒否する
  - realization のエラーはモデルの `Except` と別の層で返す
  - 連続する GPU の stage から segment と residency を導く
- **見送り候補**:
  - 実行時の自動の fallback（B-fb の形）
  - plan にクレートの名前を書くこと（E）
- **作者の判断待ち**:
  - realization で修飾した layout（E）
  - 代わりの宣言と定理による realization（C の packed 版）
  - device 上にある値の handle 型（F の、呼び出しをまたぐ場合）

```mermaid
flowchart LR
  M[Lean model<br/>Fixtures/Pipe.lean] --> D[dump: templates Rust/WGSL<br/>+ pipeline stages]
  E[Export<br/>export.json] --> G
  L[Layout<br/>layouts/*.json] --> G
  P[Execution plan<br/>plans/*.json<br/>compute site per decl] --> G
  D --> G[x1gen: plan check r1-r4<br/>root template per plan<br/>then M3 layout step]
  G --> R[Rust crate lib.rs<br/>Cargo.toml]
  G --> W[kernel.wgsl]
  RT[gpu runtime<br/>fixed hand-written text] --> R
```

## 7. 環境と逸脱

- 環境:
  - rustc/cargo 1.97.1
  - Lean v4.36.0
  - naga 30.0.2
  - wgpu =30.0.2（features std、parking_lot、vulkan、wgsl）、pollster =1.0.3
  - Vulkan の driver: lavapipe。`vulkaninfo` によれば llvmpipe（LLVM 20.1.2, 256 bits）、Mesa 25.2.8、apiVersion 1.4.318。**wgpu から adapter を取ったことは無い**（実行ファイルを作れなかった）
  - `CARGO_TARGET_DIR` は共有の target、`CARGO_INCREMENTAL=0`、`CARGO_PROFILE_DEV_DEBUG=0`、`--offline`
- 逸脱:
  1. GPU で実行していない。事前登録の B は「adapter があれば GPU、無ければ B-fb を CPU で」だったが、build できなかったため、**偽の device を使う方法を事後に足した**。
  2. B、B-fb、F の cargo check は `-D warnings` なしで行った（`RUSTFLAGS` を変えると、キャッシュした依存の指紋が変わるため）。ログに警告は 0 件。偽の device で作った版は `-D warnings` で作った。
  3. H4(a) は実行していない。
  4. 後から届いた前提（§1）は、解釈にだけ使った。
- 容量:
  - 中断した build で増えた 249 MB は、作った時刻で選んで消した
  - 型検査で増えた 50 MB と、自分の fixture のクレートも消した（`cargo clean -p`）
  - 共有の target は 1009 MB に戻した（開始時と同じ）
  - このディレクトリは 24 MB（そのうち `.lake` は数 MB）
- 区別:
  - 測定: H1 の比較、A と D の照合、偽の device での照合、H5 の数、決定性、容量
  - 並べた対照は全件実行した: 規則 r2〜r4 の 3 つの plan（r1 を単独で破る plan は試していない）
  - サンプル: 307 ケース + 1 入力
  - コードを読んだ結果: H3 の 1、3、4、5
  - 推論: §4 の E の pub の漏れ、§5 の 2 と 4
