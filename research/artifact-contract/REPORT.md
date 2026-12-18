# P2: 生成物の記録と、再生成の変更の分類(研究記録。採用ではない)

対象の Issue: 「再生成の変更を、論理 API・物理 API・内部だけ・計算場所だけ・保証の変更に分けられない」(#763)。
方針は #761 への保守者の判断 2・8・9・10・12・13。環境は Python 3.13(jsonschema 4.26)、rustc 1.97.1(x86_64-unknown-linux-gnu)、
naga 30.0.2(`Bpost` の WGSL の検証だけに使用)。Lean・Cargo のビルド・GPU での実行はしていない。
**ここにあるものは Evidentc の出力ではなく、保証の対象でもない。** 保証の manifest は分類を試すために作った架空のもので(§3)、
コードについて何も主張しない。独立した査読(「修正のうえ合格」)を受けて改訂し、指摘はすべて反映した(§1)。

証拠の水準: **[測定]** ここで実行した、**[読解]** ファイルを読んだ、**[仕様]** 言語仕様による(実行していない)、**[推論]**。

## 0. 要約

- 1 回の再生成につき 2.8〜10.0 KB の記録(`schema.json`、例は `records/`)で、事前登録したすべての組を分類できた。ただし試作の
  事後修正のあと: 分類を変えたもの 2 つ、記録の中身だけを変えたもの 1 つ、診断の文だけを変えたもの 1 つ(§1)[測定]。
- **事前登録のとおりの実行(run 1)では H-cls は反証された**: 27 組のうち 26 組が完全一致。P の再現率 8/9、S の適合率 5/6。
  誤りはどちらも同じ 1 組(P06: 1 つの crate の中に inline module を持つ配置)で、読み取りの不具合と広すぎる S の規則が原因。
  修正後(run 2〜4)は 27/27、すべての分類で適合率・再現率とも 1。失敗を見てから直したので、**独立した確認ではない** [測定]。
- 陰性対照 7 件は、どの実行でも予想どおりの集合になった。内部だけと称した物理 API の変更(N1)、落とした claim(N2。満たされない
  要求も表示)、API でない `pub` の補助関数の改名(N3)、記録の一覧の並べ替え(N4。鍵の順は試せていない。§4)[測定]。
- 記録を使わない素朴な比較(`pub` の行・Cargo・ファイルの差分)は 7/27。N1 と N2 を見逃し、N3 と P17 を物理 API の破壊と誤った(H-base は成立)[測定]。
- 記録は保証の manifest をパスと SHA-256 で参照し、claim を写さない。査読のあと、これを schema で強制し(最上位と `guarantee` に
  `additionalProperties: false`)、分類器は記録したハッシュと違う manifest を拒むようにした [測定]。導出ではなく写しなのは、
  Export の `roots`・`requires`、研究用の生成器の報告の入力ハッシュ・配置の割り当て・計算場所(`realizations`)。
  **したがって S の分類は生成器の自己申告を信用している**。M3 はすべての宣言を CPU とする決め打ち [読解: `record.py`]。
- main にはすでに多くの仕組みがある: 生成ファイルの一覧と作り方(`generate.sh`)、再生成の差分の検査(`check.sh`)、`wgpu`・`pollster`
  を任意にした手書きの Cargo.toml、WESL の export の一覧のモデル(§5)。新しいのは物理 API の記録、対応 API と触れるだけの項目の
  区別、計算場所、変更の分類。
- 限界(Q1): 外から見た形が同じで WGSL だけが間違っているもの(`Bwrong`)は「内部だけ」に分類される。記録はインターフェースを
  分類するもので、正しさは見ない。manifest が変わらなければ、この誤りは記録からは見えない [測定]。

## 1. 事前登録・修正・逸脱

- `PREREG.md` の sha256 は `d5430bccefa16ba51ee846ea3e5f4bed4f6ef696d892a1cc56222d2867df08d3`、固定は 2026-12-18T01:48:33Z、読み取り専用。
  それまでに X1・M3 の出力と変種の Lean の差分を読み、main `6b164d73e5a4` の上流ファイルを **8 つ**取得した(PREREG には 4 つと書いた)。
  読んだのは `tests/generation/expected/manifest.json`(構造と claim)、`Evidentc/Claim.lean`(冒頭)、`Evidentc/Report.lean`
  (manifest・claim を grep)、`Evidentc/Fingerprint.lean`。`Evidentc/Backend/Capability.lean` は "realiz|manifest|profile" を grep した
  だけ(該当なし)。`Evidentc/Transform/Refusal.lean`・`Evidentc/Wesl/Package.lean`・`std/Evident/Verification/Assurance.lean` は開いて
  いない。査読のあと、§5 のために `tests/generation/generate.sh`・`check.sh`・`expected/Cargo.toml` を取得した。固定の前に生成器も分類器もなかった。
- 最初の実行の前の選択(事前登録の「`#[doc(hidden)]` は対応 API の集合に関わらない」の範囲内): `doc_hidden` は対応 API の各項目に
  記録するが、P の比較からは外す。
- 事後修正 1(run 2。P06 が変わった): Rust の読み取りが inline の `pub mod x { ... }` を扱えるようにした(M3 の単一 crate の配置 A・C)。
- 事後修正 2(run 2。P06 が変わった): S は、両方の側で出力された宣言についてだけ計算場所を比べる。run 1 では Export ALL で増えた
  宣言を計算場所の変更と数えた。宣言の増減は L(roots)と I(配置の割り当て)で捉えている。
- 事後修正 3(run 3。記録の中身だけ): シグネチャの読み取りで括弧の対応を取る。タプルを返す `Bfb` が崩れていた。分類が変わらない
  証拠は `out/run2.txt` と `out/run3.txt` がバイト単位で同じこと。
- 事後修正 4(run 2。診断の文だけ。初版のこの報告では書き漏らした): 「doc(hidden) marks of supported items」の診断を出す条件
  (`classify.py` の内部変更の部分)を「`doc_hidden` だけが違う」ときに絞った。P01・P02・P07〜P10・N1 の余計な注記が消えた。
- 査読による修正(run 4。分類は変わらない。`out/run3.txt` と `out/run4.txt` の違いは足した schema の行だけ): レイアウトの項目を
  repr(C) の予測と名付け直した(§4)。最上位と `guarantee` に `additionalProperties: false`。分類器が `guarantee.sha256` を確かめる
  (`out/hashcheck.txt`: ハッシュを改ざんすると終了コード 1)。`run.py` がすべての記録を schema で検査し、`claims` を写した記録が
  拒まれることも確かめる。
- 事前登録からの逸脱:
  - PREREG §5(H-layout)は、uniform の整列の違いを記録が「無害」と示すと予想した。記録にあるのは `size_match` だけで、無害という
    判断はこの報告の文 [推論]。
  - `Bwrong` には生成器の報告がないので(WGSL だけが違う)、Q1 では B の報告を使った。
  - P11 では報告の `external_deps` の文字列も直したが、記録はそれを読まない。
- `p2` には以前の別の作業のファイル(`bin/`・`e1/`・`mut/`・`*.log` など)がすでにあった。触っておらず、この記録には含めない。
- 査読のあと、リポジトリの管理のため(`scripts/placement-collect.py`)、fixtures の `Cargo.toml` の隣に `Cargo.lock` を足した。ここに記録した出力は変わらない。ただし、この枝を取り出して `fixtures/Bpost` に `x1gen.py` をもう一度実行すると、`Bpost.MB.json` にその `pipe/Cargo.lock` が 1 つ増えて載る。`x1gen.py` はディレクトリを空にせず、`record.py` は中のファイルをすべてハッシュするためである。

## 2. 記録(`p2-artefact-record/0`)

再生成 1 回につき JSON 1 つ。生成器の出力だけから作り、生成器の入力にはしない(§5)。一覧は、各要素を識別する鍵で集合として比べる。

| 部分 | 内容 | 出どころ | 既存の記録との関係 |
|---|---|---|---|
| `inputs.export_sha256` | Export のファイルのハッシュ | 導出 | Export(#754 の研究の形式) |
| `inputs.generator_inputs_sha256` | export・layout・plan のハッシュ | 生成器の報告の**写し** | 研究用の報告(X1) |
| `logical.roots`・`logical.requires` | Export の root、要求する claim(`requires` は仮の拡張) | Export の**写し** | 検査器が Export を読むなら、Export のハッシュで置き換えられる |
| `logical.per_root` | Lean の型の指紋、閉包の値の指紋、モデルのエラー層の数(`Except`) | Lean の dump から導出 | `Evidentc.Fingerprint` の層と同じ仕組みで、対象が違う(root ごとの閉包)。写しではない |
| `logical.api_types` | API の構造体のコンストラクタの型の指紋 | 導出 | M4 の保守的な鍵 |
| `guarantee` | 保証の manifest のパスと SHA-256 | 参照(schema で強制、ハッシュを確認) | claim は #604 の manifest に残る |
| `realizations.sites`・`.fallback` | 出力された宣言ごとの計算場所、fallback | 生成器の報告(`rust_decls`・`wgsl_decls`・`fallback`)の**写し**。M3 は決め打ちで CPU | S の分類はこの自己申告を信用する。#81 は選んだ realization の記録を提案(main にはない) |
| `realizations.segments` | デバイスの区間 | 導出: 報告の `gpu_stages` を dump のパイプラインの順でまとめる | 新規 |
| `physical.api` | 対応 API の項目: パス、引数名を除いて正規化したシグネチャ、`async`、デバイスのハンドルの引数、エラー層(モデル・realization)、enum の variant、構造体のフィールド | 生成された Rust から導出 | 新規。main の WESL のパッケージのモデル(`Evidentc/Wesl/Package.lean`)は WESL のモジュールごとの export の一覧だけを持つ |
| `physical.required_resources` | GPU のデバイスのハンドル、wgpu の backend の feature、instance の backend | 導出(Cargo の feature と runtime の文) | 新規 |
| `physical.accessible_not_supported` | それ以外の `pub` の項目と `doc(hidden)` の印 | 導出 | M3 の研究用の項目 `pubnotapi` が一部の写し |
| `assignment`・`crate_graph` | 宣言 → crate・module・Rust 名・可視性、crate の依存 | 生成器の報告の**写し** / Cargo.toml から導出 | 研究(M3 の配置の段) |
| `files` | パス、SHA-256、持ち主(`gen:model`・`gen:runtime-text`・`gen:build`・`hand`)、役割 | 導出 | main の `generate.sh`(ファイルの一覧と作り方をコメントで)と `check.sh`(再生成の差分)と重なる。main にはハッシュと持ち主つきの機械可読な一覧はない |
| `layouts` | host: Rust の型・repr・repr(C) の順で**予測した**大きさ・整列・位置・バイト順。device: WGSL の型・アドレス空間・大きさ/stride・整列。境目 `api` か `internal`。`size_match` | 導出 | 新規 |
| `dependencies` | crate ごと: 名前・版の要求・feature・既定の feature・`optional` | 生成された Cargo.toml から導出 | main の手書きの参照用 Cargo.toml と重なる(§5)。再生成ごとの構造化した記録としては新規 |
| `generator_note` | 自由な文 | 報告 | 分類器は読まない |

対応 API = Export の root + API の型(生成器の `api`)+ runtime の文の持ち主が対応と宣言した項目(`Gpu`・`Gpu::new`・`GpuError`、
fallback があるときは `Ran`)。runtime の項目は Lean から導けないので、記録の生成器の中の固定の表にした(設計上の選択)[読解]。

例: X1 の B(抜粋)[測定]。
`pipe::normalize: fn normalize(&pipe::gpu::Gpu, &[u32], u32) -> Result<Result<Vec<u32>, u32>, pipe::gpu::GpuError>`、
エラー層はモデル 1・realization 1、blocking、必要な資源は `gpu-device`(backend の feature は `vulkan`)。
触れるが対応 API でない項目が 9 つ(`run_segment`・`max_len`・`Gpu` の公開フィールド 4 つ・`Ran`・`pub mod gpu`・`pub use`)。

## 3. 方法と再現

- 道具(`tools/`): `record.py`(記録の生成)、`classify.py`(PREREG §2 の規則)、`baseline.py`、`make_inputs.py`(仮の manifest・
  Export・手で加えた変更)、`run.py`(全組。記録は 2 回ずつ作る。schema の検査)、`layoutcheck.py`(rustc の const の表明)。
  `x1tools/` は X1 の生成器をそのまま写したもの。
- 入力: X1 の A・B・Bfb・D・F・Bwrong、X1 の dump `out/pipe.jsonl`、layout と export。これらの X1 の出力は研究の Draft PR
  「Research: execution plan fixtures and runtime dependencies from the compiler IR」(https://github.com/kamiazya/takakazu/pull/761 のコミット
  b8e04b27bc90c84feebb42ce7c3f217b97c1c579、`research/execution-plan/` の下)で公開されている。M3・M4 の出力(配置 B と全再生成 `sig`・`type`・
  `pubbody`・`priv`・`proof`・`unused`・配置 B2、M3 の A・C、dump の `out/shop.jsonl`・`out/m4/*.full.jsonl`)は**公開されていない**。
  M3・M4 の組(P01〜P04・P06・P15・N3・N5〜N7)は、今は公開の PR からは再現できない。
- コマンド(`S` は X1・M3 の出力 `S/x1`・`S/m3` の親、`p2` はこのディレクトリ):

  ```sh
  python3 -I p2/tools/make_inputs.py S p2
  python3 -B p2/x1tools/x1gen.py S/x1/out/pipe.jsonl S/x1/layouts/single.json S/x1/export.json \
      p2/plans/gpu-post.json p2/fixtures/Bpost          # Bpost。終了コード 0
  naga p2/fixtures/Bpost/pipe/kernel.wgsl              # "Validation successful"
  python3 -B p2/tools/run.py S p2                      # records/ と out/results.json。表示は out/run4.txt
  python3 -I p2/tools/layoutcheck.py S p2              # out/layoutcheck.txt
  bash p2/tools/hashcheck.sh                           # out/hashcheck.txt(ハッシュを改ざん。exit=1)
  ```

  同じ `x1gen.py` の写しで X1 の B がバイト単位で再現した [測定]。
- 手で加えた変更: `A-rot`・`B-async`・`B-metal`・`B-runseg`・`B-n1`・`M3B-n3`・`M3B-n7`(PREREG §4)。
- 仮の manifest(`manifests/`)は `tests/generation/expected/manifest.json` の claim の形式に合わせた。

## 4. 結果

27 組(P01〜P20、N1〜N7)での分類ごとの値 [測定]:

| 分類 | run 1(事前登録どおり)TP/FP/FN | run 1 適合率 / 再現率 | run 4 適合率 / 再現率 | 素朴な比較 適合率 / 再現率 |
|---|---|---|---|---|
| L 論理 API | 6/0/0 | 1 / 1 | 1 / 1 | – / 0 |
| P 物理 API | 8/0/1 | 1 / 0.89 | 1 / 1 | 0.70 / 0.78 |
| S 計算場所 | 5/1/0 | 0.83 / 1 | 1 / 1 | – / 0 |
| G 保証 | 6/0/0 | 1 / 1 | 1 / 1 | – / 0 |
| I 内部だけ | 5/0/0 | 1 / 1 | 1 / 1 | 0.22 / 0.40 |
| 集合の完全一致 | 26/27 | | 27/27 | 7/27 |

組ごと(run 4。run 1 との違いは P06 = {L, S} だけ)[測定]:

| id | 変更 | 予想 = 結果 | 備考 |
|---|---|---|---|
| P01 | M3 `sig` | L P | `discount` の引数が増える |
| P02 | M3 `type` | L P | `Price` にフィールドが増える。API のレイアウトの予測が 8 → 12 バイト |
| P03 | M3 `pubbody` | L | `score` の値だけ |
| P04 | M3 `priv` | L | 非公開の `roundDown` が、公開の `total` の値を変える |
| P05 | Export に `requires` を足す | L | ファイルは同じ |
| P06 | M3 A → C | L P | root と crate のパス |
| P07 | X1 A → B | P S G | デバイスの引数、外側のエラー層、wgpu、kernel を GPU へ、claim の違い |
| P08 | X1 A → D | P | crate 名 `pipe` → `pipe_core` だけ。素朴な比較は I |
| P09 | B → Bfb | P S | `Option<&Gpu>`、タプルを返す、fallback |
| P10 | `Gpu::new` を async に | P | |
| P11 | backend を vulkan → metal | P | 必要な資源と依存の feature |
| P12 | B → F | S | `pre` を GPU へ。シグネチャ・依存は同じ |
| P13 | B → Bpost | S | GPU で動くのが `kernel` から `post` に |
| P14 | B → F(段ごとの claim) | S G | |
| P15 | M3 の配置 B → B2 | I | API でない `pub` の `net` が crate を移り非公開に。素朴な比較は P |
| P16 | 非公開の `rot13` の Rust 名を変える | I | |
| P17 | `run_segment` → `run_stages`(pub だが対応 API でない) | I | 素朴な比較は P |
| P18〜P20 | status を下げる・scope を狭める・claim を足す | G | ファイルは同じ。素朴な比較は {} |
| N1 | `GpuError` に `Timeout`、注記は「内部だけ」 | P | 素朴な比較は I(variant の行は `pub` の行でない) |
| N2 | claim を落とす。ファイルは同じ | G + 「満たされない要求 normalize_matches_reference=tested」 | 素朴な比較は {} |
| N3 | `apply_rate`(pub、API でない)を改名 | I | 素朴な比較は P |
| N4 | 記録の一覧(と鍵)を並べ替える | {} | 試せたのは一覧の並べ替えだけ。JSON は dict として読むので、鍵の順はもともと効かない |
| N5 | 証明だけの変更 | {} | |
| N6 | 使われない定義の変更 | {} | |
| N7 | 対応 API の `total` に `#[doc(hidden)]` | I + 補助の lint | |
| Q1(探り) | WGSL の被演算子の入れ違い(`Bwrong`) | I | 形は同じ。正しさの検査ではない |

ほかの測定:

- 決定性: 32 の記録はどれも 2 回の生成でバイト単位で同じ。run 1 の全体をもう 1 回実行しても `results.json` は同じ [測定]。
- schema: 33 の記録ファイル(32 と並べ替えた写し)はすべて合う。持ち主が未知の記録と、最上位に `claims` を写した記録は弾かれる [測定]。
- manifest のハッシュ: `guarantee.sha256` が manifest と合わない記録は拒まれる(`out/hashcheck.txt`)[測定]。
- H-layout: `record.py` はフィールドの位置を **repr(C) の順**で計算する。M3 の `Price`(既定の repr)では、その予測(8/4/0,4、
  `type` のあとは 12/4/0,4,8)が x86_64 の rustc の `size_of`・`align_of`・`offset_of!` と一致した(const の表明。大きさを違えると
  E0080 で落ちる)[測定]。ただし一致したのは**すべてのフィールドの整列が同じだったから**。`{u8, u32, u8}` では記録の予測は 12、
  既定の repr の rustc は 8 [測定: `layoutcheck/mixed*.rs`]。そこで記録はこの値を repr(C) の予測と書き、repr(Rust) では保証され
  ないと明記する。shader と共有する構造体には `#[repr(C)]` が要る [推論]。X1 の uniform: host の `[u32; 4]` は 16/4 [測定、rustc]、
  WGSL の `vec4<u32>` は 16/16 でリトルエンディアン [仕様]。大きさは一致し、整列の違いはバイトの写しでは問題にならない
  [推論。記録には書いていない。§1]。
- H-dep: CPU だけの記録 18 個(A・D・M3 とその変種)に `wgpu` はない [測定]。GPU の記録 14 個はどれも、CPU のコードと同じ crate に
  `wgpu` と `pollster` を**任意でない**依存として持つ [測定]。X1 の研究用の生成器は判断 10 を満たしていない。公平のために書くと、
  main の手書きの参照用 crate(`tests/generation/expected/Cargo.toml`)はすでに満たしている。`wgpu` と `pollster` はテスト用の
  feature `gpu-test` で有効になる任意の依存 [読解]。
- 補助の確認(判断 12): 触れるが対応 API でない項目は B 9、Bfb 8、M3 B 2、M3 A 3、M3 C 3。**どれにも** `#[doc(hidden)]` はない [測定]。
  区別できるのは記録だけ。逆向きの lint は N7 で確かめた。

## 5. どこに何を置くか

| 記録 | 持つもの | 持たないもの |
|---|---|---|
| 範囲を限った保証の manifest(#604。main では `lake exe generate manifest` が書く `tests/generation/expected/manifest.json`) | target・layer・status・evidence・scope・build profile・further の支えつきの claim、入力の層の指紋(model・contract・mapping)、静的なコスト | 出力ファイル、物理 API、依存、計算場所 |
| main の生成テストの仕組み(`tests/generation/`) | `generate.sh`: 生成ファイルの一覧と作り方(コメント)、`check.sh`: `expected/` との再生成の差分(`diff -r`)、生成された Rust(`expected/src/*.rs`)と WESL のパッケージ `generation_reference`、`wgpu`・`pollster` を任意(`gpu-test`)にした手書きの `expected/Cargo.toml`、`Evidentc/Wesl/Package.lean`: manifest が並べる WESL のモジュールごとの export の一覧 | ハッシュと持ち主つきの機械可読なファイル一覧、Rust の物理 API、対応 API と触れるだけの項目の区別、計算場所、変更の分類 |
| realization の manifest(#81。提案だけで main にない) | realization ごとの claim・誤差の上限・コスト、どれを選んだか・なぜか | どこで動くか、生成された Rust の API |
| Export(#754) | Lean の root、要求する claim(研究のアーキテクチャの案。研究の形式は root だけ) | 物理的なもの |
| 新しい記録(この試作) | 論理の指紋、計算場所と区間、対応 API と触れるだけの項目の区別、必要な資源、持ち主つきのファイル一覧、共有のレイアウト、外部の依存、manifest への参照 | claim(参照する)、コスト、誤差の上限 |

main との重なり:

- **ファイル一覧 ↔ 差分の検査**: `generate.sh` が生成するファイルを記し、`check.sh` がずれを止める。記録は再生成ごとにハッシュと
  持ち主を足し、生成器を回し直さずに 2 回の再生成を比べられるようにする。本番にするなら、ファイル一覧は `generate.sh` と同じ源から
  導き、2 つ目の一覧を持たないべき [推論]。
- **依存 ↔ 手書きの Cargo.toml**: main は依存を手で持つ。記録は生成物にある Cargo.toml から読むだけで、依存を観測するが所有しない。
- **WESL の export の一覧**: `Evidentc/Wesl/Package.lean` がすでに WESL のモジュールごとの公開名をモデルにしている。記録の
  `physical.api` は Rust 側の対応物で、WGSL・WESL には新しい一覧を作らずこのモデルを使うべき [推論]。

新しい IR になる危険(判断 2・13): 記録は出力(生成ファイル・生成器の報告・Lean の dump)だけから作り、生成器の入力には決してしない。
指示を持たない: 計算場所と配置の割り当ては観測で、それを決めた入力(Export・layout・計算場所の plan)はハッシュ(`inputs`)で参照し、
編集できるものとして書き直さない。共有データのバイトの見方は、観測したレイアウトとしてだけ現れる。利用者が生成を操るために記録を
編集し始めたら、それは新しい IR になっている。ここが守るべき線 [推論]。

リポジトリの現状 [測定、takakazu の main `6b164d73e5a4` の木]: main に `crates/` はない(生成したカーネルの crate は #604 で退役した)
ので、`crates/` の下のモデルごとの manifest は今はない。出しているのは上の生成テストの出力(manifest の鍵は `model, state, fixtures,
layers, cost, claims`。claim 35 個)と、実験ごとの `tested-claims.txt`・`ci.json`・`cost.json`。

候補(提案で、決定ではない):

- claim は保証の manifest にだけ置き、記録からはハッシュで指す [測定: ここの G の組はすべてこれで足りた]。
- 検査器に Export のファイルを渡すなら、`logical.roots`・`requires` は Export のハッシュだけにする [推論]。
- 計算場所は生成器の報告を信用せず、生成されたコード(realization ごとの印など)から導く [推論]。
- 実行の claim を、測ったファイルのハッシュに結び付ける。新しい証拠なしに shader が変わると G として出る(Q1)[推論、未検証]。

## 6. 限界と妥当性への脅威

- fixture・変更・規則・予想は 1 人が書いた。最終の 27/27 は、run 1 の失敗を見てからの修正のあとの値。
- S は生成器の報告(`rust_decls`・`wgsl_decls`・`gpu_stages`・`fallback`)を信用する。M3 は規則で CPU。計算場所を偽る生成器は見つけられない。
- G の規則は各 claim の status・scope・target・layer・build profile を読む。上流の `ManifestClaim` の `further` の支えは読まない
  (ここの manifest には無い)。
- Rust の読み取りはこの fixture に合わせた行と括弧の走査で、Rust の parser ではない(macro・`cfg`・generics・trait の impl・
  複数行の属性は扱わない)。再 export を別名として記録しない: `pipe::Gpu` は `pipe::gpu::Gpu` として現れる。
- レイアウトの位置は repr(C) の順の予測。repr(Rust) では rustc だけが知っている(§4)。
- `Result` でない値で運ぶエラー(Bfb の `Ran::CpuAfterGpuError`)は realization のエラー層 0 と数える。
- 閉包の指紋は Lean の名前を含むので、Lean の補助関数の改名は L(値)の変更に見えるはず(未検証)。試したのは Rust 側の改名(P16)だけ。
- 「計算場所だけ」は、claim を root ごとに書いたとき(P12)にだけ純粋で、段ごとに書くと {S, G} になる(P14)。分類は manifest の
  書き方に依存する [架空の manifest での測定]。
- `hand` のファイルの持ち主は試していない(使った木に手書きのファイルがない)。
- manifest は架空。GPU では実行していない。WGSL のレイアウトは仕様からだけ。M3・M4 の入力は公開されていない。

## 7. ファイル

`research/artifact-contract/` の Draft PR に入れる候補:

- `PREREG.md`・`PREREG-SHA256.txt`・`PREREG-TIME.txt`・`REPORT.md`・`REPORT-en.md`・`schema.json`
- `tools/record.py`・`tools/classify.py`・`tools/baseline.py`・`tools/make_inputs.py`・`tools/run.py`・`tools/layoutcheck.py`
- `plans/gpu-post.json`・`manifests/*.json`(9)・`exports/*.json`(3)
- `records/*.json`(32 の記録と `A.MA.permuted.json`)
- `out/results.json`・`out/results-run1.json`・`out/results-run2.json`・`out/results-run3.json`・`out/run1.txt`〜`out/run4.txt`・
  `out/diff-run1-run2.txt`・`out/layoutcheck.txt`・`out/hashcheck.txt`
- `layoutcheck/base.rs`・`type.rs`・`uniform.rs`・`neg-base.rs`・`mixed.rs`・`mixed8.rs`
- `fixtures/`(手を加えた・生成した木 8 つ、268 KB)と `x1tools/`(`fixtures/Bpost` を作った、X1 の生成器のそのままの写し)
