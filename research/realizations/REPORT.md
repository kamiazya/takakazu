# P1: 一つの数学モデルの複数の実現と、宣言され保護された差し替え

研究のみで、採用されたものはない。英語版は `REPORT-en.md`（内容は同じ）。

- 基準: `kamiazya/takakazu` main `6b164d73e5a49c77f670fe5cf2b77b9c71417a17`（下の結果は、この commit の evidentc を git URL で依存させて作った。このリポジトリでは、検査が自分自身の package を git で依存させることを断るため、`path = "../.."` に変えた。PR の基準は同じ commit なので、ソースは同じである。査読の後に、リポジトリの管理のためだけに変えた）。
- 環境: Lean `v4.36.0`、Lean core と evidentc と evident だけ（Mathlib なし）。
- 既存の概念の棚卸し: `INVENTORY.md`。
- 事前登録: `PREREG.md`（sha256 `78a811b6c8c20db9a3c0469644c1feb9a0704c34f9808b30e91cc132408cc59c`）。試作のコードを書く前に読み取り専用にした。
  - 時刻の根拠は、手元のファイル時刻（mtime 2026-12-18T01:47:52Z、`PREREG.sha256` の記録は 01:47:54Z）と sha256 だけである。
  - 公開の根拠: 試作と査読の後に、この sha256 を https://github.com/kamiazya/takakazu/issues/81#issuecomment-7827767752 に載せた。このため、根拠になるのはそれ以後の時点だけである。

この版は、独立した査読（「修正のうえ合格」）の指摘を反映した。変更は §8 に挙げる。

証拠の水準の印:

| 印 | 意味 |
|---|---|
| **[証明]** | Lean の定理。公理を併記する |
| **[カーネル判定]** | 示した有限の標本の上で `decide` が閉じた定理 |
| **[評価]** | `#eval` の出力、またはスクリプトの実行結果 |
| **[コード読解]** | ソースを読んだだけ |
| **[推論]** | 上のどれにも基づかない推測 |
| **[未確認]** | 確かめていない |

## 1. 結果

**3 つのケースの書き方。** どのケースも、別々の Lean 定義と、それぞれをモデルに結ぶ定理で書けた [証明]。モデルの関数は 1 回だけ定義した。`satAdd`、`modelStream`、`scale` がそれで、(b) のモデルは core の `List.sum` である [評価、`check.sh`]。

**モデルを名前で呼ぶのは (a) だけである。** 本体でモデルを名前で呼ぶ代替実装は、(a) の `perWord` だけである（`satAdd` を呼ぶ）。(b) と (c) の代替実装は計算手順の違うアルゴリズムで、計算を書き直している。モデルとは定理だけで結ばれている（§7 の H1）。

**既存の型をそのまま使えたもの。**

| 表すもの | 使った既存の型 |
|---|---|
| 入力範囲と失敗条件 | `Evidentc.Outcomes.Decl` |
| 保証の水準（status） | `Evident.Verification.Assurance.Status` |
| 拒否の種類 | `Evidentc.Transform.Refusal.Kind` |

**main のライブラリに無いもの。** 宣言の実現の候補を、利用者の要求（need）に照らして検査する構造が無い。検査したいのは、範囲、精度、失敗、status の 4 つをまとめてである。一方で、保持された実験 `exp-realization-choice` には、一つのモデルの表に限った選択器がある（§6）。

**この試作で示せた範囲。** 新しい IR や DSL は作らず、1 ファイルの小さな仮の層を足した。中身は `Realization`、`Need`、`Compatible`、`Subst`、`select`、`diagnose` である。この試作で示せた範囲では、これで上の検査を表せた。

- 陽性対照は受け入れられた。
- 陰性対照は、事前登録どおりの種類で拒否された。
- 検査器の変異 7 つは、どれも検出された。

**モデル化していないもの。** *二つの実現どうし*の関係（判断 4）はモデル化していない。二つの実現は、need を介して間接に関係するだけである（§5）。

## 2. 作ったもの

| ファイル | 内容 |
|---|---|
| `Realizations/Substitution.lean` | 仮の層と、その定理 |
| `Realizations/Bytes.lean` | ケース (a): バイトごとと語ごとの配置（fixture C にならった） |
| `Realizations/Sum.lean` | ケース (b): 左から順の和と、隣どうしの対の和 |
| `Realizations/Scale.lean` | ケース (c): `7x/10` の厳密な版、32 ビットの折り返し版、検査付き版、固定小数点版 |
| `Realizations/Controls.lean` | 陽性と陰性の対照を定理として書いたもの |
| `Axioms.lean` | 全 57 定理の公理を表示する |
| `check.sh` | ハッシュ、ビルド、公理、モデルの数を検査する |
| `mutate.sh` | 変異。ソースを書き換えて戻すので、`check.sh` とは別の手順にした |

### 仮の層

ソースでは、すべてに PROVISIONAL と印を付けた。

- **`Realization α β ε`**: 名前、std の `Claim`、`Outcomes.Decl`、実装を持つ。
- **`Need α β`**: 利用者の要求。名前、`Outcomes.Requirement`（入力範囲と、許す失敗）、`accept`（精度）、必要な `Status` を持つ。
- **`Compatible need b`**: 範囲、許される失敗、精度、status の 4 条件。結ぶのは need と実現であって、二つの実現ではない。
- **`Subst`**: 差し替えの宣言。`src`、`need`、`dst`、`relation`、`dst.Sound` の証明、`Compatible need dst` の証明を持つ。
  - `src` と `relation` は**検査されない文字列**である。
  - `dst` と、`src` という名前の実現を結ぶものは何もない。
  - `relation` が指す定理が存在するか、何を述べるかも検査しない。
- **`select`**: 3 つの文字列に `src`、`dst.name`、`need.name` が一致する最初の項目を返す。無ければ `undeclared` で拒否する。
- **`diagnose`**: 有限の標本の上で診断を出す。各診断は `Refusal.Kind` を持つ。
  - 検査するのは、宣言と need の比較だけである。
  - `Sound`（実装が宣言を満たすこと）は**検査しない**。
  - したがって「診断 0」は、標本の上で宣言どうしが互換だという意味にとどまる。実装については何も言わない。

**新しい `Diag` 型を作った理由（判断 11 との関係）。** `Backend.Diagnostic` の構成子は、IR の `Op` か `Issue` を取る [コード読解]。宣言単位の差し替えには、どちらも無い。そこで `Diag` を作り、`Diag.kind` で `Refusal.Kind` を再利用した。`Backend.Diagnostic.kind` と同じやり方である。

**保護は need の名前で照合する。** `select` は need を名前で照合する。

- 「より広い need には選ばれない」が成り立つのは、広い need の名前が違うときだけである。
- 名前が同じで中身の違う need は区別しない。
- need の中身（等しさや包含）での照合はしていない。
- 実行時の振り分けは扱わない。実行時の切り替えは下流の責務のままである（判断 3）。

## 3. 定理 [証明]

全 57 定理を `Axioms.lean` に並べた。`#print axioms` の結果は次のとおり [評価、`check.sh`]。

| 公理 | 定理の数 |
|---|---|
| `propext, Classical.choice, Quot.sound` | 34 |
| `propext, Quot.sound` | 7 |
| `propext` | 13 |
| なし | 3 |

`sorry`、`Lean.ofReduceBool`、`bv_decide` は使っていない。

### 仮の層の定理

| 定理 | 内容 |
|---|---|
| `meetsNeed_of_compatible` | 宣言に対して健全で、need と互換な実現は、need の範囲のすべての入力で need を満たす。失敗については、失敗の*名前*が**何らかの**種類で許されること（`∃ k`）しか言わない。種類は落ちる |
| `Realization.sound_of_satisfies` | 既存の `Outcomes.Satisfies` から `Sound` が出る |
| `select_ok_mem` | 暗黙の fallback がない: 返るのは、求めた名前を持つ表の項目だけ |
| `select_undeclared` | 表に無い名前の 3 つ組は `undeclared` で拒否される |
| `select_meets` | 選ばれた差し替えは、その need を満たす |
| `diagnose_sound` | どの標本で出た診断でも、`¬ Compatible` を含意する |

### ケースごとの定理

| ケース | 定理 | 内容 |
|---|---|---|
| (a) | `perWord_lane`、`perWordStream_eq` | 256 未満のバイトでは、どの `A` でも語ごとの形はモデルに等しい（`omega` だけ） |
| (b) | `sumLeft_eq`、`sumPairwise_eq`、`sumRight_eq` | `Laws`（`+` が結合的で、`0` が単位元）を満たす**どの型でも**、3 つの和は `List.sum` に等しい。`Int` と `UInt32` に当てはめた |
| (c) | `u32Impl_eq` | `7x < 2^32` では、折り返し版はモデルに等しい |
| (c) | `fixedImpl_within` | `x < 65536` では、`|10 v − 7x| ≤ 12`（0.1 単位） |
| (c) | `fixedImpl_not_within9` | 固定小数点版は、`x = 10` で 0.9 以内に入らない |

陰性対照には、標本によらない非互換の定理も置いた。

- `perWordR_not_compatible_any`: どの上限でも成り立つ。`…_fixtureC` は、fixture C の上限 4194240 語の場合である。
- `perWordUnchecked_not_compatible_any`
- `u32_not_compatible_all9`
- `fixed_not_compatible_small9`
- `u32Checked_not_compatible_all9`
- `u32Tested_not_compatible_noOverflow9`

## 4. 対照

### 標本

各行は `Realizations/Controls.lean` の定理で、`decide` で閉じた [示した標本の上でカーネル判定]。

| ケース | 標本 |
|---|---|
| (a) | 列 5 個、`A = 10`。dispatch の上限は **2 語** に縮めた。fixture C の上限は、標本によらない定理で扱う |
| (b) | `Int` のリスト 5 個と、`UInt32` のリスト 4 個（折り返しを含む） |
| (c) | `x ∈ {0, 1, 9, 10, 32773, 65535, 65536, 613566756, 613566757, 4294967295}` |

### 結果

| 対照 | ケース | 期待 | 結果 |
|---|---|---|---|
| P1: バイトごとを語ごとに差し替える（上限内の need） | a | 受理 | 選ばれ、診断 0 |
| P2: 左から順を対の和に差し替える（`Int`、`UInt32`） | b | 受理 | 選ばれ、診断 0 |
| P3: `u32`、`fixed`、`u32Checked` | c | 受理 | 選ばれ、診断 0 |
| P3: `exact`（すべての 32 ビット入力の need） | c | 受理 | **診断だけ**（診断 0）。表に無いので、選ばれてはいない |
| N1: 同じ claim ID で、入力範囲が狭い | c, a | `precondition` | `precondition` |
| N2: 精度が弱い（0.9 の need に 1.2） | c | `capability` | `capability`（x = 10、32773） |
| N3: 失敗条件が増えている（`overflow`、`dispatch_limit`） | c, a | `capability` | `capability` |
| N4: 宣言されていない（`sumRight` は正しく、標本では互換） | b | `capability` | `capability`（`undeclared`） |
| N5: `proven` の need に対して `tested` | b, c | `evidence` | `evidence` |
| 保護（`guardA`、`guardC`）: 宣言済みの差し替えを、別の need 名で求める | a, c | 拒否 | `capability`（`undeclared`） |
| 表の不整合（同じ項目が 2 回） | c | `internal` | `internal` |

P3 の `u32`、`fixed`、`u32Checked` が受理された need は次のとおり。

| 実現 | need |
|---|---|
| `u32` | overflow しない範囲 |
| `fixed` | 精度 1.2 |
| `u32Checked` | overflow を許す |

### N6: 検査器の変異

`./mutate.sh` は `check.sh` とは別に実行した [評価]。各変異で再ビルドし、元に戻した。戻した後の sha256 は `aace0aab88e67710f30fc91464f4b4bac1012592bafbc848dcd67bde820f2be8` で、前と一致した（二度目の査読でコメントを直した `Substitution.lean` での実行）。

| 変異 | 検出した定理 |
|---|---|
| M1: 入力範囲の診断をなくす | `N1a`、`N1c` |
| M2: すべての失敗を許す | `N3a`、`N3c`（2 回目の実行。下を参照） |
| M3: 精度の診断をなくす | `N2` |
| M4: status の診断をなくす | `N5b`、`N5c` |
| M5: 未宣言のとき、表の先頭へ fallback する | `Substitution.lean` の `select_ok_mem` と `select_undeclared` の証明 |
| M6: 種類の入れ替え（`outsideSpace` → `capability`） | `N1a`、`N1c` |
| M7: `tableDiagnostics` の重複の検査をなくす | `internalC` |

- **M2。** 1 回目の実行では、証明の 1 手がもろくて `diagnose_sound` の証明が壊れ、対照に届く前にビルドが止まった。これは検出ではなく、証明のもろさである。その手を頑健にした後の 2 回目の実行で、`N3a` と `N3c` が M2 を検出した。
- **M5。** M5 では `Substitution.lean` でビルドが止まるので、N4 と保護の対照には**届いていない**。これらの対照が fallback を捕まえることは示していない。
- **他の種類の入れ替え。** M6 以外の種類の入れ替え（`undeclared`、`weakerAccuracy`、`failureNotAllowed`、`statusTooLow`、`duplicateEntry`）は、個別には変異させていない [未確認]。

## 5. 既存の概念で足りるもの・足りないもの

| 要るもの | 既存の概念 | 判定 |
|---|---|---|
| 複数の実現を Lean 定義と、結ぶ定理で書く | ふつうの定義と定理（ARCHITECTURE §2.1） | **足りる** [証明、3 ケース] |
| 入力範囲 | `Outcomes.Decl.space`、`Decl.Covers` | **足りる**。変えずに使った |
| 失敗条件 | `Outcomes.FailureCase`、`FailureKind`、`firstCase` | データとしては**足りる**。静的な検査 `Decl.Allowed` は、設計どおりシグネチャの一致（`↔`）で、`req.space` を見ない（下を参照） |
| 実装が宣言を満たす | `Outcomes.Satisfies` | **足りる**（`sound_of_satisfies`） |
| 精度 | `Outcomes.Decl.success`（関係） | **書ける**が、二つの精度の間の順序がない（下の注） |
| 保証の水準 | std の `Status` | **足りる**。変えずに使った |
| claim への要求 | std の `Requirement`、`check` | 設計どおり、id と status だけを比べる（下を参照） |
| 拒否の種類 | `Refusal.Kind` | この試作では**足りる**。どの拒否にも当てはまる種類があり、新しい種類は要らなかった |
| 拒否の診断 | `Backend.Diagnostic` | **再利用しなかった**。コード読解では `Op` と `Issue` で索引付けされている。型検査はしていない（`Ir` の lowering のビルドが要るため）。H5 の反証条件は試していない |
| 能力の水準 | `Backend.Level`、`Capability` | 今回のケースでは要らなかった。IR の演算ごと・ターゲットごとである [コード読解] |
| 同じ宣言の二つの実現の関係 | main のライブラリには無い | **ここでもモデル化していない**（G2）。下の注 |
| 宣言ごとに複数の実現を持ち、選ぶ | main のライブラリには無い。保持された `exp-realization-choice` に、一つのモデルの表に限った選択器がある（§6） | ここでは仮の表と `select`（G1） |

注:

- **精度の順序。** `Backend.Relation.satisfies` は精度の順序だが、binary32 だけが対象である（ULP、NaN）。ケース (c) の 0.1 単位の誤差を表す構成子は無い [コード読解]。
- **既存の関係との違い。** `Realization.Converts` は、一つの領域の二つの表現を結ぶ。`Transform.Pass` は、プログラムどうしを結ぶ。どちらも、同じ宣言の二つの実現を結ぶものではない。
- **G2: 二つの実現の関係。** この試作は、実現をそれぞれ need に結ぶ。二つの実現は、共通の need を介して間接に関係するだけである。次の 3 つは未解決のまま残る。
  - `src` と `dst` を直接結ぶ関係
  - 差し替えの連鎖（A → B → C）
  - `relation` の定理の検査

  判断 4 の問い（代替実装どうしがどう関係するか）には、**まだ答えていない**。

### 二つの定理の読み方

次の二つの定理は、どちらもモデル化の選び方に依存する。新しく見つけた欠陥ではない。このモデル化のもとで、文書化された設計と試作の意味論がどう違うかを示す例である。

**`claimId_not_equivalence` [証明]。**

- 要求「`scale_7_10` = proven」に対して、evident の `check` は `u32`、`u32Checked`、`fixed` のどれでも `.met` を返す。各 claim は、要素が 1 つのリストに入れてある。
- しかし、3 つとも、対応する need とは互換でない。
- std は、claim の scope をモデルの外に置き、id は一つの claim の集合の中で一意だと文書に書いている。3 つの実現が別々のリストで同じ id を持つのは、その設計に合っている。
- したがって、この定理は判断 5 の前提（同じ claim ID だけでは同等でない）を例示するものである。

**`outcomesAllowed_ignores_req_space` [カーネル判定]。**

- `Outcomes` の静的な義務は、上限内の need に対して `dispatch_limit` を「許されない」と報告する。
- その need の範囲では、この失敗は決して起きない。試作は P1 を受け入れる。
- `Decl.Allowed` は意図してシグネチャの一致になっている。`Requirement.space` は、それ自体がすでに範囲を絞った要求である。正確には、「`Allowed` は `req.space` を見ない」と言うべきである。

データだけで回避する方法が二つあり、どちらにも代償がある [定義からの推論]。

- **語ごとの宣言の範囲を `length ≤ limit` に絞り、失敗を外す。** すると、同じ実現が、失敗を報告しながら任意の長さの need に応えることはできなくなる。need ごとに宣言を一つずつ書くことになる（モデルではなく、宣言の複製である）。
- **need の許す失敗に `dispatch_limit` を足す。** すると、利用者の望まない失敗を need が認めることになる。さらに `Allowed` は `↔` なので、その失敗を持たない実現（バイトごとの形）が、同じ need を満たさなくなる（「許す失敗はすべて宣言されている」の義務）。

## 6. 保持された選択器 `exp-realization-choice` との比較

main のパッケージの記録（`governance/units/exp-realization-choice/package.json`）と、`kamiazya/takakazu-retained` @ `56df7de` の README を読んだだけである [コード読解、ビルドはしていない]。

| | `exp-realization-choice` | この試作 |
|---|---|---|
| 範囲 | 一つのモデル（Beer–Lambert の exp）。ターゲットごとの表 | 任意の `α β ε`。3 つの小さなケース |
| 要求 | 相対誤差の上限 `n·u` と信頼の水準（認める仮定）、または名前 | 名前付きの `Need`: 範囲、許す失敗、精度の関係、status |
| 受け入れの条件 | 上限 `m ≤ n`、導かれた claim が refuted でも unknown でもない、仮定が認められている | `Compatible`: 範囲、失敗、精度、status |
| status | `deriveFrom` で前提から計算する | claim に記録された status。受け入れは、持たせた証明に頼る |
| 入力範囲と失敗 | モデルの領域は固定。失敗の一覧は無い | `Outcomes.Decl` の範囲と失敗 |
| 選び方 | 自動: 費用が最小、次に上限が最小。または名前（検査しない） | 明示だけ: 呼び出し側が名前で示した表の項目（案 1） |
| 拒否 | すべての行を、診断とともに返す | `Refusal.Kind` を持つ `Diag` |
| 定理 | 健全性、拒否の同値、proven-only、単調性、manifest | 健全性、fallback が無いこと、拒否の健全性 |
| 費用、manifest | あり | なし |
| `proven` の status | `status_requirement_refuses_both`: 生成されるすべての `f32` 関数が持つ基礎の仮定（`rust_f32_is_ieee_binary32`、`target_semantics_faithful`）のために、両方の行の上限の claim が `assumed` になる。そのため既存の検査は両方の `…=proven` を拒否する。信頼の水準は、認める仮定の id の集合になった | N5 と H4 は `Status` だけを使い、仮定の集合を持たない。これは試作の限界である。ここでの `proven` の need は、「名前の付いた基礎の仮定を除いて proven」を表せない（std の `SupportRequirement.allowed` なら表せるが、使っていない） |
| ターゲットの能力の語彙 | 各行が `Level`（library-backed、emulated、native）を持つ。`experiments/target-capabilities` の語彙である | 使っていない |
| 生成コード | テスト済み: rustc（`-Dwarnings`）と naga-cli 30.0.2 が、出力したすべての選択を受け入れる。CPU の oracle は 1,048,714 入力で上限外を 0 件とした | 出力していない |

共通するのは、「受け入れるか拒否するかで、fallback が無い」ことである。

- 保持された選択器は、費用、自動選択、manifest を持つ。この試作には無い。
- この試作は、`Outcomes` を通して入力範囲と失敗条件を足した。選択器には無い。

二つを統合することは試していない。

## 7. 仮説ごとの判定

| 仮説 | 判定 | 根拠 |
|---|---|---|
| H1: 別々の定義と定理で書け、モデルを複製しない | (a) **支持**。(b) と (c) は**限定つき** | 事前登録の測り方は「実現がモデルの関数を名前で呼ぶ」だった。呼ぶのは (a) だけである。(b) の `sumLeft`/`sumPairwise` と (c) の `u32Impl`/`fixedImpl` は別の計算手順で、`List.sum` / `scale` を名前で呼ばず、定理だけで結ばれる（`check.sh` が一覧を出す） |
| H2: 互換性が書け、健全性の定理が成り立つ | **支持**（限界あり） | `meetsNeed_of_compatible`。ただし失敗の種類は落ちる（`∃ k`） |
| H3: 対照が事前登録どおりの種類で拒否され、拒否が健全である | 標本の上で**支持** | §4、`diagnose_sound`、変異 M1–M4、M6、M7 |
| H4: claim ID だけでは、互換でない実現も受け入れてしまう | 文書化された設計の**例示として支持** | `claimId_not_equivalence`（§5） |
| H5: `Refusal.Kind` で足り、`Backend.Diagnostic`/`Relation` では表せない | `Refusal.Kind` の部分は**支持**。Backend の部分は**未決** | コード読解だけ。反証条件（型を変えずに表せるか）は試していない |
| H6: 暗黙の fallback が無い | **支持**（限定つき） | `select_ok_mem`、`select_undeclared`。保護は need の名前だけで照合する |

## 8. 事前登録からの逸脱と、査読後の変更

### 作業中の逸脱

- **H1 の測り方を、開示せずに差し替えていた。** この報告の最初の版では、事前登録の「実現がモデルを名前で呼ぶ」ではなく、「モデルを 1 回だけ定義した」を報告していた。また `check.sh` は、実現をモデルとして数えていた。どちらも直した（§7、`check.sh`）。
- **`sumPairwise` を燃料つきで書き直した。** `decide` で評価できるように、整礎再帰をやめて燃料の引数（`go`）を使った。最初の版は `decide` で簡約されなかった。燃料が尽きた分岐には、`sumPairwise` からは届かない（`go_eq`）。
- **M2 の 2 回目の実行。** 最初の変異の実行で、M2 が対照に届く前に証明を壊した。証明の 1 手を頑健にして（`simp at hx <;> exact …`）、変異をやり直した（§4）。
- **事前登録の外で足したもの。**
  - 変異: M5（fallback）、M6（種類の入れ替え）、M7（表の検査）
  - 対照: `internal` の表の対照、保護の対照 `guardA` と `guardC`、P3 の `u32Checked` と `exact`
  - 定理: `outcomesAllowed_ignores_req_space`
  - 構造: `Subst` の `dst.Sound` の欄、表のキーを 2 つ組ではなく 3 つ組（src、dst、need）にしたこと
- **実装しなかったもの。** 事前登録した `internal` の場合のうち「知らない実現の名前」。診断するのは重複した項目だけである。

### 査読後の変更（この版）

- §1 と §5 の言い方を改めた（「穴を埋めた」「仮定でなく示した」を除いた）。
- G1 と G2、§6 の先行研究を直した。
- P3 の `exact` の行を直した。
- §7 を足した。
- `check.sh` を `mutate.sh` から分け、`pipefail` を付けた。ビルドか公理の誤りで失敗して終わるようにした。
- M6 と M7 を足して実行した。
- INVENTORY に、先行研究の行と `Diagnostic` の構成子を足した。

## 9. 観察

- **`Refusal.Kind` は意図して粗い。** `undeclared`、精度の不足、失敗の追加は、どれも `capability` になる。違いは診断の構成子が持つ。
  - `undeclared` を `precondition` ではなく `capability` にしたのは、事前登録した判断である。
  - 類推がこれを支える。Backend では、`unsupported`（演算の実現が無い）は `capability`、`extraDeclaration`（宣言の不整合）は `internal` である。ここでの重複した表の項目と同じ扱いになる。
  - どちらの読みも docstring に合う。採用するなら、**メンテナが判断する**。
- **claim の `Status` は記録である。** main と同じく、証拠と照合されない。`Subst` は代わりに証明そのものを持つ。証明なしに `proven` と書いた実現は、診断はできるが、表には載せられない。
- **保護は静的である。** 保護は need で決まる。実行時の保護（#552: probe、古くなった証拠）は扱っていない。
- **(b) の定理が成り立つ範囲。** (b) の定理は、`Laws`（`+` が結合的で、`0` が単位元）を満たすどの型でも成り立つ。binary32 の加算は結合的でないので、それについては何も言わない（判断 14）。
- **固定小数点版の誤差。** `x < 65536` で、`|10v − 7x|` の最大は 11（0.1 単位）である。最大になる入力は 3277 個あり、最初は `x = 32773` [評価、Python、0..65535 を網羅]。宣言した上限は、事前登録どおり 12 である。

## 10. 確かめていないこと

- **ターゲットのコード。** Rust も WGSL も出力していない。lowering、printer、rustc、GPU、ホストの packing のコードには触れていない。ケース (a) は配置のモデルだけである。
- **`Backend.Diagnostic` / `Relation` が使えないこと。** コード読解だけである。
- **費用と、要求プロファイルによる自動選択。** モデル化していない（#81、案 3）。
- **実行時の保護、probe の失敗、古くなった証拠。** モデル化していない（#552）。
- **二つの実現の直接の関係と、差し替えの連鎖での合成。**
- **need の中身による保護の照合。**
- **`exp-realization-choice` のビルドと実行。**
- **#756 / #762（claim の subject）との関係。** 読んだが、使っていない。
- **`diagnose` の限界。** 完全なのは標本の上だけで、`Sound` は検査しない。受け入れは、持たせた証明に頼っている。

## 11. 再現

```
lake update   # 固定したコミットの evidentc を clone する
./check.sh    # 事前登録のハッシュ、ビルド、公理、モデルの数
./mutate.sh   # 任意: 変異。ソースを元に戻し、sha256 を確かめる
```

ビルドされるのは import したモジュールとその依存だけで、`Ir` の lowering はビルドしない。import したのは `Evidentc.Transform.Refusal`、`Evidentc.Outcomes`、`Evident.Verification.Assurance` の 3 つである。この機械では、ビルドは数秒で終わり、`.lake` は 24 MB だった [評価、1 回]。
