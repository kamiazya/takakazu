# M9: kernel から作った依存グラフとコンパイラの最終 IR の比較（研究記録）

状態: 研究記録（採用ではない）。共有の 4 コア機で 1 回だけ測定。Lean v4.36.0。
事前登録: `PREREG.md`（sha256 は `PREREG-SHA256.txt`、時刻 2026-12-18T00:18:07Z）。IR の閉包と比較を 1 回も計算する前に固定。
それより前に走らせたのは、IR の数の確認と 4 つの IR の本体の表示だけ。英語版は `REPORT-en.md`（数値は同じ。再現手順は英語版 §1）。

根拠の区別: **[測定]** 1 回の実行、**[網羅]** この環境の全定数（他の環境の保証ではない）、**[標本]** 6 + 18 の根集合だけ、
**[コード読解]**、**[推論]** 確かめていない。

## 1. 方法
- 環境: `importModules #[Lean, Std]`（M8 と同じ、2,419 モジュール）。fixture は M1 のコンパイル済み 10 モジュール。
- G_k・G_ur: M8 の kernel グラフ（読むだけ）の `rt`・`rtty`。G_cs = G_ur に `@[csimp]` の n → g を足したもの（置き換えではなく追加）。
- G_ir: すべての IR 宣言（`declMapExt` の `.ir` の項目、次に `.olean` の項目。`IR.findEnvDecl` と同じ順。392,837 件すべてで
  `findEnvDecl` と種類が一致）。辺は Lean の C 出力が追うもの（`IR.collectUsedDecls`、**[コード読解]**）: `fap`、`pap`、`pap` の相手の
  `_boxed`、初期化関数。コンストラクタ名は葉。
- IR 名は「kernel 定数である最長の接頭辞」で元の名前へ写す（特殊化は `_at_` の前）。I_ir = 写した IR 閉包 ∪ コンストラクタ。
  MISSING = I_ir \ C、EXCESS = C \ I_ir。分類は事前登録のとおり。
- X1・X2 の IR 本体（`tools/Show.lean` の出力）は `out/show-x1x2.txt`。
- 道具: `tools/IRDump.lean`（`lean --run` で動かす。ビルドなし。Lean 側の IR 閉包も出す）、`tools/compare.py`（独立な BFS・比較・分類）、
  事後: `tools/extra.py`（2 つ目の陰性対照・例）、`tools/why.py`・`tools/Show.lean`（欠落の理由と IR 本体）。
- 時間: import 2.7 秒、出力 12.6 秒、全体 16.6 秒。Python の比較 11 秒。

## 2. 結果
IR 宣言 392,837（`fdecl` 391,809、`extern` 1,028）**[測定・網羅]**。すべての根に IR 宣言がある。

### 閉包（`rt`）[測定・標本]
| 集合 | IR 宣言 | I_ir | C_k | C_ur | C_cs | MISSING k / ur / cs | EXCESS_cs（比） | IR 閉包の extern |
|---|---|---|---|---|---|---|---|---|
| S1 List.map | 2 | 3 | 13 | 8 | 14 | 0 / 0 / 0 | 11 (0.79) | 0 |
| S2 String.splitOn | 12 | 13 | 89 | 62 | 66 | 0 / 0 / 0 | 53 (0.80) | 7 |
| S3 Nat.toDigits | 8 | 10 | 83 | 82 | 88 | 1 / 1 / 1 | 79 (0.90) | 5 |
| S4 Lean.Json.compress | 110 | 87 | 11 | 540 | 556 | 81 / 11 / 7 | 476 (0.86) | 50 |
| S5 Std.HashMap.insert | 48 | 34 | 188 | 173 | 177 | 2 / 2 / 2 | 145 (0.82) | 18 |
| S6 和集合 | 156 | 116 | 297 | 619 | 631 | 59 / 10 / 8 | 523 (0.83) | 61 |

S6 の IR 閉包の内訳: kernel 定数と同名 84、`_closed_N` 44、`_lam_N` 9、`_redArg` 9、`_boxed` 4、特殊化（`f._at_.g.spec_N`）6。
写せない名前 0、初期化の辺 0、`@[export]` 0、extern はすべて `standard`（C の関数）。
fixture 18 集合（モジュール内で比較）: MISSING_cs は 18/18 で空、EXCESS_cs は 0〜4。

### MISSING の分類
- G_k: S4 の 70、S6 の 49 は M-UR（`_unsafe_rec` 経由でしか届かない。`Lean.Json.compress.go` は `partial` で kernel の値は `default`）。
  fixture Recursion E・U の `Recursion.oddS` も M-UR。
- G_ur → G_cs: csimp で `List.mapTR.loop`・`List.reverse`・`List.reverseAux`・`String.Pos.next`（S4）、S6 で 2 つが戻る。S1〜S3・S5 は変化なし。
- G_cs に残ったものはすべて M-OTHER（S3〜S6 で異なり 9）。IR 本体から手で分けた事後の下位分類（`out/full.why.txt`、IR 本体は `out/show-x1x2.txt`）:
  | 下位分類 | 項目 | 何が起きたか |
  |---|---|---|
  | X1 kernel の項に名前が無いプリミティブへの変換 | `Nat.sub`（`Nat.toDigitsCore` の `n+1` パターン）、`Nat.shiftRight`（`Json.escapeAux` の `n / 4096` が `Nat.shiftRight n 12` に）、`Array.mkEmpty`（配列リテラル）、`Array.ugetBorrowed`・`Array.getInternalBorrowed`（借用版の添字アクセス） | 5 つとも `extern` |
  | X2 宣言をまたいだ閉じた項の共有 | `Lean.Json.render`（`_closed_0` = `"null"` を `compress.go` が使う）、`Lean.instHashableJsonNumber.hash`（`Int.ofNat 0`）、`Std.DHashMap.Internal.computeSize`（`pap Id.instMonad._lam_0`）、`Std.DTreeMap.Internal.Impl.foldlM`（特殊化の `":"`） | 共有された定数。名前の持ち主へ写すのが誤り |
  M-UNMAPPED・instance・コンストラクタ・初期化関数は 0。

### EXCESS の分類（G_cs、`rt`）[測定・標本]
| 集合 | AUX | PROJ | INST | ERASED | INLINED | NOIR | CSIMPSRC | IMPLSRC | OTHER |
|---|---|---|---|---|---|---|---|---|---|
| S1 | 6 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 |
| S2 | 19 | 7 | 9 | 7 | 7 | 2 | 2 | 0 | 0 |
| S3 | 30 | 11 | 14 | 11 | 6 | 4 | 3 | 0 | 0 |
| S4 | 162 | 68 | 65 | 64 | 99 | 9 | 6 | 3 | 0 |
| S5 | 48 | 27 | 20 | 26 | 16 | 5 | 3 | 0 | 0 |
| S6 | 177 | 77 | 74 | 73 | 105 | 9 | 5 | 3 | 0 |
例: AUX は instance が使う構造体のコンストラクタ（`Add.mk`）・matcher・`Bool.casesOn`・`List.rec`。PROJ は型クラスのメソッド。
INST は `instDecidableEqNat` など。INLINED は `List.mapTR`（S1。根に足した csimp 辺から来るが、根自身の本体は呼ばない）・`Nat.mul`・
`Function.comp`。NOIR は `ite`・`dite`・`cond`・`Id`・`cast`・`_sparseCasesOn_N`。IMPLSRC は `Array.foldrM`・`Nat.repr`・
`WellFounded.extrinsicFix₃`。fixture: `Shared.K`・`Geo.Vec.scale`・`Unused.safeDiv` が INLINED、`External.mixSpec` が IMPLSRC。

### 独立な確認 [測定]
- Python の IR 閉包 = Lean の IR 閉包: 24/24。ただし Python は Lean が書き出した辺をたどり直しているだけで、辺の取り出しは独立でない（独立なのは閉包の計算だけ）。Python の G_ur = M8 の Lean のファイル: 12/12（6 集合 × rt・rtty）。
- 事前登録の陰性対照（最初の根の、整列して最初の辺を落とす）: 21/24 で検出。S4・Recursion E・U では落とした辺が冗長で、
  相手は別の道で届いた（未検出）。事後の 2 つ目の対照（閉包内で入る辺が 1 本だけの節点への辺を落とす）: 23/23 で検出（S1 は該当なし）。

## 3. 事前登録との対照
| 仮説 | 結果 | 判定 |
|---|---|---|
| H1 MISSING_cs ≤ I_ir の 20%、M-OTHER ≤ 5% | 最大 10%（S3）。M-OTHER は S3〜S6 で 10%、8.0%、5.9%、6.9% | **反証**（2 つ目の基準） |
| H2 csimp の対照: ⊇、全集合で差が空でない、S1 で `List.mapTR` が MISSING_ur | ⊇ は 24/24。差は S4・S6 だけ。`List.mapTR` は S1 の IR 閉包に無い | **反証**。根自身の本体は csimp で変わらない（S1 で測定）。csimp が呼び出し側を書き換えるのは **[推論]**（S4 の `Nat.reprArray._closed_1 → List.mapTR.loop._at_…` と整合するが、元のコードが `List.map` を呼ぶかは確かめていない） |
| H3 `_unsafe_rec` の対照 | `oddS` は MISSING_k にあり MISSING_ur に無い | 成立 |
| H4 EXCESS 比 ≥ 30%（S4〜S6）、E-OTHER ≤ 20% | 0.86、0.82、0.83。E-OTHER 0 | 成立 |
| H5 独立な再計算と陰性対照 | 閉包 24/24・12/12、対照 21/24 | 閉包は成立。事前登録の形の対照は 3 集合で**失敗**（冗長な辺） |
| H6 fixture の 17 中 15 以上で MISSING_cs = ∅ | 18/18 | 成立（集合数を 17 と書き誤った。`closure` 行は 18） |
| H7 S1〜S6 の各 IR 閉包に extern が 1 つ以上 | S1 は 0 | S1 で**反証** |
| 「G_cs は Lean の実行時について安全な Tree Shaking のグラフ」への反証条件 | X1（例 `Nat.sub`）が C_cs に無い | **主張は反証された** |

逸脱: fixture の集合数（17 ではなく 18）。2 つ目の陰性対照、X1・X2 の下位分類、`tools/why.py`・`tools/Show.lean` は結果の後に作った。
M1 の fixture の kernel データには csimp の印が無いので、fixture では G_cs = G_ur。しきい値は変えていない。

## 4. Lean 自身の実行に要るものと、別言語の生成に要るもの
| 項目 | Lean の実行 | 別ターゲットの生成 |
|---|---|---|
| IR 閉包の `extern`（集合あたり 0〜61） | C の runtime か利用者の C が与える | 実現表の項目に写すか、拒否 |
| X1 の変換プリミティブ | 要る | そのままは要らない。生成器自身の `n+1`・`/`・リテラル・添字の変換が、どの Lean グラフにも出ないプリミティブを足す |
| X2 共有された閉じた項 | 要る（持ち主ではなく IR 名で） | 依存ではない |
| INLINED | 要らない | 生成器が inline しない限り要る |
| PROJ・コンストラクタ・INST・AUX・NOIR（`ite` など） | 別のコードは無い | 構造的な変換（フィールド参照・match・解決済み instance）か拒否 |
| IMPLSRC | 要らない（IR は実装を呼ぶ） | 仕様から作るか、実装の実現を要求するかの方針が要る |
| 呼び出し側から届く csimp の置き換え先 | 要る | 元の定義を実現するなら要らない |

## 5. Tree Shaking を安全にする条件の候補
1. **Lean がコンパイルするコードは IR グラフ（G_ir）で刈る。kernel グラフは使わない。** G_ir は C 出力が追う辺そのもの
   **[コード読解]**。G_cs は集合あたり 0〜8 個（S3〜S6 で 1〜8 個）を落とした **[測定・標本]**。名前で扱うなら写した持ち主ではなく IR 名で（X2）**[測定、4 件]**。
2. **`_unsafe_rec` の読み替えの無い kernel グラフは健全でない**（S4 で 87 中 81 を落とす）**[測定]**。kernel から閉包を作るなら必須。
3. **`@[csimp]` は呼び出し側で相手を置き換える形で適用し、Export の根は自分の本体を保つ。** 根に辺を足すと過剰が増えるだけ（S1）**[測定・標本 1 集合（S1）]**。
   置き換え版は測っていない **[推論]**。
4. **別ターゲットでは、依存の集合を「kernel+ur の閉包 ∪ 生成器が自分の変換で持ち込むプリミティブ（条件 5）」とし、分類が閉じていることを条件にする** **[推論]**。
   別ターゲットのコードは生成していない。事前登録の分類では MISSING_cs の 9 件はすべて M-OTHER で、分類が閉じたのは事後の X1・X2 を
   足してからである。「未分類の節点があれば拒否」を事前登録の分類のまま当てると、S3〜S6 はすべて拒否になる **[測定・標本]**。
   過剰の側は事前登録の分類で閉じていた（E-OTHER 0。写せない IR 名 M-UNMAPPED も 0） **[測定・標本]**。
5. **閉包の `extern` と `implemented_by` はすべて、ターゲットの実現か拒否が要る。** 生成器は自分の変換が足すプリミティブも列挙する
   （X1 は Lean の変換が kernel の項に無いプリミティブを足すことを示す）**[Lean については測定、生成器については推論]**。
6. **最後の確認はターゲットのコンパイラ・リンカ**: 生成物が参照する名前が「刈った集合 ∪ 実現表」に含まれることを機械的に確かめ
   （本報告が G_ir で確かめたのと同じ形）、ターゲットのコンパイル時の未解決シンボルは警告ではなく閉包の失敗として扱う **[推論]**。
7. 共有された閉じた項と特殊化は宣言の境界をまたぐ（`compress.go` が `Lean.Json.render._closed_0` を使う）。Layout はバックエンドが
   作り直さない限り、そうした IR 宣言を利用側から分けてはいけない **[存在は測定、帰結は推論]**。

## 6. 確かめていないこと
- 初期化関数と `@[export]`（今回の閉包には 0）、`standard` 以外の extern。
- csimp の置き換え版、Mathlib など他の環境、時間の繰り返し。
- X1 型の変換が一般に `extern` に行き着くこと（今回 5/5）。
- この読み方の `declMapExt` が、リンカが使う IR をすべて見つけること（全宣言で `findEnvDecl` と一致したことだけ）。
