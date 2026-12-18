# E1: ケースE — 1つの Lean モデルから、共有 crate、CPU crate、GPU crate を作る(研究記録。採用ではない)

環境は次のとおり。
- Lean v4.36.0(core のみ)
- rustc/cargo 1.97.1
- naga 30.0.2
- wgpu =30.0.2、pollster =1.0.3(型検査のみ)

Rust と WGSL は研究用のプリンタと生成器の出力である。Evidentc の保証はどれにも及ばない。

証拠の区分: **証明**(この記録には無い)、**測定**、**標本**(有限個の入力)、**コード読解**、**推論**。
英語版は REPORT-en.md で、節の構成と表は同じである。

## 0. 要約

- **GPU では何も実行していない。** GPU crate は `cargo check`(feature の有無の両方)で型検査しただけである。
  WGSL は `naga` で検証しただけである。async の runtime と blocking wrapper は一度も動かしていない。
- 入力の設計は2つ比べた。
  - (L): M3 の layout に計算場所の修飾を足したもの
  - (M): layout は変えず、X1 の「宣言 → 計算場所」ファイルと「計算場所 → crate」規則を別に置くもの

  この fixture ではどちらもケースEを表せた。
- (L) と (M) は、2つの plan で同じ crate、同じ割り当て、同じ API を出した [測定]。
  これは作り方から決まる。L の layout は、M の割り当てになるように書いたからである(PREREG の設計 L)。
- 論理 Export の記録は、すべての run で同じだった。これも作り方から決まる [コード読解]。run は設計どおりに動いた [測定]。
- Lean のソースは再利用した [測定]。モデルのファイルは1つ、dump も1つ、計算場所ごとの Lean 宣言は 0。
  一方、出力のテキストは対象ごとに作られる。同じ宣言が Rust と WGSL の両方に出たり、root が2つの crate に出たりする(§3.2)。
- 型の同一性:
  - モデルの型 `Rejected` は共有 crate に1つだけある。
  - CPU の結果と GPU の結果を1つの `Vec` に入れ、`==` で比べられる [測定: 型検査]。
  - 型をコピーする陰性対照(T-neg)は E0308 で止まる [測定]。
- CPU だけの利用者の `cargo tree -e normal` には、wgpu、naga、pollster が無い。依存を漏らす陰性対照は検出された [測定]。
- 計算場所を変えたとき:
  - (M) では、Lean ファイル、Export、dump、layout のどれも変わらなかった [測定]。
  - (L) では、plan を layout だけから作るので、layout が必ず変わる [コード読解]。
- 概念の数(§4)は、規則をどれだけ細かく数えるかで変わる。(M) のほうが概念が少ないとは主張しない。
  - (M) は、計算場所の変更を layout の外に置ける。
  - (L) は、内部の項目を crate に固定できる。
  - どちらにも測定した反例がある。
- 事前登録の予測が1つ外れた(H2)。L-dup は、黙って重複するのではなく、曖昧として**拒否**された。
  拒否した検査は、事前登録の後に足したものである(§7)。
- 査読の後、`"none"` 以外の fallback を生成器が拒否するようにした。以前は黙って無視していた(§5、§7)。
- 陰性対照で生成器の欠陥を1つ見つけ、直した(§7)。

## 1. 事前登録

- `PREREG.md` の sha256 は `faa130d04724219f28e237a90d6d859e10ec8a6075c51390180f5b3497656e8d`、
  時刻は 2026-12-18T01:46:45Z(`PREREG-SHA256.txt`)。どちらも読み取り専用にした。
- 事前登録の前に行ったこと: X1 の記録と設計ノートを読んだだけ。E1 のコードはまだ無かった。
- 逸脱: 指定のディレクトリ名 `e1` は無関係のファイルが使っていた。そのため `e1-case-e` で行った(事前登録に記載)。

## 2. 方法

モデル。
- `lean/Fixtures/PipeE.lean` は、X1 の `Pipe.lean` に `structure Rejected where value : BitVec 32` を足したもの。
- `validate` は `Except Rejected (BitVec 32)` を返す。
- 宣言は10個。計算場所、crate、デバイスの名前は出てこない。
- dump は1つ(`out/pipeE.jsonl`、sha256 `83966ee9…`)で、すべての run がこれを読む。

製品。利用者は計算場所ごとに製品を1つ求める。
- `cpu`: すべての宣言を CPU で実行する。
- `gpu`: 名前を挙げた stage を GPU で、残りを CPU のホストで実行する。

既定の戦略と fallback は無い。GPU の stage は X1 の規則 r1〜r4 をそのまま通す(`x1gen.check_plan` を変えずに使用)。

2つの設計の違い:

| | (L) 計算場所で修飾した layout | (M) 別の対応表 |
|---|---|---|
| layout | `layouts/L/*.json`。M3 形式で、`place` の4番目の要素に `"cpu"`/`"gpu"` を書ける | `layouts/single.json`。X1 のものとバイト同一 |
| 計算場所 | 修飾から決まる。stage を指す `gpu` 修飾がその stage を GPU に置く | `sites/gpu-kernel.json` と `sites/gpu-pre-kernel.json`。X1 の plan とバイト同一 |
| 計算場所ごとの crate | 修飾した項目に書く | `rules/site-crates.json` `{"cpu": "pipe_cpu", "gpu": "pipe_gpu"}` |
| 共有 crate | 修飾の無い項目が当たる crate | 導出する。2つ以上の製品が使う Rust の実現は layout の crate へ、1つの製品だけが使うものはその製品の crate へ |

生成器。
- `tools/e1gen.py` は、X1 からコピーした `m3gen.py` と `x1gen.py` を変えずに import して使う。
- 新しく足した部分は次のとおり。
  - 製品ごとの root のテンプレート(GPU では async)
  - 製品ごとの crate への割り当て
  - 参照の解決の検査。ある crate からの参照は、その crate が属するどの製品でも1か所に解決しなければならない。
  - GPU crate の feature
  - `e1-report.json`。論理 Export と物理 API を分けて記録する。
- `pipe_gpu` の構成:
  - feature なし: `KERNEL_WGSL` と `STAGES` だけを公開する。runtime は利用者が持ち込める。
  - `wgpu` feature: optional 依存の wgpu と、async の `normalize(&Gpu, ..)` と `Gpu::new()` を有効にする。
  - `blocking` feature: pollster の wrapper を足す。
  - 必須の runtime crate は無い。
- デバイスとのつなぎ(`tools/gpu_runtime_async.rs`)は、X1 の固定の runtime を async にしたもの。
  待つときは `poll_fn` と、ブロックしないデバイスの poll を使う。

手書きの下流:
- `hand/app` は `normalize_cpu` と `normalize_gpu` を持つ。計算場所は利用者が名前で選ぶ。選択の方針は持たない。
  GPU の経路は `app` 自身の `gpu` feature の後ろにある。
- `hand/cpu_only` は `pipe_cpu` だけに依存する。

run:
- 本 run: M-kernel、M-prekernel、L-kernel、L-prekernel
- L の反例: L-min(helper の `rot13` の行が無い)、L-dup(`fold16` の修飾した行を1つ足す)
- 対照:
  - M-bad-validate、L-bad-validate
  - M-bad-fallback(査読の後に追加)
  - T-neg(`Rejected` と `validate` への M3 の `copy` 規則)
  - D-neg

検査:
- `tools/check-run.sh` は次を行う。
  - `cargo check --workspace` を3通り(feature なし、`gpu`、`blocking`)
  - `cargo test -p cpu_only -p app`
  - `cargo tree -e normal` を4通り。査読の後、`cargo tree` が失敗したら「none」ではなく失敗と出すように直した。
    直した後に6 run すべてをやり直し、結果は一致した。
  - naga
- `tools/determinism.sh` は全体を生成し直して `gen/` と比べる。
- `tools/measure.py` は `out/measure.json` に書き出す。

行番号は、最終版の `tools/e1gen.py` のものである。査読が挙げたのは以前の版の行番号で、141 行目以降は 3 小さい。

lock:
- `lock/Cargo.lock` は X1 の lock で、**出発点**として使った。
- 実際に使った解決後の lock は `out/Cargo.lock.M-kernel`(sha256 `8d0b18cc…`)である。
  出発点との違いは workspace のメンバーだけ(`app`、`cpu_only`、`pipe_cpu`、`pipe_gpu` が増え、`harness_b` が消えた)[測定]。
- ほかの run も同じ workspace のパスと出発点の lock を使った。解決後の lock は保存していない [推論: 同じ]。

## 3. 問いごとの結果

### 3.1 論理 Export の同一性(H1: 作り方から成立)

- [コード読解] 記録を作る材料は次の4つだけである(`e1gen.py:164,184-188`)。製品、layout、sites は入らない。
  - `export.json`
  - root
  - root の Lean の閉包
  - root のシグネチャに出る名前付きの型

  したがって、設計と plan をまたいで等しいことはコードから決まり、実験の結果ではない。
- [測定] run は設計どおりに動いた。ハッシュは 6 run すべてで `44cd0a7b…`。
- 物理 API は crate ごとに別に記録した。plan が同じなら (L) と (M) で一致した [測定]。
  これも作り方から決まる。L の layout は M の割り当てになるように書いたからである。

| plan | 物理 API(全 crate) | `pipe` | `pipe_cpu` | `pipe_gpu` |
|---|---|---|---|---|
| kernel(M と L) | 7366abf7… | cf976eb6… | 38940157… | d0528be0… |
| prekernel(M と L) | 68ba2bc8… | aa40b428… | 38940157… | a5422c42… |
| L-min | e08ac3d7… | 67549341… | 38940157… | d0528be0… |

### 3.2 モデルの再利用(H2: Lean のソースについて成立。予測が1つ外れた)

Lean のソース [測定]:
- モデルのファイルは1つで、宣言は10個。
- 計算場所ごとの宣言は 0。ただし、名前に gpu、cpu、wgsl、device を含むかどうかだけで調べた。
- dump の sha256 は、すべての run で1つ。

出力のテキスト。M-kernel の場合で、L-kernel も同じ [測定、`// lean:` マーカー]。
prekernel の plan では、`pre` の Rust が `pipe_cpu` に移り、WGSL にも入る。

| Lean の宣言 | Rust での数(crate) | WGSL での数 |
|---|---|---|
| `Rejected`、`validate`、`post`、`pre` | 1(`pipe`) | 0 |
| `fold16` | 1(`pipe`) | 1(`pipe_gpu`) |
| `kernel`、`rot13` | 1(`pipe_cpu`) | 1(`pipe_gpu`) |
| `normalize`(root) | 2(`pipe_cpu` は CPU の合成、`pipe_gpu` はデバイスに投げるホストのつなぎ) | 0 |

- つまり、Lean のソースは再利用され、出力のテキストは対象ごとに作られる。
- 生成器の「重複した Rust の実現」の数は、4つの本 run と L-min で 0 だった。**ただしこの数は root を除いている**
  (`e1gen.py:304`)。表のとおり、`normalize` は Rust に2回出る。
- **外れた予測**: L-dup は「受理され、重複が1つ出る」と予測した。実際には次の理由で拒否された。
  `Pipe.fold16 referenced from crate pipe resolves to [('pipe', ()), ('pipe_cpu', ())]`
  共有の `post` が、製品ごとに違う `fold16` を呼ぶことになるからである。
  拒否した解決の検査は、事前登録には無かった(§7 の逸脱 3)。
- (M) で `copy` を使わなければ、この検査は発火しない。共有の項目が参照するものは、すべての製品から使われるので、
  それも共有になるからである。これは論証で、機械では検査していない。

### 3.3 型の同一性(H3: 成立)[測定: 型検査]

- 4つの本 run すべてと L-min で:
  - `pub struct Rejected` は `pipe` にだけある。
  - `::pipe::Rejected` を名指しする箇所は、`pipe_cpu` に2つ、`pipe_gpu` に3つある。
- `app::same_on_both` は `--features gpu` と `--features blocking` でコンパイルできた。
  本体は `let both = vec![on_cpu, on_gpu]; both[0] == both[1]` で、事前登録の方法とは違う(§7)。
- T-neg(`Rejected` と `validate` を各 crate にコピー)は、同じ行で次のエラーになって止まった。
  `error[E0308]: mismatched types … expected pipe_cpu::Rejected, found pipe_gpu::Rejected`
- 注: T-neg は feature なしで警告が1つ出る(`pipe_gpu::validate` が使われない)。使うのが feature の後ろにある root だけだからである。

### 3.4 CPU だけの利用者に GPU 依存が入らない(H4: 成立)[測定]

| 利用者 | `cargo tree -e normal` に出る GPU 系のパッケージ |
|---|---|
| `cpu_only` | 無し |
| `app`(feature なし。`pipe_gpu` には feature なしで依存) | 無し |
| `app --features gpu` | naga、naga-types、wgpu、wgpu-core、wgpu-hal、wgpu-types |
| `app --features blocking` | 上に加えて pollster |

- T-neg を含む 6 run すべてで同じだった。
- D-neg(共有 crate の `Cargo.toml` に optional でない wgpu を足したもの)は、`cpu_only` について報告された
  (`tools/gpu-deps.sh` が exit 1。`out/control-dneg.log`)。

### 3.5 計算場所の変更がモデルに届かない(H5: 成立)[注記の無いものは測定]

| 入力 | M-kernel | M-prekernel | L-kernel | L-prekernel |
|---|---|---|---|---|
| `PipeE.lean` | 6f428e36… | 同じ | 同じ | 同じ |
| `export.json` | 34f75cb6… | 同じ | 同じ | 同じ |
| dump | 83966ee9… | 同じ | 同じ | 同じ |
| layout | 04b3afc6…(X1 のもの) | 同じ | bdcaa743… | c92340e0…(+2行) |
| sites | cabd174a…(X1 のもの) | 6e8820fd…(X1 のもの) | – | – |

- (L) では、計算場所を変えるたびに layout が必ず変わる [コード読解]。L は plan を layout だけから作るからである
  (`e1gen.py:128`)。ここで測ったハッシュでも、実際に変わった。
- root のシグネチャは、plan の間で変わらなかった。`pipe_cpu` の API のハッシュは同じ。
- `pipe_gpu` で変わったのは `STAGES` だけ(`["stage_kernel"]` → `["stage_kernel", "stage_pre"]`)。
- 内部の変化: `pre` が `pipe` から `pipe_cpu` に移るので、共有 crate から `pub fn pre` が消える。
  これは API ではないが、crate をまたいで使うために `pub` になっていた項目である。使っていた利用者は壊れる。

### 3.6 必要な定義だけの抽出(H6: 成立)[測定、`// lean:` マーカー]

| run | `pipe` | `pipe_cpu` | `pipe_gpu` の Rust | `pipe_gpu` の WGSL |
|---|---|---|---|---|
| M/L-kernel | Rejected, fold16, post, pre, validate | kernel, normalize, rot13 | normalize | fold16, kernel, rot13 |
| M/L-prekernel | Rejected, fold16, post, validate | kernel, normalize, pre, rot13 | normalize | fold16, kernel, pre, rot13 |
| L-min | Rejected, fold16, post, pre, **rot13**, validate | kernel, normalize | normalize | fold16, kernel, rot13 |

- `legacy` と `pre_zero` はどこにも出ない。
- 両方の計算場所が使うもの:
  - `Rejected`、`validate`、`post`、`fold16`(kernel の plan では `pre` も)は `pipe` にある。
  - `fold16` は、そのうえ `pipe_gpu` の中に WGSL としてもある。
- L-min では、CPU 製品だけが使う `rot13` が共有 crate に入った(取り出しすぎ。予測どおり)。

### 3.7 その他

- CPU の意味 [標本]: 6 run すべてで、`pipe_cpu::normalize` が Lean のインタプリタと一致した。入力は次のとおり。
  - 307 件(うち 62 件はエラーを期待するもの)
  - 70000 要素の入力1つ(FNV-1a で比較)

  参照値を1つ変える陰性対照では、不一致がちょうど1件になった。
- naga はすべての `kernel.wgsl` を受理した(exit 0)[測定]。WGSL の意味については何も言えない。
- r2: `validate` を GPU に置く plan は、両方の設計で r2 と r1 により拒否された [測定]。
- fallback: `M-bad-fallback`(`"fallback": "cpu"`)は次のように拒否された [測定。拒否は査読の後に追加]。
  `fallback 'cpu': only "none" is supported (no implicit rerouting)`
- 決定性: どの run も、2回の生成がバイト単位で同一だった(`tools/determinism.sh`)[測定]。
- 本 run の検査では、警告はすべて 0。

## 4. (L) と (M) の概念(H7)[e1gen.py のコード読解]

概念の一覧。

- 両方に共通: **製品**。1つの Export を計算場所ごとに実現するもので、X1 に対して新しい。X1 では1回の生成に plan が1つだった。
- (L)
  1. `place` の項目への計算場所の修飾(layout の新しい値)
  2. 製品の集合 = 使われた修飾の集合
  3. 同じ接頭辞なら、修飾した項目が修飾の無い項目より優先する
  4. 修飾は、stage につくと計算場所、ほかでは crate だけを意味する
  5. 製品ごとの解決の検査(L-dup で発火する)
- (M)
  1. 計算場所 → crate の規則ファイル(`rules/site-crates.json`)。計算場所の対応表とは別の、2つ目の入力になる。
     対応表のほうは X1 の plan の形式を再利用している。
  2. 製品の集合 = 規則のキー
  3. 2つ以上の製品が使うものは layout の crate へ、それ以外は製品の crate へ
  4. 同じ解決の検査。`copy` を使わなければ到達しない(論証。§3.2)

差は数え方で変わる。
- 一覧のとおりに数えると、L が 5、M が 4。
- L の 2〜4 を「修飾の意味」1つにまとめると、L が 3、M が 4。
- 共通の解決の検査を数えないと、L が 4、M が 3。

したがって、(M) のほうが概念が少ないとは主張しない。数え方によらない差は次の1つである。
計算場所の変更が、(L) では layout の編集になり、(M) では対応表だけで済む。

反例:
- (L)
  - helper の行を省くと取り出しすぎる(L-min)[測定]。
  - 製品の間で配置が矛盾しうるので、新しい検査が要る(L-dup)[測定]。
  - 計算場所の変更が layout の編集になる [コード読解。ここでも観察した]。
  - 修飾が2つの意味を負う。「GPU 製品だが、この stage は CPU のまま `pipe_gpu` に置く」は書けない [コード読解]。
- (M)
  - 計算場所の変更で内部の項目が crate を移る(`pre`)。これを固定する入力が無い [移動は測定、入力が無いことはコード読解]。
  - 計算場所1つに crate が1つなので、plan の違う2つの GPU 製品は表せない [コード読解]。(L) も同じ。
  - M3 の `copy` が製品ごとの意味を持ってしまう [コード読解]。
  - GPU 製品だけが使う CPU stage は `pipe_gpu` に入り、`wgpu` feature が無いと死にコードになる。
    T-neg ではその警告が出た [T-neg で測定。一般の場合は推論]。

## 5. 記録された判断との関係

- 入力の形(宣言 → 計算場所の対応だけで、新しい IR や DSL は作らない):
  - (M) は、対応表に加えて **2つ目の入力** `rules/site-crates.json` を使う。
  - 試していない案: 計算場所 → crate の規則を layout に入れる(例: 計算場所ごとに crate を書くキー)。
    こうすると、layout が変わるのは crate を変えたときだけで、計算場所を変えたときには変わらない。
- 計算場所は明示し、暗黙の振る舞いは持たない:
  - X1 の plan の形式には `fallback` の欄がある。
  - 最初の実行では、生成器はこの欄を**無視**し、常に `"none"` として扱っていた(`e1gen.py:144` は plan を作るときに欄を捨てる。
    `e1gen.py:168` は X1 の検査に `"none"` を渡す)。そのため、`"fallback": "cpu"` を書いた対応表も黙って受理されていた。
    これは暗黙の振る舞いで、暗黙の経路変更をしないという判断に反する。
  - 査読の後、`"none"` 以外の fallback を拒否するようにした(対照 `M-bad-fallback`)。
    生成し直しても、以前の出力はすべてバイト同一だった(§7)。(L) には fallback の欄が無い。
- 解釈(推論。決定ではない): (M) は layout を変えず、計算場所の変更を1つのファイルに収める。
  (L) が勝るのは、内部の項目を固定したいときだけである。

## 6. 確かめていないこと

- GPU での実行。次のどれも動かしていない。
  - async の runtime
  - 自分を起こす `poll_fn` のループ(デバイスが動く間 executor を回し続ける。コード読解)
  - `.await` をまたぐ error scope
  - pollster の wrapper
- future が `Send` かどうか。物理 GPU と lavapipe でも動かしていない。
- WGSL の意味(naga が確かめるのは構文と型だけ)。
- release ビルド、Linux x86-64 以外の環境。
- 規模(宣言10個、root 1つ、plan 2つ)。
- 共有 crate の「`pub` だが API ではない」項目に印を付けるか、隠すか。
- 実行経路の証拠(範囲外)。

## 7. 逸脱

1. ディレクトリは `e1` ではなく `e1-case-e`(事前登録に記載)。
2. T-neg では `Rejected` に加えて `validate` もコピーした(M3 の `copy` 規則)。共有の `validate` が `Rejected` を返すからである。
3. 解決の検査(`e1gen.py:206-210`)は、事前登録に無い。事前登録の後、生成器の最初の版で書いた。
   L-dup を最初に実行した**前**である [書き手の申告。時刻の証拠は無い]。L-dup を拒否したのはこの検査である。
4. 生成器の重複の数は root を除いている(`e1gen.py:304`)。§3.2 の出力のテキストの表は root も数えている。
5. H3 の方法: 事前登録では「`pipe_cpu` のエラーを、`pipe_gpu` の結果の型を取る関数に渡す」としていた。
   実際には、2つの結果を1つの `Vec` に入れ(`vec![on_cpu, on_gpu]`)、`==` で比べた。
6. T-neg を `--features blocking` で検査したときに、生成器の欠陥が見つかった。
   - blocking wrapper が root のシグネチャを `mod blocking` にコピーしていたため、crate の中の型が解決できなかった(E0425)。
   - そのモジュールに `use super::*;` を足して直した。
   - 直した後、すべての run を生成し直して検査し直した。
   - 本 run は `::pipe::Rejected` と書いているので、おそらく影響は無い [推論]。
7. 査読の後に行ったこと:
   - `"none"` 以外の fallback の拒否と、その対照 `M-bad-fallback` を足した。生成し直しても、以前の出力はすべてバイト同一だった [測定]。
   - `check-run.sh` が `cargo tree` の終了コードを確かめるようにした。6 run すべてをやり直し、check、tree、naga の行は変わらなかった [測定]。
   - 解決後の lock を保存した(`out/Cargo.lock.M-kernel`)。
   - `out/determinism.log` を作ったコマンドを `tools/determinism.sh` として足した。
8. ログの warnings は `warning` で始まる行の数である。T-neg の「2」は、警告1つと cargo の集計行1つ。
9. run の後で、`tools/env.sh` が `CARGO_TARGET_DIR` を呼び出し側から受け取るように変えた。結果は変わらないはずである [推論]。

## 8. 環境とディスク

- wgpu の `cargo check` は、lock のレジストリの版が X1 と同じなのに、既存のキャッシュを再利用しなかった。原因は分からない。
- 共有の target ディレクトリに 241 ファイル(56 MB。wgpu 系の rmeta と E1 の crate)が増えた。消していない。
  消す対象は、そのディレクトリの中で `PREREG.md` より新しいファイルである。
- 空きは 378 MB 以上を保った(下限は 150 MB)。
- wgpu の rlib は作っていない。`lake exe cache get` と Mathlib のビルドもしていない。
- E1 のディレクトリは約 1 MB。Lean のビルド成果物と組み立てた workspace は消した。

## 9. ファイル

- `PREREG.md`、`PREREG-SHA256.txt`
- 入力:
  - `export.json`、`layouts/single.json`
  - `layouts/L/*.json`、`layouts/T-neg-copy.json`
  - `sites/*.json`、`rules/site-crates.json`
- Lean: `lean/`(モデル、X1 のプリンタのコピー、dump と参照値のスクリプト)
- 道具:
  - `tools/e1gen.py`、`tools/gpu_runtime_async.rs`(新規)
  - `tools/m3gen.py`、`tools/x1gen.py`(コピー)
  - シェルスクリプト(`tools/determinism.sh` を含む)、`tools/measure.py`
- 手書きの crate: `hand/app`、`hand/cpu_only`
- lock:
  - `lock/Cargo.lock`(X1 のもの。出発点)
  - `out/Cargo.lock.M-kernel`(解決後)
- 生成した run: `gen/<run>/`(拒否された run は `reject.json`)
- 出力: `out/`(dump、参照値、検査のログ、`measure.json`、決定性のログ)
- レビューの後に、リポジトリの管理のためだけに追加した: 各 crate の隣の `Cargo.lock`(`gen/<run>/pipe*`、`hand/*`。`lock/Cargo.lock` から解決)と、Lake のライブラリの根 `lean/{Fixtures,M1,X1}.lean`(X1 の glob は `X1.+`)。生成したソースは変わらない。
