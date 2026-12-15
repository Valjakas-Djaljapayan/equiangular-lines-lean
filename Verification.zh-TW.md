# 等角直線稿件的 Lean 4 核驗報告

*Completion of equiangular line systems near the Gerzon bound*

**主文有 29 項編號敘述，其中 27 項已有 Lean 證明，占 93.1%。** 這是按編號項目計數，無法用來表示已逐行檢查的文字比例。只計作者在本文提出並證明的結果，已完成 27/27 項。另兩項是引用定理和公開猜想。主定理 1.1 和第 4 節的加強範圍同時包含存在性與唯一性。沒有發現這 27 項結論與原稿相衝突。

- **主文的 27 項結果** 均有本機 Lean 證明。所需的角度定位以及第 9.2 節正密度推論均已在專案中直接證明。區間上界等條件命題仍保留原文的假設。
- **外部定理 9.1** 是原稿引述的 Xu 定理。已核對來源、形式化敘述並驗證應用。兩張數表的數值已全數驗算。把數值解讀成實際 N(d) 的上界時，合併定理 `Citations.bothTables` 明列兩個外部前提，即 47 維緊球面 5-design 的不存在性與 Xu 的兩項準則。q = 9、21 另有獨立的無條件證明。
- **猜想 11.1** 保持開放。已證明它的上極限表述及命題 11.2 的等價關係。第 11 節轉述的補充材料未隨稿附上，相關有限特徵結果未列入本次已證範圍。
- **核驗範圍** 是所附主文的數學結論。第 5、7、8、9、10 節部分步驟採用其他證法，因此這份核驗不保證原文每個中間等式或每句論證都正確。第 5.3 節透過複代數的仿射座標環、泛性質與 Veronese 方程表示概形，未另建 mathlib 的 Scheme 同構。
- **論文** 見 [PDF](manuscript.pdf) 與 [LaTeX 原稿](manuscript.tex)。這套 Lean 形式化與核驗報告由 OpenAI Codex 協助製作。
- **第 11 節的維數條件** 第 2001 行沿用上文維數趨於無窮的假設。若捨去該假設，二維固定序列可滿足比值極限而不滿足聯集外數目的漸近下界。[FixedDimension.lean](FixedDimension.lean) 核對此例的基底、模三座標和不等式，[檢查紀錄](fixed-dimension-checked.txt) 另列。

## 如何查看證據

1. [主要命題及假設](statements.txt) 由 Lean 直接列印。建議先讀 `Maximal.unitCompletion`、`Maximal.globalAlternative`、`Even.positiveDensity`、`Citations.bothTables` 和 `Gap.windowExplicit`。固定長度代表向量的外積表示無向直線，符號不影響唯一性。
2. [核心重驗](kernel-replay.txt) 對應 [ReplayCheck.lean](ReplayCheck.lean)。只先匯入外部函式庫，再逐一讀入專案編譯檔，將數學宣告交給 Lean 核心重新檢查。依 Lean 的重驗規則，編譯器產生的 unsafe 或 partial 非定理條目不進入重驗。本次 67 個模組共重驗 2,943 項宣告，其中 2,374 項為含輔助定理的 theorem 宣告。另有 1,347 個非定理條目依重驗規則略過。
3. [公理檢查](axioms-checked.txt) 對應 [Audit.lean](Audit.lean)。遍歷 Gerzon 命名空間內的定理與所有相依常數，只允許 `propext`、`Classical.choice`、`Quot.sound`。此命名空間內共 2,168 項定理宣告，含自動生成的輔助定理。核心重驗另涵蓋私有宣告及其他命名空間。明示前提由定理的型別呈現，不計作公理。
4. [第 1 至 8 節陳述核對](StatementReview.md)、[配對與張量](Threshold.md)、[譜估計](Bounds.md)、[格與同餘](Congruences.md)、[文獻及補充材料範圍](References.md) 說明證法和與原稿的差異。

## 逐項對照

| 原稿行 | 項目 | 本機 Lean 狀態與查閱位置 |
|---:|---|---|
|108|1.1 臨界維度補全|Full.lean 的 Geometry.completion 和 Maximal.lean 的 unitCompletion 證明存在與唯一性，包含兩段缺額界、取整及額外加一的情況。|
|122|1.2 全域間隙|Applications.lean 的 globalAlternative、criticalDimension、otherDimension 以實際最大值 N(d) 證出全部三項結論。|
|138|1.3 較大空間|HoleScalar.lean 的 ambient_one 和 Plateau.lean 的 ambient_large 證出兩種情形的張成維度及唯一補全。|
|148|1.4 區間上界|DenseInterval.lean 的 intervalOne、intervalStrong 只保留原文的端點排除條件，分別推出兩個區間界。|
|265|2.1 配對秩|Pairing.lean 的 Gerzon.Flat.pairingRank 已證。|
|342|2.2 秩下界|Pairing.lean 的 flatRank 已證。|
|350|2.3 逐次取出|Polar.lean 的 extraction 已證正交基與秩一係數個數下界。Projective.lean 的 Sharpness.sharp、multiples 和 Characters.lean 的 signedDiagram 證明等號例子和直和。|
|436|3.1 剩餘張量|Basis.lean 構造正交基，Residual.lean 已證 tensor、flat、squares、frame、traces 等式。|
|469|3.2 整數障礙|Critical.lean 的 terminalDeficiency 已證，含 3 不整除 q 的加一項。|
|502|3.3 小缺額唯一性|Lines.lean 的 smallUnique 已證。|
|530|4.1 加強補全界|Full.lean 的 refinedCompletion 已證 1000k ≤ 503q²，未引入額外幾何假設。|
|570|4.2 子空間鏈|Polar.lean 的 chain 已證。|
|748|5.1 唯一性支撐界|UniqueTheorem.lean 的 uniqueness 已證，含等號條件。|
|877|5.2 重疊|Overlap.lean 的 overlap、CompletionCorollaries.lean 的 largeUnique 和 FurtherBounds.lean 的 design 證出重疊、補全唯一性與等號下的平方數、雙向區組設計。|
|911|5.3 實點|Projective.lean 的 projectiveCompletion 已證有限約化座標環、實點、點數與基。證明使用仿射座標環及其泛性質。|
|944|6.1 絕對、相對界|Geometry.lean 的 System.absolute、System.relative 和 CompletionCorollaries.lean 的 maximumOverAngles、relativeMaximum 適用於系統及最大值。|
|957|6.2 角度定位|Neumann.lean 的 oddReciprocal 加上 DenseBound.lean 的 bound 得出 Applications.lean 的 angleRigid。原文所需的角度上界已在專案內證明。|
|999|6.3 兩距離集|TwoDistance.lean 的 twoDistance 已證存在和唯一性。|
|1105|8.1 張成維度|SpanRigid.lean 的 Frame.rigid、Plateau.lean 的 spanDimension 已由原始向量證出。可取 C = 10³⁰ + 2，q ≥ 101。此為充分條件。|
|1378|8.2 區間角度|DenseInterval.lean 的 angleLarge、angleSmall 從實際單位向量推出角度及條數上界，含三個小區間。|
|1433|9.1 Xu 定理|**外部引用**。Citations.lean 的 Xu 明列完整兩分支，以質數冪整除表達賦值條件。branch1、branch2 及 bothTables 驗證引用方式與推論。未在 Lean 內重證 Xu 的研究成果。|
|1482|9.2 正密度|Density.lean 的 Even.positiveDensity 以格的行列式直接排除端點，證得充分大 Y 時，0 ≤ q < Y 中合格的奇數至少有 Y/384 個。無外部排除前提。|
|1517|10.1 同餘間隙|CongruencesReal.lean 的 scalar_congruence_gap、zero_congruence_gap 已證。|
|1529|10.2 秩一誤差|CongruenceConsequences.lean 的 rank_one_matrix 直接使用整數矩陣在有理數上的秩及互質假設，含缺一條線的補線結論。|
|1716|10.3 整係數秩界|CongruenceSubset.lean 的 integral_rank_eventually、integral_rank_uniform 已證。|
|1743|10.4 子集分類|CongruenceSubset.lean 的 subset_eventually、subset_classification 已證，含兩個分支。|
|1815|10.5 模分解|CoveringTheorem.lean 的 covering_quotient 已證實向量格商模分解下的界，包括 outside_eventually 和 balanced_eventually。|
|1904|11.1 嚴格漸近間隙|**原文猜想**。GapEquivalence.lean 的 strictGap 證明兩種表述等價。嚴格缺口本身仍是開放問題。|
|1915|11.2 等價性|GapEquivalence.lean 的 windowExplicit 以實際最大值、實際張成維度和任意正實數缺口，雙向證明命題。spanConsequences 處理後續三項推論。|

## 原稿資料核算

[check_manuscript.py](check_manuscript.py) 讀取隨附的 LaTeX，對照 29 項編號和行號，檢查 134 處交叉參照及 38 次文獻鍵值，並用整數重算兩張表共 12 列。可用 `python3 check_manuscript.py` 重跑。[核算紀錄](manuscript-checked.txt) 列出各列結果。鍵值檢查僅確認在原稿中有對應條目。

## 可重現的例子

[check_examples.py](check_examples.py) 是依第 1799–1809 行另寫的 Python 標準函式庫整數檢查。程式直接構造兩個例子，逐對核對所有內積，並檢查對偶範數、二階和四階矩及兩個子集算子。[執行結果](examples-checked.txt) 為 7 維 28 條線分成 12 + 16，23 維 276 條線分成 100 + 176。這兩個具體構造由 Python 驗算。從指定對偶向量推出分割的通用定理則在 Lean 的 `tight_dual_partition`。

## 重跑

- [Gerzon.lean](Gerzon.lean) 按相依順序匯入證明模組。[Statements.lean](Statements.lean) 列印命題內容。[SHA256SUMS](SHA256SUMS) 供核對檔案。原稿 SHA-256 為 `3c6ffa0e8a17ec3b3f00599e01b62a1b437413a1cb54f565100d832ad5893e61`。
- 安裝 elan 後，在專案根目錄執行 `sh verify.sh`。Lean 和 mathlib 均指定 v4.19.0。首次執行須連線下載相依套件。
- [編譯紀錄](build-log.txt) 包含原始碼雜湊值及警告。從空白目錄重建 67 個證明模組及總匯入檔，68 份編譯產物均與通過核心重驗的版本逐位元組相同。編譯為零錯誤，30 個警告涉及未使用的變數、隱含參數及可簡化的寫法。
