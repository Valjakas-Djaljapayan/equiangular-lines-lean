# 文獻前提、算術與補充材料

## 正文引用的定理

原稿第 1433 行的定理 9.1 完整引自 [Xu，第 2 頁定理 1.1 與 1.2](https://arxiv.org/pdf/2609.36725v2#page=2)。[Citations.lean](Citations.lean) 的 `Gerzon.Citations.Xu` 將這兩個分支寫成一個命題。它不是全域公理。使用者可在 [statements.txt](statements.txt) 搜尋 `bothTables` 查看兩項外部前提。推論 9.2 不使用這兩項前提。

令 m 為正偶數，M = m(m+1)。兩個分支都要求 64 不整除 M，等價於 2 進賦值不超過 5。第一支要求 m 除以 3 餘 1，並排除指定的 3 模 4 質數平方。第二支要求 3 整除 m、3 整除 M 而 9 不整除 M，並排除指定的非 1 模 12 質數平方。原文對質數的下限分別為 7、5。Lean 以整除和餘數逐項表示。有限算術檢查使用涵蓋這些質數的整數集合，再以 `test_suffices` 排除更大的因子。

[Glazyrin 與 Yu，第 17 頁定理 4 後的比較](https://arxiv.org/pdf/1611.09479#page=17) 依次給出 47–75、79–116、167–221 維的舊上界 1,127、3,159、14,027。與原稿表 1 一致。兩張表中的維數、M 的乘積、L、舊上界和新上界由 [Bounds.lean](Bounds.lean) 的 `critical_table`、`interval_table` 核對。以這些數字約束實際最大值還需要排除緊端點。各列的邏輯來源如下。

| q | 原稿出處 | 專案中實際使用的來源 |
|---:|---|---|
| 7 | BMV | 47 維緊球面 5-design 不存在，明列為外部前提 |
| 9 | BMV | `Even.endpoint9` 由二、四次矩及整格行列式直接證明 |
| 13 | NV | `Citations.another13` 用同樣適用的 Xu 第二分支。另有 `Even.tables` 直接接受此維數的排除定理 |
| 21 | NV | `Even.endpoint21` 取篩法中的 j=0，直接證明 |
| 33、177、201 | X1 | Xu 第一分支，適用條件已證，包括 201 的重複因子 5 |
| 193、337 | X2 | Xu 第二分支，適用條件已證，包括 337 的重複因子 13 |

[Nebe 與 Venkov，第 8 頁定理 4.6、推論 4.7](https://arxiv.org/pdf/1201.1830#page=8) 列出 m = 3、4、6、10。對應 q = 7、9、13、21。前兩個較早結果的歸屬也見 [Xu，第 2 頁](https://arxiv.org/pdf/2609.36725v2#page=2)。

## 可由專案內證明取代的引用

- 原稿第 6、8、11 節使用 [Balla 定理 1.2](https://arxiv.org/pdf/2110.15842v5#page=4) 的固定角度上界。Lean 在本文需要的高密度範圍內直接證明 `Dense.bound`。低密度情形直接給出間隙。第 7 節用的[投影不等式](https://arxiv.org/pdf/2110.15842v5#page=13) 也有專案內的證明。沒有主張另行證出 Balla 的所有一般情形。
- [Density.lean](Density.lean) 取 q = 24j+21。對篩法選出的 j，用 [EvenMoment.lean](EvenMoment.lean) 的二、四次矩證明對偶格元素的平方長度是整數。選擇第一個基向量長度平方為奇數、其餘為偶數的整格基底。對偶格給出整數矩陣 M 使 MA = 2I。對 A 進行整數消元後，所得偶對稱矩陣的行列式模 4 應同時是 1 與 3，矛盾。這使 `Even.positiveDensity` 可獨立於外部排除定理。常數 1/384 是對所有非負整數計數的保守下界，已足以推出在奇數中的正下密度。

## 第 11 節

[de Caen 的構造](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r55) 提供歷史下界。Lean 的 `Gap.limsupDeCaen` 以該構造為明示假設，推出上極限至少為 2/9。上極限至多為 1/2、無窮多緊端點的推論及命題 11.2 均另有獨立證明。猜想 11.1 和文末兩個研究問題仍是開放問題。

第 2011 行起引用補充材料中的最小重量、模質數秩、逐項乘積空間和三元 Hilbert 函數。本庫未收錄該補充材料、verify_ternary.py 或 verify_bounds.py。本專案沒有聲稱重跑這兩支原始程式或驗證未附的補充證明。[check_examples.py](check_examples.py) 為獨立重建的例子。
