# 第 5 至 9 節的形式化範圍

## 第 5 節

`UniqueTheorem.lean` 的 `Gerzon.Uniqueness.uniqueness` 從有限個單位向量、兩兩內積絕對值為 1/q、另一個單位向量 y 與各代表向量的內積絕對值小於 1、yyᵀ 屬於投影矩陣張成空間等原始假設，證出例外線數至少為 (q−1)(q²−1)，且等號時，恰有 q(q−1) 條例外線的內積絕對值為 √(q+1)/q。這些線朝向 y 後兩兩內積為 1/q，向量總和為 y 的正倍數，其餘例外線與 y 正交。實際證明適用於實數 q ≥ 11 及 d ≤ q²，故包含文中的奇數 q 和 d = q²−2。

形式證明採用以下替代推導，沒有逐行檢驗文中同一段的不等式鏈。

- 投影展開後用四次多項式恆等式及 q²g 下的 Cauchy–Schwarz 證明每個內積的絕對值小於 2/3，免用殘餘張量的表示式。
- 以正係數和內積的乘積構成測試向量，直接導出 Perron 不等式。
- 令 b=q²−1、tᵢ=bcᵢ、H=q(q+1)、F=q³(q+1)²。對 −1≤t≤4b/9，以 P(t)=(t+1)((2q+1)t+q(q²−q−1)) 主控 F max(t,0)/(H−t)。當 t≥0 時，差乘以 H−t 等於 (t−q)²((q+1)(q²−q−1)−(2q+1)t)。等號只發生在 t=−1 或 t=q。合併 ∑tᵢ=b、∑tᵢ²=b² 與 Perron 不等式，得到所需支撐數下界及等號結構。

`Overlap.lean` 的 `Gerzon.Uniqueness.overlap` 證明兩組滿額線系若共享超過門檻的線，其投影矩陣集合相等。`CompletionCorollaries.lean` 的 `Gerzon.Geometry.largeUnique` 將此結果套用在固定原系統的兩個補全。達到門檻時，`FurtherBounds.lean` 的 `Gerzon.Uniqueness.design` 對兩個系統各自的非共享線集證明 q+1 是完全平方數，並計出對稱區組設計的參數。兩側各有 (q−1)(q²−1) 個元素，每一線對應另一側 q(q−1) 個元素，任兩條不同的線恰有 q−1 個共同的關聯元素。關聯的幾何定義為兩個單位代表向量內積的絕對值為 √(q+1)/q。投影矩陣的等式避免了代表向量正負號的歧義。

## 第 7 節

`HoleScalar.lean` 的 `Gerzon.Hole.ambient_one` 已從原始向量形式證出定理 1.3(i) 的張成維度和唯一補線。這裡 q≥5 且 q=2m+1，其中 m 為整數。向量的長度平方為 q，兩兩內積平方為 1，數量為 q²(q²−3)/2。輸入的張成維度上界以向量列矩陣的秩表示。結論是在原張成空間內存在唯一的新增投影矩陣。投影不等式從 Frobenius 度量直接導出，另以多項式恆等式同時處理所有 q≥5 的譜估計。建構和唯一性使用原始向量的線性組合，無需引入 Schur 補或廣義逆。

## 第 6 至 9 節的整數推論

`Bounds.lean` 僅依賴 Lean 標準庫，定理位於 `Gerzon.Bounds`。

- `angle_localization` 以 Balla 上界及相對界為明示前提，推得 p²=d+2。`full_span`、`critical_gap`、`global_gap` 分別處理維度及缺額造成的整數差距。`two_distance_count` 驗算兩距離集加極點前後的點數。這些是整數部分的獨立引理。`FurtherBounds.lean` 的 `Gerzon.Interval.relative_numeric` 由向量的相對界推出對應的不等式，`large`、`small` 則明列所用的 Neumann 與 Balla 前提。
- `sign_outer_product` 從奇偶性與二、三階主子式不等式推得符號矩陣的外積表示。`hole_parameters`、`hole_multiplicity` 驗算缺一條線時的參數和整數重數。
- `interval_large` 在奇數倒數角度、Balla 界和相對界下證出 q≥19 全區間的角度定位及大小上界。`interval_data_small` 與 `interval_localization` 處理三個小參數區間。`span_threshold` 證明 q≥3C+101 時的缺額條件。`final_trace_bound` 為正整數清除分母後的末步推論。
- `critical_table`、`interval_table` 驗算兩表的維度、乘積、端點、缺額和數字。`xu_table_conditions` 逐一證明五列 X1/X2 的數論前提，對涵蓋所需質數的整數類別檢查平方因子，並以平方超過 M 排除更大整數。這些數值結果不直接證明 BMV、NV 或 Xu 的文獻排除定理。

`FurtherBounds.lean` 的 `Gerzon.Sieve.good_count` 和 `progression` 以有限集計數處理第 9 節的篩法。對任何 X≥1024，至少 X/4 個 0≤j<X 使 m=12j+10、q=24j+21，且 m 不被 8 整除、m≡1 (mod 3)、m(m+1) 無奇質數的平方因子。形式證明對所有整數 5≤p≤⌊X/8⌋+4 都扣除兩個壞集合，以相鄰倒數的差求和，較大 p 的平方則超過兩個一次式的取值。球面設計排除結論的驗證範圍另見第 9 節報告。

## 第 8 節的證明方式

`Gerzon.SpanBounds.Frame` 在 `FurtherBounds.lean` 定義。參數 M、β、N、α、T 分別對應文中 m、b、n、a、B。文中的向量 x 在此寫作 v，長度平方為 q。以下各段都使用有限的顯式不等式，故不依賴大 O 記號的語意。

- `Frame.first_estimates` 從 Gram 矩陣的譜分解及所給的秩上界推出最大特徵值界 ℓ。Gram 矩陣含額外的零特徵值，對應缺量 s=1，在混合和與尾和中貢獻均為零。
- `SpanEstimates.lean` 的 `Frame.locate_m` 與 `Frame.split_scale` 控制第 m 大特徵值及兩種分割方式的尾和。對第 m−1 個方向後的投影，以特徵值加權並扣去平均，再施以 Cauchy–Schwarz，得 ∑pᵢ²≤10000q²。接著將混合塊直接限制在壓縮投影矩陣的零空間，以跡不等式得到 (m−k)sₘ²≤50000²。這一步代替文中例外特徵值的計數。
- `Frame.positive_test` 在 g 度量中配方，對秩一輸入與單向量測試直接證明 Ψ 的非負性。`Frame.local_test` 和 `Frame.small_loss` 給出局部上界。在測試空間中使用變數對 (w,c)，要求逆度量作用於對稱化的混合矩陣後等於 ∑cᵢYᵢ，再加三個線性條件，藉此省去顯式的逆矩陣展開。這些步驟檢驗了後續推論所需的性質。
- `SpanTests.lean` 的 `Frame.test_space` 在上述線性條件的核中取投影並正交化，給出至少 m−k−3 個正交歸一測試向量。`Frame.fourth_bound` 和 `Packet.fourth_num` 同時估計第四矩的兩項。當 z>q 時，平均值不超過 400q²z²。`Packet.j_choice` 保證同一個 j 滿足 pⱼq⁴≤16z 和第四矩的選點條件。`Frame.packet_of_large` 從過大的秩推得正的 z 和所有必要的分塊恆等式。
- `PacketTrace.lean`、`PacketLocal.lean`、`PacketScores.lean`、`SpanCost.lean` 和 `SpanFinal.lean` 分別處理測試向量的跡下界、局部上界、相關交叉項、D 的係數界和最終數值比較。這些步驟採用顯式常數，分為 z≤q 和 z>q 兩種情形。
- `SpanRigid.lean` 的 `Frame.rigid` 不需要外加譜估計、正性或第四矩的假設。對 q≥100、0≤k≤q²、m−k≥10³⁰q、秩≤2q² 和文章規定的向量個數、長度與內積，結論為向量列矩陣的秩至多 m。`Plateau.lean` 的 `Gerzon.Maximal.spanDimension` 再加上張成空間中的絕對界得到秩等於 m，適用的明確常數為 C=10³⁰+2。常數極大，因此這部分不能用於小參數的數值表。


## 最終結論與中間假設

- `CompletionCorollaries.lean` 的 `Gerzon.Maximal.familyFinite` 和 `familyBound` 處理任意索引集合。`fixedRealizes`、`maximumOverAngles`、`relativeMaximum` 分別給出固定角度的最大值可達、所有角度的最大值及相對界。
- `DenseScalar.lean` 的 `Gerzon.Dense.scalar` 處理高密度譜估計的數值步驟。與 `DenseProjection.lean`、`DenseBound.lean` 及 `Neumann.lean` 合併，`Applications.lean` 與 `DenseInterval.lean` 的最終角度定位結論都已去除上述角度與譜界前提。區間上界仍依原文假設 N(dq) < Dq。
- `LatticeDet.lean` 的 `Gerzon.Even.impossible` 處理整數 Gram 矩陣判別式。由 MA=2I 及 A 第一欄的奇偶性證得 det M 為偶數，並證 A 除第一列以外的各橫列除二後行列式為一。以整數消元得到維度同餘於 2（模 4）且對角為偶數的對稱矩陣，其行列式同餘於 1（模 4）。這與 `EvenDet.lean` 的 `det_mod` 衝突。
