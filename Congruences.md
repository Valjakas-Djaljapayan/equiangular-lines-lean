# 第 9 節的兩個步驟及第 10、11 節的 Lean 驗證

## 第 9 節的球面設計與整格基底

`TightDesign.lean` 的 `Gerzon.Maximal.designOfSystem` 取臨界維數中 \(D_q\) 條等角線的正負單位代表。\(2D_q=d_q(d_q+1)\) 個點互異，所有奇次單項式的平均為零。透過剩餘族為空的張量公式與收縮公式，二、四次混合座標矩符合標準球面矩。`SphereFive` 以五次以下單項式的一致性定義球面設計，二、四次矩採用清除分母的 Kronecker 公式。此處沒有另行建構球面積分測度。

`ParityBasis.lean` 的 `Gerzon.Even.parityBasis` 在 \(q\equiv1\pmod4\) 且代表向量張成全空間時，構造一組實基底。每一基向量是原向量的整線性組合，每一原向量也有整數基底座標。方法是先取 Gram 行列式最小的整格基底候選。某一座標有非零小數部分時，以去掉整數部分後的向量取代對應基向量，會得到更小的正整 Gram 行列式。再選一個平方長度為奇數的基向量移到首位，從其他奇向量減掉它。於是除左上角模四為一外，其餘所有項為偶數，且其餘對角項都被四整除。

## 定理 10.1 的兩個結論

`CongruencesReal.lean` 使用 Mathlib 和 `Fin d → ℝ` 的標準點積。`Frame v q` 的四項條件為 \(q\ge3\)、\(d=q^2-2\)、\(v_i^T v_i=q\)、\((v_i^T v_j)^2=1\)（\(i\ne j\)）。`scalarCongruence v m z` 把 \(G^2-zG\) 的每一項寫成 \(m\) 乘以一個整數。矩陣乘法以有限和展開。

* `scalar_congruence_gap` 從上述向量條件、\(q\) 為整數、\(m\ge(q^2-1)/2\) 及純量同餘推出 \(n=D\) 或 \(n\le23D/24\)。此部分的形式化也容許實數 \(m,z\)。
* `zero_congruence_gap` 在奇整數 \(q\)、\(m=q^2-1\)、\(z=0\) 時推出 \(n\le23D/24\)。若 \(n=D\)，檢查 \(G^2\) 任意對角元素即會迫使 \(q^2\) 為偶數。

證明用 `fourth_moment`、`frame_estimate`、`frobenius`、`shifted_variance`、`projected_support` 推出跡及支撐估計，再由 `nearest_progression`、`nearest_offdiag`、`entry_count` 與 `scalar_contradiction` 排除兩個對角分支。證明中四次矩估計以實對稱矩陣平方的跡非負及純量配方推得，沒有額外假設 Bessel 不等式。

## 定理 10.2 的三種情形與缺線補全

`RankOneError.lean` 的 `rank_one_error` 從原稿的縮放向量條件、奇整數 \(q\ge11\)、奇質數 \(p\)、\(p\nmid q^2-1\)、\(m=p^e\ge(q^2-1)/2\)、整數矩陣 \(E\) 的全部二階子式為零，以及逐項同餘推出 \(n=D\)、\(n=D-1\) 或 \(n<63D/64\)。當 \(n=D-1\) 時，另證明存在平方長度為 \(q\)、對每一原向量內積平方為一的向量。這就是同一空間內所缺的代表向量。

`CongruenceNorm.lean` 先用兩種符號的能量估計找到稀疏例外，再以支撐大小推出 \(L=cJ\)。證明直接比較兩種符號位置上 \(G^2\) 元素的奇偶性，得出 \(\lambda\) 是整數。若 \(c\ne0\)，由所有代表向量張成全空間，得到 \(c(F-\lambda I)=ww^T\)，再由跡及二次型推出消去方程。這兩個步驟替代了原稿的有理代數整數和特徵值論證。

## 整數運算與換號

* `Congruences.lean` 的 `switch_rank_one` 對指標可任意的整數矩陣，以 \(2\times2\) 子式全為零表示秩至多一。假設矩陣模奇質數冪後對稱且對角常數，即可切換行列符號使其模該質數冪為常數。程式對指數作歸納，處理了全體元素皆可被質數整除的情形。
* `rank_one_deficiency` 從定理 10.2 後段的三條特徵值等式、整除及大小限制推出 \(c=-1,t=0,k=1,\beta=a-q\)。`primeDivisor p` 使用質數的整除乘積性質，並要求 \(p\ge2\)。
* `consecutive_squares` 核對相鄰整數平方的可能值。`mixed_rank_floor` 與 `covering_reduction` 由兩個秩下界推出定理 10.5 帶有向下取整的目標不等式。

## 引理 10.3 與定理 10.4

`CongruenceSubset.lean` 的 `integral_rank_uniform` 有一個明確估計。若 \(0<\varepsilon\le1/5\)、\(2\le\varepsilon q^2\)、\(D-n\le\varepsilon^2D/8\)，則對所有符合整數內積條件的非零實對稱矩陣 \(T\)，都有

\[
(1-5\varepsilon)q^2\operatorname{rank}T
\le 3(\operatorname{rank}T+2)\operatorname{tr}(T^2).
\]

`integral_rank_eventually` 以 \(\varepsilon\) 和 \(N\) 的量詞表示原稿的一致漸近下界。這裡允許每個索引有自己的 \(d,n,q,T\)，且 \(N\) 與選擇哪一個 \(T\) 無關。

`subset_classification` 在奇整數 \(q\ge15\) 和 \(D-n\le D/100000\) 下，從非空真子集的逐項同餘推出表中兩個可能的完整結論。證明把 \(U/b\) 的兩式同乘 \(b\)，並用整數 \(k\) 編碼 \(z+bk\) 的值。對偶格條件用全部生成向量與 \(w\) 的內積都是整數表示。這個證明用矩估計處理秩一分解後的因子。`subset_eventually` 由 \(D-n=o(q^4)\) 推得原稿的「對充分大 \(q\)」結論。`tight_dual_partition` 證明滿額時任一平方長度為 \(q/3\) 的對偶向量給出表中的支撐及補集。

## 定理 10.5 與第 11 節的覆蓋推論

`CoveringTheorem.lean` 的 `covering_real` 以實矩陣 \(W\) 的第 \(i\) 欄為原稿中的 \(v_i\)，要求平方長度為 \(q\ge3\)、互異向量內積為 \(\pm1\)。其餘輸入是質數 \(p\)、\(e\ge1\)、\(\nu_p(q^2-1)<2e+\nu_p(2)\)、模 \(p^e\) 的分塊座標，以及至少 \(n-u\) 個向量被兩塊的聯集涵蓋。證明也適用於 \(p=2\)，而且無需假設 \(q\) 為奇數或各欄張成整個環境空間。

`covering_quotient` 將分塊座標直接寫成商模的同構
\[
  \Lambda/p^e\Lambda\ \simeq\ (\mathbb Z/p^e)^s\times(\mathbb Z/p^e)^t.
\]
同構按整數純量作用表示。被覆蓋的向量須有一塊座標全為零。證得的自然數不等式是
\[
  \left\lfloor \frac{\min(s,t)^2}{9}\right\rfloor+n
  \le \frac{d(d+1)}2+u+1.
\]

* `CoveringLattice.lean` 的 `lattice_eq_span` 證明 \(\Lambda\) 為所有生成向量的整數張成。選取模 \(p^e\) 的基底提升矩陣 \(U\)、座標矩陣 \(Y\) 和餘項矩陣 \(Z\)，得到 \(G(I-p^eZ)=GUY\)。用伴隨矩陣清分母，行列式 \(\delta\) 不能被 \(p\) 整除。再以整數無窮遞降證明 \(U^TGU\) 非奇異及 \(s+t\le d\)。
* `CoveringForms.lean` 構造對稱矩陣的無序對座標、配對 \(B\)、投影矩陣、兩塊座標的右逆及混合積同餘。配對的第一項在分式域計算，允許逆 Gram 矩陣出現分母。
* `Elimination.lean` 在有理數中以分母不被 \(p\) 整除者構造局部環，逐次選取主元消去。兩個矩形測試由 `mixedFromInverse` 建立，免用 Smith 標準形。
* `CoveringWindow.lean` 的 `radical_upper` 由投影差的線性獨立性得到秩上界，`mixed_lower` 由模 \(p\) 化成單位矩陣得到秩下界。`covering_from_mixed_products` 合併兩項估計。
* `CoveringTheorem.lean` 的 `balanced_eventually` 由上述有限不等式推得均衡分塊時的漸近係數 \(17/36\)。`outside_eventually` 給出接近 \(1/2\) 密度且兩塊秩至少 \(\theta d\) 時，聯集外條數的漸近下界 \((\theta^2/9-o(1))d^2\)。

## 第 11 節

`CoveringWindow.lean` 以 `actualSystem` 表示由 \(n\) 個單位向量張成 \(\mathbb R^d\) 的等角線系統，`prescribedSystem` 指定共同餘弦為 \(1/q\)。`ambient` 容許實際張成維數低於環境維數。`largestFamily` 定義環境維數至多 \(d\) 的最大可實現條數。`largest_attained` 與 `largest_bound` 證明此最大值存在及其上界性質。

* `conjecture_limsup_equivalence` 證明猜想 11.1 兩種表述等價。原稿將嚴格缺口列為猜想，這個等價結論未斷言缺口成立。
* `GapEquivalence.lean` 的 `Gerzon.Gap.windowExplicit` 對實單位向量與實際張成空間直接證得命題 11.2 的等價式，角度局部化和所需的高密度上界都已在 Lean 中導出。
* `real_lines_window` 給出命題 11.2 的兩個方向，將 Neumann 與 Balla 的引理明列為輸入。相對界來自實向量系統的 `System.frame`。內部使用 `Congruences.lean` 的 `window_equivalence`，並用 `global_real_iff`、`window_real_iff` 連接實數缺口與整數分母版的量詞。
* `CongruenceSubset.lean` 的 `deleted_residual` 展開刪除若干線後的誤差矩陣。`no_scalar_after_deletion` 證明只缺一條線時，對任何 \(m\ge(q^2-1)/2\) 都無法滿足純量同餘。

## 正文其他結論與比較

`CongruenceConsequences.lean` 補上原稿以文字說明的推論。

* `bracket_positive` 核對對稱矩陣上內積的正定性。`gram_range`、`gram_support`、`subspace_support`、`spans` 分別證明 \(\mathrm{im}\,G=\mathrm{im}\,X^T\)、非零向量的支撐界、任意子空間的兩個支撐不等式與張成結論。`frame_close_eventually` 在 \(k=o(q^4)\) 時，以對所有向量成立的二次型估計表示 \(\|F-aI\|_{\rm op}=o(a)\)，並推出最終張成。
* `scalar_matrix_iff` 將逐項有限和寫回矩陣乘法。`rank_one_matrix` 直接用有理矩陣的秩至多一、自然數的質數與互質條件陳述定理 10.2。`minor_of_rank` 由秩假設推得每個二階子式為零。
* `gram_tight` 從滿額推出 \(G^2=aG\)。`deletion` 允許任意重排和刪去 \(h\) 條線，證明誤差是 \(-UU^T\)、\(U\) 的每一項皆為正負一，且誤差秩至多 \(h\)。`delete_one` 證明任意刪去一條線產生的誤差為 \(-ss^T\)，並排除模 \((q^2-1)/2\) 的全部純量同餘。
* `tight_small_examples` 在滿額且已給定平方長度為 \(q/3\) 的對偶向量時，分別算出 \(q=3,5\) 的 \(12+16,100+176\) 分割。原稿提及的兩套實例資料與 `verify_ternary.py` 沒有附上，這項結論保留對偶向量的存在假設。
* `projective_eventually` 驗證 \(k=o(q^4)\) 下的射影維數比較，結論只涉及維數。`cubic_deficiency` 證明 \(q^3\) 介於兩個漸近尺度之間，超過 \(L_q\) 且小於 \(D_q\)。`completion_density_loss` 給出明確上界 \(k/d_q^2\le 2.012/q^2\)，適用於 \(0\le k\le0.503q^2\)。
* `zero_coefficient` 給出零同餘下的有限式 \(n\le23d(d+1)/48\)。`zero_coefficient_eventually` 以任意正誤差表達漸近係數 \(23/48\)。`centered_rank_example` 證明逐項改取模五的最小絕對值代表，可把有理秩至多一的矩陣變成秩二的矩陣。

第 11 節引述的有限特徵最小重量、Gram 碼秩、逐項乘積空間與三元 Hilbert 函數等補充資料結果，未附原始補充證明或資料。這些引用沒有在上述檔案中作為已證結論。最後兩個研究問題以及一般角度的嚴格漸近缺口，原稿均保留為開放問題。
