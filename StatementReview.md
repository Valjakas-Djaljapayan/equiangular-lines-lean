# 第 1 至 8 節的命題核對

原稿第 1 至 8 節共有 20 條編號命題。以下以正文的量詞、假設、範圍及結論比對 Lean 宣告，省略共同的 `Gerzon.` 前綴。沒有發現這 20 條命題的數值門檻、等號情形或主要結論與形式證明相衝突。第 5.3 條採座標環表示，對照範圍詳見表後。這項核對不涵蓋正文每個中間算式、文獻歸屬或未編號的評論。

| 原稿 | Lean 宣告 | 核對結果 |
| --- | --- | --- |
| 定理 1.1 | `Geometry.completion`、`Maximal.unitCompletion` | 奇數 q ≥ 3，0 ≤ k ≤ Lq。兩段門檻含 101 的分界、取整及 3 不整除 q 時的加一。唯一性是固定原系統的無向直線集合相等。 |
| 推論 1.2 | `Maximal.globalAlternative`、`criticalDimension`、`otherDimension` | 涵蓋所有 d ≥ 7。臨界維度的加強界保留未達絕對上界的條件，其他維度得到 d(d−1)/2。這三個宣告都無外加的角度定位假設。 |
| 定理 1.3 | `Hole.ambient_one`、`Maximal.ambient_large` | (i) 奇數 q ≥ 5，缺一條。唯一的新增投影矩陣來自原張成空間。(ii) 取 q ≥ 3C+101，於原張成空間的正交座標中證唯一補全。兩者均證秩恰為 q²−2。 |
| 推論 1.4 | `Maximal.intervalOne`、`intervalStrong` | 保留 N(dq) < Dq。第一界從奇數 19 開始，第二界從 3C+101 開始。兩界對所有 d ≤ Rq 成立。 |
| 引理 2.1 | `Flat.pairingRank`、`nonsingularDimension` | 配對秩用左空間維度減左核維度表示。無零積時的值域張成維度下界不要求排除秩一係數。 |
| 推論 2.2 | `Flat.flatRank` | 零公共核且無秩一係數時有 3 dim W ≤ 2 dim E。 |
| 推論 2.3 | `Flat.extraction` | 給出正交標準基底及其中 j 個秩一係數，滿足 3s ≤ 2k+j。代入 k=s+e 即得 k−j ≤ 3e。 |
| 引理 3.1 | `Geometry.Critical.exists_residual`、`Residual.tensor`、`flat`、`sandwich`、`frame`、`squares`、`traces`、`isometry`、`trace_Phi` | 涵蓋殘餘基底、張量交換對稱性、兩個算子表示式、平方和、兩個跡及兩個配對恆等式。 |
| 命題 3.2 | `Geometry.Residual.obstruction`、`Geometry.terminalDeficiency` | 對實際殘餘矩陣給出消去分母後的整數秩上下界，並保留 3 不整除 q 所多出的一單位。 |
| 引理 3.3 | `Geometry.smallUnique` | 兩個補全包含同一原系統且缺額不超過 d=q²−2 即相等。 |
| 定理 4.1 | `Geometry.refinedCompletion` | q ≥ 101 為奇數。以 1000k ≤ 503q² 精確表達小數門檻。 |
| 引理 4.2 | `Flat.chain` | 取整數 ρ=4k−6s=4r，沒有捨入。給出 V、U、兩空間的維度、零配對及兩個 t 上界。 |
| 定理 5.1 | `Uniqueness.uniqueness`、`different_line` | 適用於實數 q ≥ 11 及 d ≤ q²。等號時的條數、角度、定向後的內積、正倍數總和與其餘正交條件均在 `equality_case`。 |
| 推論 5.2 | `Uniqueness.overlap`、`Geometry.largeUnique`、`Uniqueness.design` | 分別處理嚴格重疊、固定原系統的補全唯一性及等號情形。等號時以兩個完整差集各有 k₀ 條描述，證 q+1 為平方數及雙向區組大小、交數與入射條件。 |
| 命題 5.3 | `Projective.wholeChart`、`finiteReduced`、`pointReal`、`veroneseIntersection`、`criticalVeronese`、`projectiveCompletion` | 複座標環有限且約化，所有規範化代表皆實。臨界維度檢查 Veronese 拉回方程、恰 k 點以及殘餘空間的基底。 |
| 命題 6.1 | `Geometry.System.absolute`、`relative`、`Maximal.absolute`、`relativeMaximum` | 分別對任意系統及其最大值證明絕對、相對上界，後者保留 dα² < 1。任意索引族由 `Maximal.familyFinite` 證為有限。固定角度最大值可達，`Maximal.maximumOverAngles` 連接 Nα(d) 與 N(d)。 |
| 引理 6.2 | `Maximal.angleRigid` | d ≥ 7 且 n > d(d−1)/2 時，張成全空間，角度倒數為奇數 q ≥ 3 且 q²=d+2。 |
| 推論 6.3 | `Geometry.Two.twoDistance` | 在 r=q²−3 維保留原向量集合，直接證許可內積與目標大小的唯一擴張。 |
| 定理 8.1 | `SpanBounds.Frame.rigid`、`Maximal.spanDimension` | 可取 C=10³⁰+2。將秩上界與下界合併，對 q ≥ 101、k+Cq ≤ q² 且秩 ≤ 2q² 證明秩恰為 q²−2。 |
| 引理 8.2 | `Maximal.angleLarge`、`angleSmall` | 大參數區間用 Dq−Lq，三個小區間用 Dq−1，右端點依序為 75、116、221。兩種情形均得角度與條數上界。 |

第 7 節證明定理 1.3(i)，沒有另外編號的命題。表內 C 表示定理 8.1 所取的常數。無向直線以固定長度代表向量的外積表示，因此更換符號不影響集合或唯一性。

**第 5.3 條的表示範圍。** `RingChart` 是複多項式環模掉原方程及一條線性規範化方程。對任意交換複代數，若齊次座標生成單位理想，`anchorUnit` 和 `wholeChart` 保證選定線性函數可逆並給出唯一規範化。有限性與約化性證到此商環，Veronese 拉回也對交換複代數成立。形式化未另用 mathlib 的 `Proj`、`Scheme` 物件建構整體概形同構。

**引用與證明路徑。** 第 1.2、1.4、6.2、8.2 條採用 `Applications.lean` 與 `DenseInterval.lean` 的最終版本。較早的輔助定理中可見 `Cited`，上述最終結論均已自行證出所需角度及譜界。第 5、7、8 節有替代推導，故證成結論不代表原文每條推導已逐行重現。
