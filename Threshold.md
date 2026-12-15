# 配對秩、抽取與壓縮的 Lean 證明

以下名稱可用於 Lean 的 `#check` 與 `#print axioms`。結論適用於實數域上的有限維內積空間。

## 第 2 節

- `Gerzon.Flat.nonsingularDimension` 在兩個單位球面上取範數的極小值，利用正、負擾動證明單射，再以維數推出引理 2.1 的非零配對分支。
- `Gerzon.Flat.pairingRank` 證明引理 2.1。配對秩定義為左側空間的維數減去左核維數。零配對分支使用子空間直和及歸納，平面分支以 Rayleigh 商取極小值，推出存在秩一係數型的矛盾。
- `Gerzon.Flat.flatRank` 證明推論 2.2 的 $3\dim W\le 2\dim E$。此結論無須另加值域張成全空間的假設。
- `Gerzon.Flat.extraction` 證明推論 2.3。逐次投影去除一個秩一係數型，以 `remove_flat` 保證平坦性，以 `kernelGrowth` 控制公共核的維數，最後將正交規一族擴充至基底。

## 第 3 節

`Threshold.lean` 只使用 Lean Std。`Gerzon.Threshold.integerObstruction` 在上下兩個秩估計下證明整數界，包含 $3\nmid q$ 時的額外一單位。`roundedRanks` 證明清除分母後的整數條件與原稿的上下取整式等價。這些算術命題的幾何前提由 `Critical.lean` 中的 `Gerzon.Geometry.Residual.obstruction` 和 `Gerzon.Geometry.terminalDeficiency` 連接。

## 第 4 節

- `Gerzon.Flat.regularElement` 利用有限維單射在擾動下保持單射的性質，證明極大秩元素的核恰為整個子空間的零化子。`regularRank` 給出支撐維數下界。
- `Gerzon.Flat.chain` 證明引理 4.2。它在雙重零化等於自身的子空間中選出相鄰的一對，由維數估計構造互相零化的等維子空間。
- `Gerzon.Flat.effectiveKernel` 和 `effectiveNoRankOne` 證明限制至公共核正交補後的退化性質。`supportFrame` 結合正交投影與 Bessel 不等式，得出壓縮後的跡下界。
- `Gerzon.Frame.pack_size`、`pack_trace`、`pack_overlap` 和 `pack_compl` 證明 Parseval 框架給出的正交投影的基本恆等式與不等式。`Gerzon.Frame.joint` 使用混合張量方向的一維正交投影建立聯合壓縮條件。
- `Gerzon.Threshold.compressionContradiction` 在 `TensorData`、`SideData` 和 `JointData` 的幾何恆等式下，推出 `Refinement.lean` 中 `refinedNoTerminal` 所需的純量條件。這包含兩種壓縮情形、消去重疊項與最終常數比較。所有小數都以精確分數表示。

`Threshold.lean` 中另有抽象狀態上的 `conditionalCompletion` 和歸納維數資料 `PairData`。直接從直線系統出發的證明與這些輔助命題分列，可依主覆蓋表查找。

## 第 2 節補充與第 5 節命題 5.3

- `Gerzon.Flat.codimOneDecomposition` 在值域張成整個目標、公共核為零、目標維數至多為源空間維數加一時，給出每一個係數型都是秩一的正交規一基底。
- `Gerzon.Flat.Sharpness.sharp` 以七個雙線性座標投影到全一向量的正交補，給出源空間四維、目標空間六維的明確例子。證明對稱、平坦、值域張成目標、公共核為零及不含秩一係數型。`Sharpness.multiples` 允許任意多個拷貝的正交直和。
- `Gerzon.Projective.wholeChart` 在所有交換複代數上，證明座標生成單位理想的解有唯一正規化。`uniqueRepresentative` 是任意擴域上非零解的版本。
- `chartUniversal` 給出仿射座標環的泛性質。它是原方程及正規化線性方程生成的理想對多項式環取商。`finiteReduced` 以正負號分解證明此商環在複數域上為有限維，而且是約化環。`realCoordinates` 證明任意擴域上正規化的解皆來自實向量。
- `veroneseIntersection` 證明 Veronese 映射對複線性方程的拉回等價於原方程。它同樣涵蓋含冪零元的測試代數。`criticalVeronese` 以矩陣實部與虛部表達實餘空間的複化。
- `projectiveCompletion` 直接使用臨界維數與原文的分段界，證明正規化後的複數點恰有 $k$ 個，且對應實矩陣線性獨立並張成指定正交補。$k=0$ 也包含在內。

命題 5.3 使用顯式仿射座標環及各測試代數上的方程。這裡未另建 Mathlib 的 `AlgebraicGeometry.Scheme` 物件。
