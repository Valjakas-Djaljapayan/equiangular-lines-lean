import Applications
import DenseInterval

/-! Concrete applications of the design exclusions. The arithmetic
conditions are checked in Bounds. All bounds concern N at unrestricted angle. -/
namespace Gerzon.Maximal
open Gerzon.Bounds

/-- A comparison row records the old numerical bound D_q − 1, both new
bounds, their improvements, and the actual estimates for the maxima. -/
def Comparison (q left right previous endpoint interval : ℕ) : Prop :=
  d q = left ∧ D q - 1 = previous ∧ D q - L q - 1 = endpoint ∧ D q - 2 = interval ∧
  endpoint + L q = previous ∧ interval + 1 = previous ∧
  N left ≤ endpoint ∧ ∀ m, left ≤ m → m ≤ right → N m ≤ interval ∧ N m < previous

private theorem compareRow {q left right previous endpoint interval : ℕ}
    (hp : 3 ≤ q) (ho : q % 2 = 1) (hex : N (d q) < D q)
    (hrow : d q = left ∧ D q - 1 = previous ∧ D q - L q - 1 = endpoint ∧
      D q - 2 = interval ∧ endpoint + L q = previous ∧ interval + 1 = previous)
    (hi : ∀ m, m ≤ right → N m ≤ D q - 2) :
    Comparison q left right previous endpoint interval := by
  obtain ⟨hd, hprev, hleft, hint, hgap, hdelta⟩ := hrow
  refine ⟨hd, hprev, hleft, hint, hgap, hdelta, ?_, ?_⟩
  · rw [← hd, ← hleft]
    exact criticalDimension hp ho hex
  intro m _ hm
  have hu := hi m hm
  rw [hint] at hu
  exact ⟨hu, hdelta ▸ Nat.lt_succ_of_le hu⟩

/-- Table 1. All three rows depend only on the three stated design exclusions. -/
theorem introTable (h7 : ¬ TightDesign 7) (h9 : ¬ TightDesign 9)
    (h13 : ¬ TightDesign 13) :
    Comparison 7 47 75 1127 1101 1126 ∧
    Comparison 9 79 116 3159 3118 3158 ∧
    Comparison 13 167 221 14027 13941 14026 := by
  have h₇ := excludeDesign (by decide : 3 ≤ 7) h7
  have h₉ := excludeDesign (by decide : 3 ≤ 9) h9
  have h₁₃ := excludeDesign (by decide : 3 ≤ 13) h13
  refine ⟨compareRow (by decide) (by decide) h₇ (by decide) ?_,
    compareRow (by decide) (by decide) h₉ (by decide) ?_,
    compareRow (by decide) (by decide) h₁₃ (by decide) ?_⟩
  · exact fun _ hm => intervalSmall (.inl ⟨rfl, hm⟩) h₇
  · exact fun _ hm => intervalSmall (.inr (.inl ⟨rfl, hm⟩)) h₉
  · exact fun _ hm => intervalSmall (.inr (.inr ⟨rfl, hm⟩)) h₁₃

private theorem endpointRow {q dim factor ell previous gap : ℕ}
    (hr : row q dim factor ell previous gap) (hp : 3 ≤ q) (ho : q % 2 = 1)
    (hex : N (d q) < D q) : N dim ≤ gap := by
  rw [← hr.1, ← hr.2.2.2.2]
  exact criticalDimension hp ho hex

/-- Table 2, using the arithmetically verified rows and Xu conditions.
The q = 21 exclusion is kept independent of the design citations. -/
theorem criticalTable (h7 : ¬ TightDesign 7) (h9 : ¬ TightDesign 9)
    (h13 : ¬ TightDesign 13) (x1 : ∀ q, xu1 q → ¬ TightDesign q)
    (x2 : ∀ q, xu2 q → ¬ TightDesign q) (h21 : N (d 21) < D 21) :
    N 47 ≤ 1101 ∧ N 79 ≤ 3118 ∧ N 167 ≤ 13941 ∧ N 439 ≤ 96358 ∧
    N 1087 ≤ 590782 ∧ N 31327 ≤ 490690369 ∧ N 37247 ≤ 693669391 ∧
    N 40399 ≤ 816039478 ∧ N 113567 ≤ 6448731402 := by
  obtain ⟨r7, r9, r13, r21, r33, r177, r193, r201, r337⟩ := critical_table
  obtain ⟨x33, x177, x201, x193, x337⟩ := xu_table_conditions
  exact ⟨endpointRow r7 (by decide) (by decide) (excludeDesign (by decide) h7),
    endpointRow r9 (by decide) (by decide) (excludeDesign (by decide) h9),
    endpointRow r13 (by decide) (by decide) (excludeDesign (by decide) h13),
    endpointRow r21 (by decide) (by decide) h21,
    endpointRow r33 (by decide) (by decide) (excludeDesign (by decide) (x1 33 x33)),
    endpointRow r177 (by decide) (by decide) (excludeDesign (by decide) (x1 177 x177)),
    endpointRow r193 (by decide) (by decide) (excludeDesign (by decide) (x2 193 x193)),
    endpointRow r201 (by decide) (by decide) (excludeDesign (by decide) (x1 201 x201)),
    endpointRow r337 (by decide) (by decide) (excludeDesign (by decide) (x2 337 x337))⟩

/-- The first finite comparison following Table 2. -/
theorem comparison21 (h21 : N (d 21) < D 21) :
    R 21 = 526 ∧ Comparison 21 439 526 96579 96358 96578 := by
  refine ⟨by decide, compareRow (by decide) (by decide) h21 (by decide) ?_⟩
  exact fun _ hm => intervalOne (by decide) (by decide) (hm.trans (by decide)) h21

/-- The second finite comparison following Table 2. -/
theorem comparison33 (x1 : ∀ q, xu1 q → ¬ TightDesign q) :
    R 33 = 1222 ∧ Comparison 33 1087 1222 591327 590782 591326 := by
  have h33 := excludeDesign (by decide : 3 ≤ 33) (x1 33 xu_table_conditions.1)
  refine ⟨by decide, compareRow (by decide) (by decide) h33 (by decide) ?_⟩
  exact fun _ hm => intervalOne (by decide) (by decide) (hm.trans (by decide)) h33

end Gerzon.Maximal
