import Density

/-! An independent exclusion for q = 9. The second and fourth moments
force the integral dual lengths required by the lattice obstruction. -/
noncomputable section
namespace Gerzon.Even
open Gerzon.Geometry Gerzon.Bounds Gerzon.Maximal Finset

private lemma squarefree30 (p : ℕ) (hp : p.Prime) : ¬p * p ∣ 30 := by
  intro hd
  have hle : p * p ≤ 30 := Nat.le_of_dvd (by decide) hd
  have hlo := hp.two_le
  have h5 : p ≤ 5 := by nlinarith
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 by omega) with h|h|h|h <;>
    subst p <;> norm_num at hd

private lemma fourthModFour (z : ℤ) : z ^ 4 ≡ z ^ 2 [ZMOD 4] := by
  have hs : ∀ x : ZMod 4, x ^ 4 = x ^ 2 := by decide
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  rw [Int.cast_pow, Int.cast_pow]
  exact hs _

theorem dualLength9 {n m : ℕ} {v : Fin n → Vec m}
    (h : Residual ((9 : ℕ) : ℝ) v (fun _ : Fin 0 => 0)) (w : Vec m)
    (hw : ∀ i, ∃ z : ℤ, ip (v i) w = (z : ℝ)) : ∃ z : ℤ, ip w w = (z : ℝ) := by
  choose z hz using hw
  let a := ∑ i, z i ^ 2
  let b := ∑ i, z i ^ 4
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := sum_nonneg fun _ _ => by positivity
  obtain ⟨h1, h2⟩ := moments h w
  have ea : (a : ℝ) = ∑ i, ip (v i) w ^ 2 := by simp only [a, Int.cast_sum, Int.cast_pow, hz]
  have eb : (b : ℝ) = ∑ i, ip (v i) w ^ 4 := by simp only [b, Int.cast_sum, Int.cast_pow, hz]
  rw [← ea, Nat.cast_ofNat] at h1
  rw [← eb, Nat.cast_ofNat] at h2
  have ha' : (a.toNat : ℝ) = ((180 : ℕ) : ℝ) * (2 * ip w w) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha, Nat.cast_ofNat]
    linarith only [h1]
  have hb' : (b.toNat : ℝ) = ((30 : ℕ) : ℝ) * (2 * ip w w) ^ 2 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hb, Nat.cast_ofNat]
    linarith only [h2]
  obtain ⟨s, hs⟩ := denOne (by decide) ha' ⟨_, hb'⟩ squarefree30
  rw [hs] at ha' hb'
  have h₁ : a.toNat = 180 * s := by exact_mod_cast ha'
  have h₂ : b.toNat = 30 * s ^ 2 := by exact_mod_cast hb'
  have hm : b ≡ a [ZMOD 4] := by
    unfold a b
    rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
    exact dvd_sum fun i _ => Int.modEq_iff_dvd.mp (fourthModFour (z i))
  have hev : s % 2 = 0 := by
    unfold Int.ModEq at hm
    have hs2 : s ^ 2 % 2 = 0 := by omega
    rw [sq, Nat.mul_mod] at hs2
    by_contra ht
    rw [show s % 2 = 1 by omega] at hs2
    contradiction
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hev
  rw [hu, Nat.cast_mul, Nat.cast_ofNat] at hs
  refine ⟨u, ?_⟩
  rw [Int.cast_natCast]
  linarith only [hs]

theorem endpoint9 : N (d 9) < D 9 :=
  endpoint (by decide) (by decide) (fun _ h => dualLength9 h)

/-- The entire q = 9 row now follows without a design nonexistence premise. -/
theorem concrete9 : Comparison 9 79 116 3159 3118 3158 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact criticalDimension (p := 9) (by decide) (by decide) endpoint9
  intro m _ hm
  have h : N m ≤ 3158 := intervalSmall (.inr (.inl ⟨rfl, hm⟩)) endpoint9
  exact ⟨h, Nat.lt_succ_of_le h⟩

/-- Both numerical tables, with q = 9 and q = 21 supplied by lattice arguments. -/
theorem tables (h7 : ¬ TightDesign 7) (h13 : ¬ TightDesign 13)
    (x1 : ∀ q, xu1 q → ¬ TightDesign q) (x2 : ∀ q, xu2 q → ¬ TightDesign q) :
    (N 47 ≤ 1101 ∧ N 79 ≤ 3118 ∧ N 167 ≤ 13941 ∧ N 439 ≤ 96358 ∧
      N 1087 ≤ 590782 ∧ N 31327 ≤ 490690369 ∧ N 37247 ≤ 693669391 ∧
      N 40399 ≤ 816039478 ∧ N 113567 ≤ 6448731402) ∧
    (Comparison 7 47 75 1127 1101 1126 ∧ Comparison 9 79 116 3159 3118 3158 ∧
      Comparison 13 167 221 14027 13941 14026) := by
  have h₇ := excludeDesign (by decide : 3 ≤ 7) h7
  have h₁₃ := excludeDesign (by decide : 3 ≤ 13) h13
  obtain ⟨x33, x177, x201, x193, x337⟩ := xu_table_conditions
  have c7 : N 47 ≤ 1101 := criticalDimension (p := 7) (by decide) (by decide) h₇
  have c13 : N 167 ≤ 13941 := criticalDimension (p := 13) (by decide) (by decide) h₁₃
  refine ⟨⟨c7, criticalDimension (p := 9) (by decide) (by decide) endpoint9, c13,
      criticalDimension (p := 21) (by decide) (by decide) endpoint21,
      criticalDimension (p := 33) (by decide) (by decide) (excludeDesign (by decide) (x1 33 x33)),
      criticalDimension (p := 177) (by decide) (by decide) (excludeDesign (by decide) (x1 177 x177)),
      criticalDimension (p := 193) (by decide) (by decide) (excludeDesign (by decide) (x2 193 x193)),
      criticalDimension (p := 201) (by decide) (by decide) (excludeDesign (by decide) (x1 201 x201)),
      criticalDimension (p := 337) (by decide) (by decide) (excludeDesign (by decide) (x2 337 x337))⟩,
    ⟨?_, concrete9, ?_⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, c7, ?_⟩
    intro m _ hm
    have h : N m ≤ 1126 := intervalSmall (.inl ⟨rfl, hm⟩) h₇
    exact ⟨h, Nat.lt_succ_of_le h⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, c13, ?_⟩
  intro m _ hm
  have h : N m ≤ 14026 := intervalSmall (.inr (.inr ⟨rfl, hm⟩)) h₁₃
  exact ⟨h, Nat.lt_succ_of_le h⟩

end Gerzon.Even
end
