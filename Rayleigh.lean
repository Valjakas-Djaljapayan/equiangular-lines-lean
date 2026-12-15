import Flat

/-! A variational argument for simultaneous reduction of one positive
definite and one symmetric real bilinear form. -/
noncomputable section
open Module Metric
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [Nontrivial U]

omit [Nontrivial U] in
private theorem diagonal_continuous (B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) :
    Continuous (fun u => B u u) := by
  let A : U →ₗ[ℝ] (U →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap.toLinearMap.comp B
  exact A.continuous_of_finiteDimensional.clm_apply continuous_id

omit [FiniteDimensional ℝ U] [Nontrivial U] in
private theorem diagonal_smul (B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (r : ℝ) (u : U) :
    B (r • u) (r • u) = r^2 * B u u := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ U] [Nontrivial U] in
private theorem psd_zero_row (B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hb : ∀ u, 0 ≤ B u u)
    {v : U} (hv : B v v = 0) : ∀ w, B v w = 0 := by
  intro w
  have h := hb (w + (-(B w w+1)/(2*B v w)) • v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hs w v, hv] at h
  by_contra hn
  have he := div_mul_cancel₀ (-(B w w+1)) (show 2*B v w ≠ 0 by exact mul_ne_zero two_ne_zero hn)
  linarith only [he, h]

theorem rayleigh (A B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (ha : ∀ u, u ≠ 0 → 0 < A u u) (sa : ∀ v w, A v w=A w v)
    (sb : ∀ v w, B v w=B w v) :
    ∃ c : ℝ, ∃ v : U, v ≠ 0 ∧ ∀ w, B v w = c*A v w := by
  letI := FiniteDimensional.proper_real U
  have hp : ∀ u ∈ sphere (0 : U) 1, 0 < A u u := by
    intro u hu
    exact ha u (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num))
  have hc : ContinuousOn (fun u => B u u / A u u) (sphere (0 : U) 1) :=
    (diagonal_continuous B).continuousOn.div (diagonal_continuous A).continuousOn
      (fun u hu => (hp u hu).ne')
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0 : U) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc
  let c := B v v / A v v
  let D := B-c • A
  have hD : ∀ u, 0 ≤ D u u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have hup := norm_pos_iff.mpr hu
    let r := ‖u‖⁻¹
    have hh : r • u ∈ sphere (0 : U) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (by dsimp [r]; positivity)]
      exact inv_mul_cancel₀ hup.ne'
    have hb : c ≤ B (r • u) (r • u) / A (r • u) (r • u) := hmin hh
    have he := (le_div_iff₀ (hp _ hh)).mp hb
    rw [diagonal_smul, diagonal_smul] at he
    change 0 ≤ B u u - c*A u u
    apply le_of_mul_le_mul_left _ (show 0 < r^2 by dsimp [r]; positivity)
    linarith only [he]
  have sv : D v v = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp v hv).ne').symm
  have sd : ∀ z w, D z w = D w z := by
    intro z w
    change B z w - c*A z w = B w z - c*A w z
    rw [sa, sb]
  refine ⟨c,v,norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num), ?_⟩
  intro w
  exact sub_eq_zero.mp (psd_zero_row D sd hD sv w)

end Gerzon.Flat
