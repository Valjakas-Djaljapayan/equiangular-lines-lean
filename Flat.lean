import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
Section 2, the nonsingular-pair assertion of the pairing lemma.
On the product of the two unit spheres, choose a minimizing pair (x,y).
We prove injectivity of (v,u) ↦ (β(v,y)+β(x,u), ⟪x,v⟫) by evaluating
the objective at ±t. This algebraic argument avoids taking derivatives.
-/

noncomputable section
open Module Metric
open scoped RealInnerProductSpace
namespace Gerzon.Flat

set_option maxHeartbeats 1000000

variable {V U E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ V] [InnerProductSpace ℝ U]
    [InnerProductSpace ℝ E]

def valueSpan (β : V →ₗ[ℝ] U →ₗ[ℝ] E) : Submodule ℝ E :=
  Submodule.span ℝ {e | ∃ v u, β v u = e}

def IsFlat (β : V →ₗ[ℝ] U →ₗ[ℝ] E) : Prop :=
  ∀ x y v u, ⟪β x y, β v u⟫ = ⟪β v y, β x u⟫

def Nonsingular (β : V →ₗ[ℝ] U →ₗ[ℝ] E) : Prop :=
  ∀ v u, v ≠ 0 → u ≠ 0 → β v u ≠ 0

theorem mem_valueSpan (β : V →ₗ[ℝ] U →ₗ[ℝ] E) (v : V) (u : U) :
    β v u ∈ valueSpan β :=
  Submodule.subset_span (s := {e | ∃ v u, β v u = e}) ⟨v, u, rfl⟩

private theorem minimizer [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    [Nontrivial V] [Nontrivial U] (β : V →ₗ[ℝ] U →ₗ[ℝ] E) :
    ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ∀ v u, ‖β x y‖^2*‖v‖^2*‖u‖^2 ≤ ‖β v u‖^2 := by
  letI := FiniteDimensional.proper_real V
  letI := FiniteDimensional.proper_real U
  let B : V →ₗ[ℝ] (U →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap.comp β
  have hB : Continuous (fun p : V × U => β p.1 p.2) :=
    (B.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd
  have hc := (isCompact_sphere (0 : V) 1).prod (isCompact_sphere (0 : U) 1)
  have hV : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hU : (sphere (0 : U) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨⟨x,y⟩, hxy, hmin⟩ := hc.exists_isMinOn (hV.prod hU) (hB.norm.pow 2).continuousOn
  refine ⟨x,y, mem_sphere_zero_iff_norm.mp hxy.1, mem_sphere_zero_iff_norm.mp hxy.2, ?_⟩
  intro v u
  by_cases hv : v = 0
  · simp [hv]
  by_cases hu : u = 0
  · simp [hu]
  have hvp := norm_pos_iff.mpr hv
  have hup := norm_pos_iff.mpr hu
  have hvm : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hvp.ne']
  have hum : ‖u‖⁻¹ • u ∈ sphere (0 : U) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hup.ne']
  have he : ‖β x y‖^2 ≤ ‖β (‖v‖⁻¹ • v) (‖u‖⁻¹ • u)‖^2 :=
    hmin (show (‖v‖⁻¹ • v, ‖u‖⁻¹ • u) ∈ sphere (0 : V) 1 ×ˢ sphere (0 : U) 1 from ⟨hvm,hum⟩)
  rw [map_smul β, LinearMap.smul_apply, map_smul, norm_smul_of_nonneg (by positivity),
    norm_smul_of_nonneg (by positivity)] at he
  field_simp at he
  have hmul := (le_div_iff₀ (by positivity : 0 < (‖v‖ * ‖u‖) ^ 2)).mp he
  linarith only [hmul]

private theorem negativeVariation {m a b c d z : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 0)
    (H : ∀ t : ℝ, m*(1+t^2*a)*(1+2*t*z+t^2*b) ≤ m+2*t^2*d+t^4*c) : False := by
  let t := Real.sqrt (m*a/(c+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t^2*(c+1) = m*a := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have h1 : 0 ≤ m*t^2*b := by positivity
  have h2 : 0 ≤ m*t^4*a*b := by positivity
  have h3 : t^2*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hd
  have h4 : 0 < t^4 := by positivity
  linarith only [H t, H (-t), h1, h2, h3, h4, congrArg (fun r : ℝ => t^2*r) ht2]

private theorem normSqSmul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (t : ℝ) (v : W) : ‖t • v‖^2 = t^2*‖v‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem kernel {β : V →ₗ[ℝ] U →ₗ[ℝ] E} (hf : IsFlat β) (hn : Nonsingular β)
    {x v : V} {y u : U} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hmin : ∀ v u, ‖β x y‖^2*‖v‖^2*‖u‖^2 ≤ ‖β v u‖^2)
    (hk : β v y + β x u = 0) (ho : ⟪x,v⟫ = 0) :
    (v,u) = (0,0) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  by_cases hv : v = 0
  · have hz : β x u = 0 := by simpa [hv] using hk
    have hu : u = 0 := by
      by_contra hu'
      exact hn x u hx0 hu' hz
    simp [hv,hu]
  have hp : 0 < ‖β x y‖^2 := pow_pos (norm_pos_iff.mpr (hn x y hx0 hy0)) 2
  have hvp : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) 2
  have hd : ⟪β x y, β v u⟫ ≤ 0 := by
    rw [hf x y v u, eq_neg_of_add_eq_zero_left hk, inner_neg_left,
        real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  exfalso
  apply negativeVariation (z := ⟪y,u⟫) hp hvp (sq_nonneg ‖u‖)
    (sq_nonneg ‖β v u‖) hd
  intro t
  have he : β (x+t • v) (y+t • u) = β x y + t^2 • β v u := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [eq_neg_of_add_eq_zero_left hk]
    module
  have h := hmin (x+t • v) (y+t • u)
  rw [he, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, hx, hy,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ho,
      normSqSmul, normSqSmul, normSqSmul] at h
  linarith only [h]

/-- First part of the proof of Lemma 2.1. No restriction on the ranks
of the coefficient forms is needed. -/
theorem nonsingularDimension [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ E] [Nontrivial V] [Nontrivial U]
    (β : V →ₗ[ℝ] U →ₗ[ℝ] E) (hf : IsFlat β) (hn : Nonsingular β) :
    finrank ℝ V + finrank ℝ U ≤ finrank ℝ (valueSpan β) + 1 := by
  obtain ⟨x,y,hx,hy,hmin⟩ := minimizer β
  let D : V × U →ₗ[ℝ] E := (β.flip y).coprod (β x)
  have hD : ∀ p : V × U, D p ∈ valueSpan β := fun p =>
    (valueSpan β).add_mem (mem_valueSpan β p.1 y) (mem_valueSpan β x p.2)
  let L : V × U →ₗ[ℝ] (valueSpan β) × ℝ :=
    (D.codRestrict _ hD).prod ((innerₗ V x).comp (LinearMap.fst ℝ V U))
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v,u⟩ hk
    have h1 : β v y + β x u = 0 :=
      congrArg (fun p : valueSpan β × ℝ => p.1.val) hk
    have h2 : ⟪x,v⟫ = 0 := congrArg Prod.snd hk
    exact kernel hf hn hx hy hmin h1 h2
  simpa only [finrank_prod, finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

end Gerzon.Flat
