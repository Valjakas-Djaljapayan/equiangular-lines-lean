import Lines
import Pairing
import Threshold

/-! From the four-index residual tensor to a flat bilinear map, defined on the
whole ambient space. Restriction to a complement handles the common kernel. -/
noncomputable section
open Module Finset
open scoped RealInnerProductSpace
namespace Gerzon.Geometry
open Gerzon.Flat
set_option maxHeartbeats 900000

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d k : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d} {B : Fin k → Symm d}

def unitVec (i : Fin d) : Eucl d := EuclideanSpace.single i 1

lemma basis_expand (x : Eucl d) : x = ∑ i, x i • unitVec i := by
  simpa only [unitVec, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm

lemma scalar_inner (x y : ℝ) : ⟪x,y⟫ = x * y := (show ⟪x,y⟫ = y*x from rfl).trans (mul_comm _ _)

def beta (B : Fin k → Symm d) : Eucl d →ₗ[ℝ] Eucl d →ₗ[ℝ] Eucl k where
  toFun x :=
    { toFun := fun y => (WithLp.equiv 2 _).symm (fun j => ∑ a, ∑ b, x a * y b * B j s(a,b))
      map_add' := by
        intro y z
        ext j
        simp [mul_add, add_mul, sum_add_distrib]
      map_smul' := by
        intro r y
        ext j
        simp [mul_sum, mul_assoc, mul_left_comm] }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    ext j
    simp [add_mul, sum_add_distrib]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    ext j
    simp [mul_sum, mul_assoc]

lemma beta_entry (x y : Eucl d) (j : Fin k) :
    beta B x y j = ∑ a, ∑ b, x a * y b * B j s(a,b) := rfl

lemma beta_unit (a b : Fin d) (j : Fin k) :
    beta B (unitVec a) (unitVec b) j = B j s(a,b) := by
  simp [beta_entry, unitVec, EuclideanSpace.single_apply, ite_mul, mul_ite]

lemma beta_sym (B : Fin k → Symm d) : Symmetric (beta B) := by
  intro x y
  ext j
  rw [beta_entry, beta_entry, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [mul_comm (x a), @Sym2.eq_swap _ a b]

lemma Residual.isFlat (h : Residual q v B) : IsFlat (beta B) := by
  intro x y z w
  rw [basis_expand x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine sum_congr rfl fun a _ => congrArg (fun t : ℝ => x a * t) ?_
  rw [basis_expand y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine sum_congr rfl fun b _ => congrArg (fun t : ℝ => y b * t) ?_
  rw [basis_expand z]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine sum_congr rfl fun c _ => congrArg (fun t : ℝ => z c * t) ?_
  rw [basis_expand w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine sum_congr rfl fun e _ => congrArg (fun t : ℝ => w e * t) ?_
  simp only [PiLp.inner_apply, beta_unit, scalar_inner]
  rw [@Sym2.eq_swap _ a b, h.flat b a c e, @Sym2.eq_swap _ b c]

lemma coeff_unit (u : Eucl k) (a b : Fin d) :
    coeff (beta B) u (unitVec a) (unitVec b) = (∑ j, u j • B j) s(a,b) := by
  simp only [coeff_apply, PiLp.inner_apply, beta_unit, scalar_inner, sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

def toCoord (d : ℕ) : Eucl d ≃ₗ[ℝ] Vec d := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv

lemma rank_beta (B : Fin k → Symm d) :
    (mat (R B)).rank ≤ finrank ℝ (LinearMap.range (beta B)) := by
  let M := (mat (R B)).mulVecLin.comp (toCoord d).toLinearMap
  have hker : LinearMap.ker (beta B) ≤ LinearMap.ker M := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext a
    change ∑ b, R B s(a,b) * x b = 0
    simp only [R,Phi,sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    have hz := congrArg (fun z : Eucl k => z j)
      (LinearMap.congr_fun hx (unitVec a))
    change beta B x (unitVec a) j = 0 at hz
    simp only [beta_entry, unitVec, EuclideanSpace.single_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at hz
    simp only [mul_assoc, ← mul_sum]
    convert mul_eq_zero_of_right (frob (eye d) (B j)) hz using 2
    apply sum_congr rfl
    intro b _
    rw [mul_comm, @Sym2.eq_swap _ a b]
  have hr : LinearMap.range M = LinearMap.range (mat (R B)).mulVecLin := by
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (toCoord d).surjective)
  have h₁ := M.finrank_range_add_finrank_ker
  have h₂ := (beta B).finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hker
  rw [hr] at h₁
  unfold Matrix.rank
  omega

end Gerzon.Geometry
end

noncomputable section
open Module Finset
open scoped RealInnerProductSpace Classical
namespace Gerzon.Geometry
open Gerzon.Flat

variable {d k : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d} {B : Fin k → Symm d}

/-- A nonzero symmetric coefficient form of rank one gives a square up to scale. -/
lemma rank_one_square (F : Eucl d →ₗ[ℝ] Eucl d →ₗ[ℝ] ℝ)
    (hs : ∀ a b, F a b = F b a) (hr : finrank ℝ (LinearMap.range F) = 1) :
    ∃ z, F z z ≠ 0 ∧ ∀ x y, F z x * F z y = F z z * F x y := by
  have hex : ∃ z, F z z ≠ 0 := by
    by_contra! hz
    have hf : F = 0 := by
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro b
      have e := hz (a+b)
      rw [map_add F, LinearMap.add_apply, map_add, map_add, hz, hz, hs b a] at e
      change F a b = 0
      linarith
    rw [hf, LinearMap.range_zero, finrank_bot] at hr
    contradiction
  obtain ⟨z,hz⟩ := hex
  let Z : LinearMap.range F := ⟨F z, z, rfl⟩
  have hZ : Z ≠ 0 := by
    intro he
    exact hz (LinearMap.congr_fun (congrArg Subtype.val he) z)
  refine ⟨z,hz,?_⟩
  intro x y
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' Z hZ).mp hr ⟨F x, x, rfl⟩
  have he : c • F z = F x := congrArg Subtype.val hc
  rw [hs z x, ← he, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma rank_one_vector (u : Eucl k)
    (hr : finrank ℝ (LinearMap.range (coeff (beta B) u)) = 1) :
    ∃ w : Vec d, w ≠ 0 ∧ ∃ t : ℝ, P w = t • (∑ j, u j • B j) := by
  let F := coeff (beta B) u
  have hs (x y) : F x y = F y x := coeff_symm (beta_sym B) _ _ _
  obtain ⟨z,hz,hf⟩ := rank_one_square F hs hr
  let w : Vec d := fun i => F z (unitVec i)
  have hn : w ≠ 0 := by
    intro he
    have hh (i : Fin d) : F z (unitVec i) = 0 := congrFun he i
    have hzz := congrArg (F z) (basis_expand z)
    simp only [map_sum,map_smul,hh,smul_zero,sum_const_zero] at hzz
    exact hz hzz
  refine ⟨w,hn,F z z,?_⟩
  funext p
  refine Sym2.ind ?_ p
  intro a b
  rw [entryP, Pi.smul_apply, smul_eq_mul, ← coeff_unit]
  exact hf _ _

lemma normalize_projector {q : ℝ} (hq : 1 < q) {w : Vec d} (hw : w ≠ 0) :
    ∃ y : Vec d, ip y y = q ∧ ∃ t : ℝ, P y = t • P w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hpos : 0 < ip w w := lt_of_lt_of_le (mul_self_pos.mpr hi)
    (single_le_sum (f := fun a => w a * w a) (fun _ _ => mul_self_nonneg _) (mem_univ i))
  let r := Real.sqrt (q / ip w w)
  have he : r*r = q / ip w w := Real.mul_self_sqrt (div_nonneg (by linarith) hpos.le)
  refine ⟨r • w, ?_, r*r, ?_⟩
  · rw [← trP]
    have hp : P (r • w) = (r*r) • P w := by
      funext p
      refine Sym2.ind ?_ p
      intro a b
      simp only [entryP, Pi.smul_apply, smul_eq_mul]; ring
    rw [hp, tr_smul, trP, he, div_mul_cancel₀ _ hpos.ne']
  · funext p
    refine Sym2.ind ?_ p
    intro a b
    simp only [entryP, Pi.smul_apply, smul_eq_mul]; ring

theorem Residual.noRankOne (h : Residual q v B)
    (terminal : ¬ ∃ y : Vec d, ip y y = q ∧ ∀ i, g q (P y) (P (v i)) = 0) :
    NoRankOne (beta B) := by
  intro u hr
  obtain ⟨w, hw, t, ht⟩ := rank_one_vector u hr
  obtain ⟨y, hy, r, he⟩ := normalize_projector h.qgt hw
  apply terminal
  refine ⟨y, hy, fun i => ?_⟩
  rw [he, ht, g_smul, g_smul, g_sum]
  have hz (j : Fin k) : g q (u j • B j) (P (v i)) = 0 := by
    rw [g_smul, g_comm, h.perp, mul_zero]
  simp only [hz, sum_const_zero, mul_zero]

theorem beta_bound (B : Fin k → Symm d) (hf : IsFlat (beta B)) (hr : NoRankOne (beta B)) :
    3 * finrank ℝ (LinearMap.range (beta B)) ≤ 2*k := by
  let K := LinearMap.ker (beta B)
  have hk : ∀ x ∈ Kᗮ, (∀ y ∈ Kᗮ, beta B x y = 0) → x = 0 := by
    intro x hx hz
    have hmem : x ∈ K := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro y
      obtain ⟨a,ha,b,hb,rfl⟩ := K.exists_add_mem_mem_orthogonal y
      rw [map_add, hz b hb, add_zero, beta_sym B x a, LinearMap.mem_ker.mp ha]
      rfl
    have hm : x ∈ K ⊓ Kᗮ := ⟨hmem,hx⟩
    rwa [K.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
  have hn : Nondeg (beta B) Kᗮ Kᗮ := by
    refine ⟨hk, ?_⟩
    intro y hy hz
    exact hk y hy fun x hx => (beta_sym B _ _).trans (hz x hx)
  have hh := pairingRank (beta_sym B) hf hr Kᗮ Kᗮ hn
  rw [pairRank_same] at hh
  have hb := (supportSpan (beta B) Kᗮ).finrank_le
  have he : finrank ℝ (Eucl k) = k := by simp [Eucl]
  have heq : finrank ℝ (LinearMap.range (beta B)) + finrank ℝ K = finrank ℝ (Eucl d) :=
    (beta B).finrank_range_add_finrank_ker
  have heq' := K.finrank_add_finrank_orthogonal
  omega

/-- Proposition 3.2. The two rank bounds for the actual residual matrix. -/
theorem Residual.obstruction {p : ℕ} (h : Residual (p:ℝ) v B) (hk : 0 < k)
    (terminal : ¬ ∃ y : Vec d, ip y y = (p:ℝ) ∧ ∀ i, g p (P y) (P (v i)) = 0) :
    Gerzon.Threshold.RankBounds (p*p) k (mat (R B)).rank := by
  constructor
  · simpa only [Fintype.card_fin] using h.lower (by simpa only [Fintype.card_fin] using hk)
  · exact (Nat.mul_le_mul_left 3 (rank_beta B)).trans
      (beta_bound B h.isFlat (h.noRankOne terminal))

end Gerzon.Geometry
end

/-! The first range of Theorem 1.1. Each set consists of projector matrices
of real vectors of squared norm q. Equal projectors represent the same line. -/
noncomputable section
open Finset Gerzon.Threshold
open scoped Classical
namespace Gerzon.Geometry
variable {d p k : ℕ} {S T : Finset (Symm d)} {q : ℝ}

def Completes (q : ℝ) (S T : Finset (Symm d)) : Prop :=
  S ⊆ T ∧ Lines q T ∧ T.card = (d+1).choose 2

lemma Lines.insert (h : Lines q S) (y : Vec d) (hy : ip y y = q)
    (hp : ∀ A ∈ S, g q (P y) A = 0) :
    P y ∉ S ∧ Lines q (Insert.insert (P y) S) := by
  have hn : P y ∉ S := fun hm => h.critical.bne ((h.diagonal hm).symm.trans (hp _ hm))
  refine ⟨hn,h.qgt,h.dim,?_,?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨y,hy,rfl⟩
    · exact h.repr _ ha
  · intro A ha C hc hne
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
    · exact (hne rfl).elim
    · exact hp _ hc
    · rw [g_comm]; exact hp _ ha
    · exact h.ortho _ ha _ hc hne

/-- Proposition 3.2, including integer rounding and the extra unit when 3 ∤ p. -/
theorem terminalDeficiency (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hk : 0 < k)
    (terminal : ¬ ∃ y : Vec d, ip y y = (p:ℝ) ∧ ∀ A ∈ S, g p (P y) A = 0) :
    (p*p+3)/2 + (if p%3 = 0 then 0 else 1) ≤ k := by
  obtain ⟨B,hb⟩ := h.critical.exists_residual (k := k) (by rwa [Fintype.card_coe])
  have hn : ¬ ∃ y : Vec d, ip y y = (p:ℝ) ∧ ∀ i, g p (P y) (P (h.vec i)) = 0 := by
    rintro ⟨y,hy,he⟩
    apply terminal
    refine ⟨y,hy,?_⟩
    intro A ha
    simpa only [h.proj] using he ⟨A,ha⟩
  exact integerObstruction hp hodd hk (hb.obstruction hk hn)

theorem firstAdd (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hk : 0 < k)
    (hs : k ≤ firstLimit p) :
    ∃ y : Vec d, ip y y = (p:ℝ) ∧ ∀ A ∈ S, g p (P y) A = 0 := by
  by_contra hn
  have hh := terminalDeficiency hp hodd h hc hk hn
  unfold firstLimit at hs
  omega

theorem firstExists (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : k ≤ firstLimit p) :
    ∃ T, Completes p S T := by
  induction k generalizing S with
  | zero => exact ⟨S, Subset.rfl, h, by simpa using hc⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := firstAdd hp hodd h hc (Nat.succ_pos k) hs
    obtain ⟨hn,hnew⟩ := h.insert y hy he
    obtain ⟨T,ht,hT,hcT⟩ := ih hnew (by rw [card_insert_of_not_mem hn]; omega) (by omega)
    exact ⟨T, Subset.trans (subset_insert _ _) ht, hT, hcT⟩

/-- Original Theorem 1.1 in its first range, valid here for all odd p ≥ 3. -/
theorem firstCompletion (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : k ≤ firstLimit p) :
    ∃! T, Completes p S T := by
  obtain ⟨T, hst,hT,ht⟩ := firstExists hp hodd h hc hs
  refine ⟨T, ⟨hst,hT,ht⟩, ?_⟩
  rintro U ⟨hsu,hU,hu⟩
  have hd : p*p = d+2 := by simpa only [sq] using (show p^2 = d+2 by exact_mod_cast h.dim)
  have hl := squareLower hp
  unfold firstLimit at hs
  exact smallUnique hU hT hu ht hsu hst (by split at hs <;> omega)

/-- Explicit specialization of the manuscript's piecewise L for p < 101. -/
theorem completionBelow101 (hp : 3 ≤ p) (hodd : p%2 = 1) (hsmall : p < 101)
    (h : Lines (p:ℝ) S) (hc : S.card + k = (d+1).choose 2)
    (hs : k ≤ limit p) : ∃! T, Completes p S T :=
  firstCompletion hp hodd h hc (by simpa [limit,hsmall] using hs)

end Gerzon.Geometry
end
