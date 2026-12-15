import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Concrete real matrix computations for §10. Vectors are functions Fin d → ℝ. -/

namespace Gerzon.Congruences.RealFrame

open Matrix

variable {d n : ℕ}

abbrev V (d : ℕ) := Fin d → ℝ
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Scaled Gram conditions, with v indexed by the original lines. -/
structure Frame (v : Fin n → V d) (q : ℝ) : Prop where
  hq : 3 ≤ q
  dim : (d : ℝ) = q ^ 2 - 2
  diag : ∀ i, v i ⬝ᵥ v i = q
  off : ∀ i j, i ≠ j → (v i ⬝ᵥ v j) ^ 2 = 1

noncomputable def proj (x : V d) : M d := vecMulVec x x

noncomputable def combine (v : Fin n → V d) (c : Fin n → ℝ) : M d :=
  ∑ i, c i • proj (v i)

noncomputable def frameOp (v : Fin n → V d) : M d :=
  combine v (fun _ => 1)

lemma tr_outer (x y : V d) : trace (vecMulVec x y) = x ⬝ᵥ y := by
  simp only [trace, diag_apply, vecMulVec_apply, dotProduct]

lemma tr_outer_mul (x y : V d) (B : M d) :
    trace (vecMulVec x y * B) = y ⬝ᵥ (B *ᵥ x) := by
  simp only [trace, diag_apply, mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma outer_mul_vec (x y z : V d) : vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma tr_outer_pair (x y z w : V d) :
    trace (vecMulVec x y * vecMulVec z w) = (w ⬝ᵥ x) * (y ⬝ᵥ z) := by
  rw [tr_outer_mul, outer_mul_vec, dotProduct_smul, smul_eq_mul]

lemma tr_nonneg {B : M d} (hs : Bᵀ = B) : 0 ≤ trace (B * B) := by
  simp only [trace, diag_apply, mul_apply]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have h : B j i = B i j := congrArg (fun A => A i j) hs
  rw [h]
  exact mul_self_nonneg _

lemma symmetric_proj (x : V d) : (proj x)ᵀ = proj x := by
  ext i j; simp [proj, vecMulVec_apply, mul_comm]

lemma symmetric_combine (v : Fin n → V d) (c : Fin n → ℝ) :
    (combine v c)ᵀ = combine v c := by
  simp only [combine, transpose_sum, transpose_smul, symmetric_proj]

lemma tr_combine_mul (v : Fin n → V d) (c : Fin n → ℝ) (B : M d) :
    trace (combine v c * B) = ∑ i, c i * (v i ⬝ᵥ (B *ᵥ v i)) := by
  simp only [combine, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    proj, tr_outer_mul]

variable {v : Fin n → V d} {q : ℝ}

lemma tr_combine (h : Frame v q) (c : Fin n → ℝ) :
    trace (combine v c) = q * ∑ i, c i := by
  simp only [combine, trace_sum, trace_smul, smul_eq_mul, proj, tr_outer, h.diag,
    ← Finset.sum_mul, mul_comm q]

lemma tr_proj_combine (h : Frame v q) (c : Fin n → ℝ) (i : Fin n) :
    trace (proj (v i) * combine v c) = (q ^ 2 - 1) * c i + ∑ j, c j := by
  have hp (j : Fin n) : trace (proj (v i) * proj (v j)) =
      (if i = j then q ^ 2 - 1 else 0) + 1 := by
    rw [proj, proj, tr_outer_pair, dotProduct_comm (v j), ← sq]
    by_cases hij : i = j
    · subst j; simp [h.diag]
    · simp [hij, h.off i j hij]
  simp only [combine, Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, hp, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib]
  simp [mul_comm]

lemma tr_combine_sq (h : Frame v q) (c : Fin n → ℝ) :
    trace (combine v c * combine v c) =
      (q ^ 2 - 1) * (∑ i, c i ^ 2) + (∑ i, c i) ^ 2 := by
  calc
    _ = ∑ i, c i * trace (proj (v i) * combine v c) := by
      conv => lhs; arg 1; lhs; unfold combine
      simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
    _ = _ := by
      simp only [tr_proj_combine h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · ring

/-- §10.1. Fourth moment estimate, proved by completing the square
with the symmetric matrix bB − Σ cᵢPᵢ + (Σ cᵢ/q) I. -/
theorem fourth_moment (h : Frame v q) (B : M d) (hs : Bᵀ = B) :
    (∑ i, (v i ⬝ᵥ (B *ᵥ v i)) ^ 2) ≤
      (q ^ 2 - 1) * trace (B * B) + (q ^ 2 - 1) / 2 * (trace B) ^ 2 := by
  let c : Fin n → ℝ := fun i => v i ⬝ᵥ (B *ᵥ v i)
  let b := q ^ 2 - 1
  let p := (∑ i, c i) / q
  have hq := h.hq
  have hb : 0 < b := by unfold b; nlinarith
  have hp : (∑ i, c i) = q * p := by unfold p; field_simp
  have hcross : trace (combine v c * B) = ∑ i, c i ^ 2 := by
    rw [tr_combine_mul]; simp only [sq, c]
  have hpos := tr_nonneg (B := b • B - combine v c + p • (1 : M d))
    (by simp only [transpose_add, transpose_sub, transpose_smul, transpose_one,
                   hs, symmetric_combine])
  simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
     Matrix.mul_one, Matrix.one_mul, trace_add, trace_sub, trace_smul, trace_one,
     smul_eq_mul, Fintype.card_fin, trace_mul_comm B (combine v c), hcross,
     tr_combine h, tr_combine_sq h, hp, h.dim] at hpos
  change (∑ i, c i ^ 2) ≤ b * trace (B * B) + b / 2 * (trace B) ^ 2
  apply le_of_mul_le_mul_left _ hb
  unfold b at *
  linarith only [hpos, sq_nonneg (p - (q ^ 2 - 1) / 2 * trace B)]

lemma positive_b (h : Frame v q) : 0 < q ^ 2 - 1 := by nlinarith [h.hq]

theorem dual_fourth_moment (h : Frame v q) (w : V d) :
    (∑ i, (v i ⬝ᵥ w) ^ 4) ≤ 3 / 2 * (q ^ 2 - 1) * (w ⬝ᵥ w) ^ 2 := by
  have ht := fourth_moment h (proj w) (symmetric_proj w)
  simp only [proj, tr_outer, tr_outer_pair, outer_mul_vec, dotProduct_smul, smul_eq_mul] at ht
  have hcon (i : Fin n) : ((w ⬝ᵥ v i) * (v i ⬝ᵥ w)) ^ 2 = (v i ⬝ᵥ w) ^ 4 := by
    rw [dotProduct_comm w]; ring
  simp only [hcon] at ht
  linarith only [ht]

/-- §10.1, the upper frame bound, with no spectral hypotheses. -/
theorem frame_estimate (h : Frame v q) (j : Fin n) (w : V d) :
    (∑ i, (v i ⬝ᵥ w) ^ 2) ≤ q * (q ^ 2 - 1) / 2 * (w ⬝ᵥ w) := by
  let B : M d := vecMulVec (v j) w + vecMulVec w (v j)
  have hsym : Bᵀ = B := by
    ext i k; simp [B, vecMulVec_apply]; ring
  have hm := fourth_moment h B hsym
  have ht : trace B = 2 * (v j ⬝ᵥ w) := by
    rw [show B = _ from rfl, trace_add, tr_outer, tr_outer, dotProduct_comm w]; ring
  have ht2 : trace (B * B) = 2 * (v j ⬝ᵥ w) ^ 2 + 2 * q * (w ⬝ᵥ w) := by
    simp only [B, add_mul, mul_add, trace_add, tr_outer_pair,
      dotProduct_comm w (v j), h.diag]
    ring
  have hi (i : Fin n) : (v i ⬝ᵥ (B *ᵥ v i)) ^ 2 =
      4 * (v i ⬝ᵥ w) ^ 2 + (if j = i then 4 * (q ^ 2 - 1) * (v j ⬝ᵥ w) ^ 2 else 0) := by
    have hx : v i ⬝ᵥ (B *ᵥ v i) = 2 * (v j ⬝ᵥ v i) * (v i ⬝ᵥ w) := by
      simp only [B, add_mulVec, outer_mul_vec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_comm w (v i), dotProduct_comm (v i) (v j)]
      ring
    rw [hx, mul_pow, mul_pow]
    by_cases hij : j = i
    · subst i; simp only [h.diag, if_true]; ring
    · rw [h.off j i hij, if_neg hij]; ring
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ht, ht2] at hm
  linarith only [hm]

theorem frame_trace (h : Frame v q) : trace (frameOp v) = n * q := by
  simp [frameOp, tr_combine h, mul_comm]

theorem frame_trace_sq (h : Frame v q) :
    trace (frameOp v * frameOp v) = n * (n + (q ^ 2 - 1)) := by
  simp only [frameOp, tr_combine_sq h, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

theorem shifted_trace (h : Frame v q) (ℓ : ℝ) :
    trace ((frameOp v - ℓ • (1 : M d)) * (frameOp v - ℓ • (1 : M d))) =
      n * (n + (q ^ 2 - 1)) - 2 * ℓ * n * q + d * ℓ ^ 2 := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul, frame_trace h,
    frame_trace_sq h, trace_one, Fintype.card_fin]
  ring

/-- §10.1 and §10.2. The exact variance, including a shift by ℓ. -/
theorem shifted_variance (h : Frame v q) {k μ : ℝ}
    (hk : n + k = (d : ℝ) * (q ^ 2 - 1) / 2) (hμ : d * μ = n * q) (ℓ : ℝ) :
    (d : ℝ) * trace ((frameOp v - ℓ • (1 : M d)) * (frameOp v - ℓ • (1 : M d))) =
      2 * n * k + (d : ℝ) ^ 2 * (μ - ℓ) ^ 2 := by
  rw [shifted_trace h]
  have hsq := congrArg (fun x : ℝ => x ^ 2) hμ
  dsimp at hsq
  linarith only [hsq, congrArg (fun x : ℝ => x * (2 * n)) hk,
                congrArg (fun x : ℝ => x * (n : ℝ) ^ 2) h.dim,
                congrArg (fun x : ℝ => x * (2 * d * ℓ)) hμ]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame

open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

/-- §10.1. Hilbert–Schmidt estimate for XᵀBX. No symmetry is needed for B. -/
theorem frobenius (h : Frame v q) (j : Fin n) (B : M d) :
    (∑ k, ∑ i, (v i ⬝ᵥ (B *ᵥ v k)) ^ 2) ≤
      (q * (q ^ 2 - 1) / 2) ^ 2 * trace (B * Bᵀ) := by
  let a := q * (q ^ 2 - 1) / 2
  have ha : 0 ≤ a := by
    have := h.hq
    have := positive_b h
    unfold a; positivity
  have haux : (∑ k, (B *ᵥ v k) ⬝ᵥ (B *ᵥ v k)) ≤ a * trace (B * Bᵀ) := by
    simp only [trace, diag_apply, mul_apply, transpose_apply, mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    change (∑ k, (B i ⬝ᵥ v k) * (B i ⬝ᵥ v k)) ≤ a * (B i ⬝ᵥ B i)
    simp only [dotProduct_comm (B i), ← sq]
    exact frame_estimate h j (B i)
  calc
    _ ≤ ∑ k, a * ((B *ᵥ v k) ⬝ᵥ (B *ᵥ v k)) :=
      Finset.sum_le_sum fun k _ => frame_estimate h j _
    _ ≤ a * (a * trace (B * Bᵀ)) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left haux ha
    _ = _ := by unfold a; ring

/-- §10.1 support estimate. P can be any orthogonal projector of rank j
annihilating the specified vectors. Only its two trace identities are used. -/
theorem projected_support (h : Frame v q) (S : Finset (Fin n))
    (P : M d) (j : ℝ) (hj : 0 ≤ j) (hsym : Pᵀ = P)
    (ht : trace P = j) (ht2 : trace (P * P) = j)
    (hz : ∀ i ∈ S, v i ⬝ᵥ (P *ᵥ v i) = 0) :
    (S.card : ℝ) * (j + 2) ≤ (d - j) * (q ^ 2 - 1) := by
  let u := q ^ 2 / (j + 2)
  let B : M d := 1 - u • P
  have hsymB : Bᵀ = B := by simp [B, hsym]
  have htr : trace B = d - u * j := by simp [B, ht]
  have htr2 : trace (B * B) = d - 2 * u * j + u ^ 2 * j := by
    simp only [B, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, ht, ht2, trace_one,
      smul_eq_mul, Fintype.card_fin]
    ring
  have hquad (i : Fin n) (hi : i ∈ S) : v i ⬝ᵥ (B *ᵥ v i) = q := by
    have hx : (u • P) *ᵥ v i = u • (P *ᵥ v i) := by
      ext k
      change (u • P k) ⬝ᵥ v i = u • (P k ⬝ᵥ v i)
      exact smul_dotProduct _ _ _
    unfold B
    rw [sub_mulVec, one_mulVec, hx, dotProduct_sub, dotProduct_smul, hz i hi, h.diag]
    simp
  have hlower : (S.card : ℝ) * q ^ 2 ≤ ∑ i, (v i ⬝ᵥ (B *ᵥ v i)) ^ 2 := by
    calc
      _ = ∑ _i ∈ S, q ^ 2 := by simp
      _ = ∑ i ∈ S, (v i ⬝ᵥ (B *ᵥ v i)) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [hquad i hi]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hbound := hlower.trans (fourth_moment h B hsymB)
  rw [htr, htr2] at hbound
  have hj' : 0 < j + 2 := by linarith
  have heq : (q ^ 2 - 1) * (d - 2 * u * j + u ^ 2 * j) +
      (q ^ 2 - 1) / 2 * (d - u * j) ^ 2 = (d - j) * (q ^ 2 - 1) / (j + 2) * q ^ 2 := by
    rw [h.dim]
    unfold u; field_simp; ring
  rw [heq] at hbound
  have hq : 0 < q := by linarith [h.hq]
  exact (le_div_iff₀ hj').mp (le_of_mul_le_mul_right hbound (by positivity))

lemma dot_pos {x : V d} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

noncomputable def unitV (x : V d) : V d := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

lemma unit_norm {x : V d} (hx : x ≠ 0) : unitV x ⬝ᵥ unitV x = 1 := by
  have hp := dot_pos hx
  have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 := by positivity
  rw [unitV, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

lemma unit_orth {x y : V d} (hxy : x ⬝ᵥ y = 0) : x ⬝ᵥ unitV y = 0 := by
  rw [unitV, dotProduct_smul, hxy, smul_zero]

lemma eval_proj (x w : V d) : x ⬝ᵥ (proj w *ᵥ x) = (x ⬝ᵥ w) ^ 2 := by
  rw [proj, outer_mul_vec, dotProduct_smul, dotProduct_comm w, smul_eq_mul, sq]

theorem support_one (h : Frame v q) (S : Finset (Fin n))
    (w : V d) (hw : w ≠ 0) (hz : ∀ i ∈ S, v i ⬝ᵥ w = 0) :
    3 * (S.card : ℝ) ≤ (d - 1) * (q ^ 2 - 1) := by
  have ht : trace (proj (unitV w)) = 1 := by rw [proj, tr_outer, unit_norm hw]
  have ht2 : trace (proj (unitV w) * proj (unitV w)) = 1 := by
    rw [proj, tr_outer_pair, unit_norm hw, one_mul]
  have hh := projected_support h S _ 1 (by norm_num) (symmetric_proj _) ht ht2
    (fun i hi => by rw [eval_proj, unit_orth (hz i hi)]; norm_num)
  linarith only [hh]

theorem support_two (h : Frame v q) (S : Finset (Fin n))
    (w z r : V d) (hw : w ≠ 0) (hr : r ⬝ᵥ w = 0) (hrz : r ⬝ᵥ z ≠ 0)
    (hz : ∀ i ∈ S, v i ⬝ᵥ w = 0) (hz' : ∀ i ∈ S, v i ⬝ᵥ z = 0) :
    4 * (S.card : ℝ) ≤ (d - 2) * (q ^ 2 - 1) := by
  let u := unitV w
  let y := z - (u ⬝ᵥ z) • u
  have hu : u ⬝ᵥ u = 1 := unit_norm hw
  have hu0 : r ⬝ᵥ u = 0 := unit_orth hr
  have hy : y ≠ 0 := by
    intro h0
    have hh : r ⬝ᵥ y = r ⬝ᵥ z := by
      rw [show y = _ from rfl, dotProduct_sub, dotProduct_smul, hu0, smul_zero, sub_zero]
    rw [h0, dotProduct_zero] at hh
    exact hrz hh.symm
  have hv : unitV y ⬝ᵥ unitV y = 1 := unit_norm hy
  have huv : u ⬝ᵥ unitV y = 0 := by
    apply unit_orth
    unfold y
    rw [dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  let P := proj u + proj (unitV y)
  have hsym : Pᵀ = P := by simp only [P, transpose_add, symmetric_proj]
  have ht : trace P = 2 := by
    simp only [P, trace_add, proj, tr_outer, hu, hv]; norm_num
  have ht2 : trace (P * P) = 2 := by
    simp only [P, add_mul, mul_add, trace_add, proj, tr_outer_pair, hu, hv, huv]
    ring
  have hzero (i) (hi : i ∈ S) : v i ⬝ᵥ (P *ᵥ v i) = 0 := by
    have hx : v i ⬝ᵥ u = 0 := unit_orth (hz i hi)
    have hy' : v i ⬝ᵥ unitV y = 0 := by
      apply unit_orth
      unfold y
      rw [dotProduct_sub, dotProduct_smul, hz' i hi, hx, smul_zero, sub_zero]
    unfold P
    rw [add_mulVec, dotProduct_add, eval_proj, eval_proj, hx, hy']
    norm_num
  linarith only [projected_support h S _ 2 (by norm_num) hsym ht ht2 hzero]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame

/-- Scalar contradiction in §10.2, all variables before normalization.
L is d times the squared Frobenius norm of F - ℓI. -/
theorem scalar_contradiction {q d D n k m a μ ℓ L M : ℝ}
    (hq : 3 ≤ q) (hd : d = q ^ 2 - 2)
    (hD : D = d * (q ^ 2 - 1) / 2) (ha : a = q * (q ^ 2 - 1) / 2)
    (hn : n + k = D) (hk : 0 < k) (hx : 24 * k < D)
    (hm : (q ^ 2 - 1) / 2 ≤ m) (hμ : d * μ = n * q)
    (hL : L = 2 * n * k + d ^ 2 * (μ - ℓ) ^ 2)
    (hcount : d * (m ^ 2 * (M * (n - 2 * D / 3))) < a ^ 2 * L)
    (hoff : d * (n * (n - 1) * (μ - ℓ) ^ 2) ≤ a ^ 2 * (2 * n * k))
    (hdiag : (M = n) ∨ (q * ℓ = n + (q ^ 2 - 1) ∧ n - M < D / 2)) : False := by
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  have hd7 : 7 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hD28 : 28 ≤ D := by
    have htmp := mul_le_mul hd7 (show 8 ≤ q ^ 2 - 1 by linarith) (by norm_num) hd0.le
    linarith
  have hD0 : 0 < D := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hnk : 0 < n * k := by positivity
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hratio : 7 * q ^ 2 ≤ 9 * d := by linarith
  have ha1 : 7 * a ^ 2 ≤ 9 * d * m ^ 2 := by
    have ht := mul_le_mul hratio (pow_le_pow_left₀ (show 0 ≤ (q ^ 2 - 1) / 2 by linarith) hm 2)
      (sq_nonneg _) (by positivity)
    rw [ha]; linarith only [ht]
  have hlow : 7 * (M * (n - 2 * D / 3)) < 9 * L := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d * m ^ 2 by positivity)
    linarith only [hcount, mul_le_mul_of_nonneg_right ha1 hL0]
  rcases hdiag with hMn | ⟨hzero, hM⟩
  · have hratio' : 7 * (d * a ^ 2) ≤ 9 * D ^ 2 := by
      rw [ha, hD]
      linarith only [mul_le_mul_of_nonneg_right hratio
        (show 0 ≤ d * (q ^ 2 - 1) ^ 2 by positivity)]
    have hn1 : 6 * D ^ 2 ≤ 7 * n * (n - 1) := by
      have hv : 23 / 24 * D ≤ n := by linarith
      have hw : (23 / 24 - 1 / 28) * D ≤ n - 1 := by linarith
      linarith only [mul_le_mul hv hw (by positivity) hn0.le, sq_nonneg D]
    have hcoeff : 2 * (d * a ^ 2) ≤ 3 * n * (n - 1) := by linarith
    have hdelta : d ^ 2 * (μ - ℓ) ^ 2 ≤ 3 * n * k := by
      apply le_of_mul_le_mul_left _ (show 0 < n * (n - 1) by
        have : 0 < n - 1 := by linarith
        positivity)
      linarith only [mul_le_mul_of_nonneg_left hoff hd0.le,
        mul_le_mul_of_nonneg_right hcoeff hnk.le]
    rw [hMn] at hlow
    linarith only [hlow, hL, hdelta, mul_lt_mul_of_pos_left hx hn0,
      congrArg (fun y : ℝ => y * n) hn, hnk]
  · have hΔ : d * (μ - ℓ) * q = -2 * k := by
      linarith only [congrArg (fun y : ℝ => y * q) hμ, congrArg (fun y : ℝ => y * d) hzero,
        congrArg (fun y : ℝ => y * n) hd, hn, hD]
    have hdelta : d ^ 2 * (μ - ℓ) ^ 2 ≤ 2 * k ^ 2 := by
      linarith only [congrArg (fun y : ℝ => y ^ 2) hΔ,
        mul_le_mul_of_nonneg_right hq2 (show 0 ≤ d ^ 2 * (μ - ℓ) ^ 2 by positivity),
        sq_nonneg k]
    have hupper : L ≤ 2 * k * D := by
      linarith only [hL, hdelta, congrArg (fun y : ℝ => y * k) hn]
    have hM' : 11 / 24 * D ≤ M := by linarith
    have hN' : 7 / 24 * D ≤ n - 2 * D / 3 := by linarith
    linarith only [mul_le_mul hM' hN' (by positivity) (by linarith), hlow, hupper,
      mul_lt_mul_of_pos_right hx hD0, sq_nonneg D]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame

open Matrix

variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

noncomputable def shiftF (v : Fin n → V d) (ℓ : ℝ) : M d :=
  frameOp v - ℓ • (1 : M d)

lemma shift_symm (v : Fin n → V d) (ℓ : ℝ) :
    (shiftF v ℓ)ᵀ = shiftF v ℓ := by
  simp only [shiftF, frameOp, transpose_sub, transpose_smul, transpose_one, symmetric_combine]

lemma dot_swap (x y : V d) (B : M d) (hs : Bᵀ = B) : x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

lemma shift_eval (x y : V d) (v : Fin n → V d) (ℓ : ℝ) :
    x ⬝ᵥ (shiftF v ℓ *ᵥ y) =
      (∑ r, (x ⬝ᵥ v r) * (v r ⬝ᵥ y)) - ℓ * (x ⬝ᵥ y) := by
  rw [← tr_outer_mul y, shiftF, mul_sub, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_smul, smul_eq_mul, tr_outer, dotProduct_comm y]
  congr 1
  simp only [frameOp, combine, Finset.mul_sum, trace_sum, one_smul, proj, tr_outer_pair,
    dotProduct_comm y, mul_comm (x ⬝ᵥ _)]

lemma diagonal_eval (h : Frame v q) (ℓ : ℝ) (i : Fin n) :
    v i ⬝ᵥ (shiftF v ℓ *ᵥ v i) = n + (q ^ 2 - 1) - q * ℓ := by
  rw [← tr_outer_mul, shiftF, mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub,
    trace_smul, smul_eq_mul, tr_outer, h.diag]
  change trace (proj (v i) * combine v (fun _ => 1)) - ℓ * q = _
  rw [tr_proj_combine h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Entrywise congruence G² ≡ zG (mod m). All entries of G are integral
whenever q is integral and the frame conditions hold. -/
def scalarCongruence (v : Fin n → V d) (m z : ℝ) : Prop :=
  ∀ i j, ∃ t : ℤ,
    (∑ r, (v i ⬝ᵥ v r) * (v r ⬝ᵥ v j)) - z * (v i ⬝ᵥ v j) = m * t

lemma nearest_progression (m z μ : ℝ) (hm : 0 < m) :
    ∃ k : ℤ, ∀ j : ℤ, |μ - (z + m * k)| ≤ |μ - (z + m * j)| := by
  let x := (μ - z) / m
  refine ⟨round x, fun j => ?_⟩
  have he (t : ℤ) : |μ - (z + m * t)| = m * |x - t| := by
    rw [← abs_of_pos hm, ← abs_mul]
    congr 1
    unfold x
    rw [abs_of_pos hm]
    field_simp
    ring
  rw [he, he]
  exact mul_le_mul_of_nonneg_left (round_le x j) hm.le

lemma congruence_shift (h : Frame v q) {Q : ℤ} (hQ : q = (Q : ℝ))
    {m z : ℝ} (hc : scalarCongruence v m z) (k : ℤ) (i j : Fin n) :
    ∃ t : ℤ, v i ⬝ᵥ (shiftF v (z + m * k) *ᵥ v j) = m * t := by
  have hgi : ∃ g : ℤ, v i ⬝ᵥ v j = (g : ℝ) := by
    by_cases hij : i = j
    · subst j; exact ⟨Q, (h.diag i).trans hQ⟩
    rcases sq_eq_one_iff.mp (h.off i j hij) with he | he
    · exact ⟨1, by simpa using he⟩
    · exact ⟨-1, by simpa using he⟩
  obtain ⟨g, hg⟩ := hgi
  obtain ⟨t, ht⟩ := hc i j
  refine ⟨t - k * g, ?_⟩
  rw [shift_eval, hg]
  rw [hg] at ht
  push_cast
  linarith only [ht]

lemma nearest_offdiag (h : Frame v q) {m z μ : ℝ} (hc : scalarCongruence v m z)
    (k : ℤ) (hnear : ∀ j : ℤ, |μ - (z + m * k)| ≤ |μ - (z + m * j)|) :
    n * ((n : ℝ) - 1) * (μ - (z + m * k)) ^ 2 ≤
      ∑ j, ∑ i, (v i ⬝ᵥ (shiftF v μ *ᵥ v j)) ^ 2 := by
  let r := (μ - (z + m * k)) ^ 2
  have hentry (i j : Fin n) (hij : i ≠ j) :
      r ≤ (v i ⬝ᵥ (shiftF v μ *ᵥ v j)) ^ 2 := by
    obtain ⟨t, ht⟩ := hc i j
    rw [shift_eval]
    unfold r
    rcases sq_eq_one_iff.mp (h.off i j hij) with hg | hg
    · rw [hg] at ht ⊢
      rw [show (∑ u, (v i ⬝ᵥ v u) * (v u ⬝ᵥ v j)) - μ * 1 =
        -(μ - (z + m * t)) by linarith only [ht], neg_sq]
      exact sq_le_sq.mpr (hnear t)
    · rw [hg] at ht ⊢
      rw [show (∑ u, (v i ⬝ᵥ v u) * (v u ⬝ᵥ v j)) - μ * -1 =
        μ - (z + m * ((-t : ℤ) : ℝ)) by push_cast; linarith only [ht]]
      exact sq_le_sq.mpr (hnear (-t))
  calc
    _ = ∑ j : Fin n, ∑ i : Fin n, (r - if j = i then r else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => ?_))
      by_cases hij : j = i
      · rw [if_pos hij, sub_self]; exact sq_nonneg _
      · rw [if_neg hij, sub_zero]; exact hentry i j (Ne.symm hij)

lemma support_strict (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (S : Finset (Fin n)) (w : V d) (hw : w ≠ 0) (hz : ∀ i ∈ S, v i ⬝ᵥ w = 0) :
    (S.card : ℝ) < 2 * D / 3 := by
  linarith only [support_one h S w hw hz, positive_b h, hD]

lemma witnesses (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) (w : V d) (hw : w ≠ 0) : ∃ i, v i ⬝ᵥ w ≠ 0 := by
  by_contra! hz
  have hh := support_strict h hD Finset.univ w hw (fun i _ => hz i)
  rw [Finset.card_univ, Fintype.card_fin] at hh
  linarith

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame

open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma multiple_sq {m x : ℝ} (hx : x ≠ 0) (hmul : ∃ t : ℤ, x = m * t) :
    m ^ 2 ≤ x ^ 2 := by
  obtain ⟨t, rfl⟩ := hmul
  have ht : t ≠ 0 := by intro ht; simp [ht] at hx
  have ht' : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have : 1 ≤ t ^ 2 := by
      rcases (lt_or_gt_of_ne ht) with h | h <;> nlinarith
    exact_mod_cast this
  rw [mul_pow]; exact le_mul_of_one_le_right (sq_nonneg _) ht'

lemma lower_column (h : Frame v q) {D m : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hm : 0 < m) (w : V d) (hw : w ≠ 0)
    (hint : ∀ i, ∃ t : ℤ, v i ⬝ᵥ w = m * t) :
    m ^ 2 * (n - 2 * D / 3) < ∑ i, (v i ⬝ᵥ w) ^ 2 := by
  classical
  let S := Finset.univ.filter (fun i => v i ⬝ᵥ w = 0)
  have hS := support_strict h hD S w hw (fun i hi => (Finset.mem_filter.mp hi).2)
  calc
    _ < m ^ 2 * (n - (S.card : ℝ)) := by
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ∑ i : Fin n, (m ^ 2 - if v i ⬝ᵥ w = 0 then m ^ 2 else 0) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      simp only [S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      split
      · rw [sub_self]; exact sq_nonneg _
      · rw [sub_zero]; exact multiple_sq (by assumption) (hint i)

lemma active_column (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) (B : M d) (ht : 0 < trace (B * B)) :
    ∃ j, B *ᵥ v j ≠ 0 := by
  by_contra! hz
  have hB : B = 0 := by
    ext i k
    have hr : B i = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := witnesses h hD hn (B i) hne
      rw [dotProduct_comm] at hj
      exact hj (congrFun (hz j) i)
    exact congrFun hr k
  simp [hB] at ht

lemma entry_count (h : Frame v q) {D m ℓ : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) (hm : 0 < m)
    (hint : ∀ i j, ∃ t : ℤ, v i ⬝ᵥ (shiftF v ℓ *ᵥ v j) = m * t)
    (ht : 0 < trace (shiftF v ℓ * shiftF v ℓ)) :
    ∃ M' : ℝ, (m ^ 2 * (M' * (n - 2 * D / 3)) <
      (q * (q ^ 2 - 1) / 2) ^ 2 * trace (shiftF v ℓ * shiftF v ℓ)) ∧
      ((M' = n) ∨ (q * ℓ = n + (q ^ 2 - 1) ∧ n - M' < D / 2)) := by
  classical
  let B := shiftF v ℓ
  let S := Finset.univ.filter (fun i => B *ᵥ v i = 0)
  obtain ⟨j, hj⟩ := active_column h hD hn B ht
  have hsym : Bᵀ = B := shift_symm _ _
  refine ⟨n - (S.card : ℝ), ?_, ?_⟩
  · let c := m ^ 2 * (n - 2 * D / 3)
    have hc (k : Fin n) (hk : B *ᵥ v k ≠ 0) :
        c < ∑ i, (v i ⬝ᵥ (B *ᵥ v k)) ^ 2 :=
      lower_column h hD hm _ hk (fun i => hint i k)
    calc
      _ = ∑ k : Fin n, (c - if B *ᵥ v k = 0 then c else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp only [S, c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ < ∑ k, ∑ i, (v i ⬝ᵥ (B *ᵥ v k)) ^ 2 := by
        apply Finset.sum_lt_sum
        · intro k _
          split
          · rw [sub_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          · rw [sub_zero]; exact (hc k (by assumption)).le
        · refine ⟨j, Finset.mem_univ _, ?_⟩
          rw [if_neg hj, sub_zero]
          exact hc j hj
      _ ≤ _ := by
        have hf := frobenius h j B
        rw [hsym] at hf; exact hf
  · by_cases hz : q * ℓ = n + (q ^ 2 - 1)
    · right; refine ⟨hz, ?_⟩
      obtain ⟨i, hi⟩ := witnesses h hD hn _ hj
      have hzero (k : Fin n) (hk : k ∈ S) (r : Fin n) : v k ⬝ᵥ (B *ᵥ v r) = 0 := by
        have hk' : B *ᵥ v k = 0 := (Finset.mem_filter.mp hk).2
        rw [dot_swap _ _ B hsym, hk', dotProduct_zero]
      have hii : v j ⬝ᵥ (B *ᵥ v j) = 0 := by
        rw [diagonal_eval h, hz, sub_self]
      have hij : v j ⬝ᵥ (B *ᵥ v i) ≠ 0 := by
        rw [dot_swap _ _ B hsym]; exact hi
      have hs := support_two h S _ _ _ hj hii hij
        (fun k hk => hzero k hk j) (fun k hk => hzero k hk i)
      linarith only [hs, hD, positive_b h]
    · left
      have hS : S = ∅ := by
        apply Finset.eq_empty_of_forall_not_mem
        intro i hi
        have hzero : B *ᵥ v i = 0 := (Finset.mem_filter.mp hi).2
        have he := diagonal_eval h ℓ i
        rw [hzero, dotProduct_zero] at he
        exact hz (by linarith)
      simp [hS]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

theorem absolute_bound (h : Frame v q) :
    (n : ℝ) ≤ d * (q ^ 2 - 1) / 2 := by
  have hm := fourth_moment h (1 : M d) transpose_one
  simp only [one_mulVec, h.diag, Matrix.one_mul, trace_one, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
  have hq : 0 < q := by linarith [h.hq]
  apply le_of_mul_le_mul_right _ (show 0 < q ^ 2 by positivity)
  rw [h.dim] at hm ⊢
  linarith only [hm]

/-- The first assertion of Theorem 10.1, proved directly for all finite real
families with the given scaled Gram conditions. In fact oddness is unnecessary
for this assertion. The modulus and scalar may even be real. -/
theorem scalar_congruence_gap (h : Frame v q) {Q : ℤ} (hQ : q = (Q : ℝ))
    {m z D : ℝ} (hm : (q ^ 2 - 1) / 2 ≤ m) (hc : scalarCongruence v m z)
    (hD : D = d * (q ^ 2 - 1) / 2) :
    (n : ℝ) = D ∨ (n : ℝ) ≤ 23 / 24 * D := by
  by_cases heq : (n : ℝ) = D
  · exact Or.inl heq
  right
  by_contra! hlarge
  let k := D - n
  have hk : 0 < k := sub_pos.mpr (lt_of_le_of_ne ((absolute_bound h).trans hD.ge) heq)
  have hx : 24 * k < D := by unfold k; linarith
  have hn : (n : ℝ) + k = D := by unfold k; ring
  have hD0 : 0 < D := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hsp : 2 * D / 3 < (n : ℝ) := by linarith
  have hm0 : 0 < m := by linarith [positive_b h]
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim, h.hq]
  let μ := (n : ℝ) * q / d
  have hμ : d * μ = n * q := by unfold μ; field_simp
  obtain ⟨u, hu⟩ := nearest_progression m z μ hm0
  let ℓ := z + m * u
  let a := q * (q ^ 2 - 1) / 2
  have hv (r : ℝ) : (d : ℝ) * trace (shiftF v r * shiftF v r) =
      2 * n * k + (d : ℝ) ^ 2 * (μ - r) ^ 2 :=
    shifted_variance h (hn.trans hD) hμ r
  have ht : 0 < trace (shiftF v ℓ * shiftF v ℓ) := by
    apply pos_of_mul_pos_right _ hd0.le
    rw [hv]; positivity
  obtain ⟨M', hcount, hdiag⟩ := entry_count h hD hsp hm0 (congruence_shift h hQ hc u) ht
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  have hf := frobenius h j (shiftF v μ)
  rw [shift_symm] at hf
  have hoff : (d : ℝ) * (n * ((n : ℝ) - 1) * (μ - ℓ) ^ 2) ≤ a ^ 2 * (2 * n * k) := by
    have h0 := hv μ
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h0
    rw [← h0, mul_left_comm (a ^ 2) (d : ℝ) (trace _)]
    exact mul_le_mul_of_nonneg_left ((nearest_offdiag h hc u hu).trans hf) hd0.le
  have hcount' := mul_lt_mul_of_pos_left hcount hd0
  rw [mul_left_comm (d : ℝ) (_ ^ 2) (trace _)] at hcount'
  exact scalar_contradiction h.hq h.dim hD rfl hn hk hx hm hμ (hv ℓ)
    hcount' hoff hdiag

/-- The second assertion of Theorem 10.1. At equality a single diagonal
entry of G² would imply that q² is even. -/
theorem zero_congruence_gap (h : Frame v q) {Q : ℤ} (hQ : q = (Q : ℝ))
    (hodd : Q % 2 = 1) (hc : scalarCongruence v (q ^ 2 - 1) 0)
    {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2) :
    (n : ℝ) ≤ 23 / 24 * D := by
  have hb := positive_b h
  rcases scalar_congruence_gap h hQ (by linarith : (q ^ 2 - 1) / 2 ≤ q ^ 2 - 1) hc hD
    with heq | hgap
  · have hd0 : 0 < (d : ℝ) := by nlinarith [h.hq, h.dim]
    have hn0 : 0 < (n : ℝ) := by rw [heq, hD]; positivity
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
    obtain ⟨t, ht⟩ := hc i i
    have he := diagonal_eval h 0 i
    rw [shift_eval, ht] at he
    have htwo : q ^ 2 = 2 * t := by
      apply mul_right_cancel₀ hb.ne'
      rw [heq, hD, h.dim] at he
      linarith only [he]
    rw [hQ] at htwo
    have hz : Q ^ 2 = 2 * t := by exact_mod_cast htwo
    have heven : (Q ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hodd]; decide
    omega
  · exact hgap

end Gerzon.Congruences.RealFrame
