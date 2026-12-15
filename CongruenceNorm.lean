import CongruencesReal



namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma gram_form (v : Fin n → V d) (w : V d) :
    w ⬝ᵥ (frameOp v *ᵥ w) = ∑ i, (v i ⬝ᵥ w) ^ 2 := by
  rw [← tr_outer_mul, trace_mul_comm, frameOp, tr_combine_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul, outer_mul_vec, dotProduct_smul, smul_eq_mul, dotProduct_comm w, sq]

/-- A Rayleigh quotient estimate obtained directly by completing the square. -/
lemma lower_rayleigh {R : M d} (hs : Rᵀ = R) {δ : ℝ}
    (hδ : 0 ≤ δ) (ht : trace (R * R) ≤ δ ^ 2) {w : V d} (hw : w ≠ 0) :
    -(δ * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (R *ᵥ w) := by
  let t := w ⬝ᵥ w
  let p := w ⬝ᵥ (R *ᵥ w)
  have ht0 : 0 < t := dot_pos hw
  have hx := tr_nonneg (B := t ^ 2 • R - p • proj w)
    (by simp only [transpose_sub, transpose_smul, hs, symmetric_proj])
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, trace_mul_comm R (proj w), proj, tr_outer_pair, tr_outer_mul] at hx
  rw [trace_mul_comm R (vecMulVec w w), tr_outer_mul, outer_mul_vec, dotProduct_smul, smul_eq_mul] at hx
  have ht' : p ^ 2 ≤ δ ^ 2 * t ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
    change 0 ≤ t ^ 2 * (t ^ 2 * trace (R * R)) - t ^ 2 * (p * p) -
      (p * (t ^ 2 * p) - p * (p * (t * t))) at hx
    linarith only [hx, mul_le_mul_of_nonneg_left ht (sq_nonneg (t ^ 2))]
  have hδt : 0 ≤ δ * t := by positivity
  rw [← mul_pow] at ht'
  exact (abs_le.mp (by simpa [abs_of_nonneg hδt] using sq_le_sq.mp ht')).1

/-- A finite quantitative version of the dual-vector bound in Lemma 10.3.
δ can be chosen as sqrt(2nk/d), and μ = nq/d. -/
theorem dual_minimum (h : Frame v q) {k μ δ : ℝ}
    (hk : n + k = (d : ℝ) * (q ^ 2 - 1) / 2) (hμ : d * μ = n * q)
    (hδ : 0 ≤ δ) (hδ2 : 2 * n * k ≤ d * δ ^ 2)
    (w : V d) (hw : w ≠ 0) (hint : ∀ i, ∃ z : ℤ, v i ⬝ᵥ w = z) :
    μ - δ ≤ 3 / 2 * (q ^ 2 - 1) * (w ⬝ᵥ w) := by
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim, h.hq]
  have hv := shifted_variance h hk hμ μ
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hv
  have hr := lower_rayleigh (shift_symm v μ) hδ
    (le_of_mul_le_mul_left (hv.trans_le hδ2) hd0) hw
  have hsmul : (μ • (1 : M d)) *ᵥ w = μ • w := by
    have hs : (μ • (1 : M d)) *ᵥ w = μ • ((1 : M d) *ᵥ w) := by
      ext i; exact smul_dotProduct μ ((1 : M d) i) w
    rw [hs, one_mulVec]
  rw [shiftF, sub_mulVec, hsmul, dotProduct_sub, dotProduct_smul, smul_eq_mul, gram_form] at hr
  have h24 : (∑ i, (v i ⬝ᵥ w) ^ 2) ≤ ∑ i, (v i ⬝ᵥ w) ^ 4 := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨z, hz⟩ := hint i
    rw [hz]
    by_cases he : z = 0
    · simp [he]
    have hm := multiple_sq (m := 1) (x := (z : ℝ)) (by exact_mod_cast he) ⟨z, by simp⟩
    nlinarith [sq_nonneg ((z : ℝ) ^ 2 - 1)]
  apply le_of_mul_le_mul_right _ (dot_pos hw)
  linarith only [h24, hr, dual_fourth_moment h w]

end Gerzon.Congruences.RealFrame


namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma sign_imbalance (h : Frame v q) (j : Fin n) {a : ℝ}
    (ha : a = q * (q ^ 2 - 1) / 2) :
    0 ≤ (∑ l, ∑ i, v i ⬝ᵥ v l) ∧ (∑ l, ∑ i, v i ⬝ᵥ v l) ≤ (n : ℝ) * a := by
  let w : V d := ∑ i, v i
  have hsum (x : V d) : (∑ i, v i ⬝ᵥ x) = w ⬝ᵥ x := by
    simp only [dotProduct, w, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hsum' : (∑ l, ∑ i, v i ⬝ᵥ v l) = ∑ i, v i ⬝ᵥ w := by
    simp only [hsum]
    have : (∑ l, w ⬝ᵥ v l) = (∑ l, v l ⬝ᵥ w) :=
      Finset.sum_congr rfl fun _ _ => dotProduct_comm _ _
    rw [this, hsum]
  rw [hsum']
  constructor
  · rw [hsum]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hp : 0 < a := by
    have hq := h.hq
    have hb := positive_b h
    rw [ha]; positivity
  have hu := frame_estimate h j w
  rw [← ha, ← hsum] at hu
  have hl : 0 ≤ ∑ i, ((v i ⬝ᵥ w) ^ 2 - 2 * a * (v i ⬝ᵥ w) + a ^ 2) := by
    exact Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (v i ⬝ᵥ w - a)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu, hl]

/-- Numerical estimates needed in §10.3, valid uniformly for q ≥ 11. -/
lemma large_parameters (h : Frame v q) {a D : ℝ}
    (hq : 11 ≤ q) (hD : D = d * (q ^ 2 - 1) / 2)
    (ha : a = q * (q ^ 2 - 1) / 2) (hn : 63 * D ≤ 64 * n) :
    7000 < (n : ℝ) ∧ 1 + q ≤ a ∧ 10 * a < n := by
  have hd : 119 ≤ (d : ℝ) := by nlinarith [h.dim]
  have hb : 120 ≤ q ^ 2 - 1 := by nlinarith
  have hD' : 7140 ≤ D := by nlinarith [mul_le_mul hd hb (by norm_num) (by positivity)]
  have hq' : 640 * q < 63 * d := by
    nlinarith [h.dim, mul_nonneg (show 0 ≤ q - 11 by linarith) (show 0 ≤ q by linarith)]
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ q by linarith)]
  · linarith only [mul_lt_mul_of_pos_right hq' (positive_b h), ha, hD, hn]

lemma energy (h : Frame v q) (j : Fin n) {k μ m : ℝ}
    (hq : 11 ≤ q) (hD : n + k = (d : ℝ) * (q ^ 2 - 1) / 2)
    (hk : 0 ≤ k) (hn : 63 * k ≤ n) (hn0 : 0 < (n : ℝ))
    (hμ : d * μ = n * q) (hm : (q ^ 2 - 1) / 2 ≤ m) :
    30 * (∑ l, ∑ i, (v i ⬝ᵥ (shiftF v μ *ᵥ v l)) ^ 2) < (n : ℝ) ^ 2 * m ^ 2 := by
  have hm0 : 0 < m := by linarith [positive_b h]
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
  have hf := frobenius h j (shiftF v μ)
  rw [shift_symm] at hf
  have hv : d * trace (shiftF v μ * shiftF v μ) = 2 * n * k := by
    have he := shifted_variance h hD hμ μ
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
    exact he
  have hc : 60 * (q * (q ^ 2 - 1) / 2) ^ 2 < 63 * d * m ^ 2 := by
    have ht : 60 * q ^ 2 < 63 * (d : ℝ) := by nlinarith [h.dim]
    have hpow := pow_le_pow_left₀ (show 0 ≤ (q ^ 2 - 1) / 2 by linarith [positive_b h]) hm 2
    linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 60 * q ^ 2 by positivity),
      mul_lt_mul_of_pos_right ht (show 0 < m ^ 2 by positivity)]
  have hsq := mul_lt_mul_of_pos_right hc (show 0 < (n : ℝ) ^ 2 by positivity)
  apply lt_of_mul_lt_mul_left _ hd0.le
  linarith only [mul_le_mul_of_nonneg_left hf hd0.le, hsq,
    congrArg (fun x : ℝ => x * (q * (q ^ 2 - 1) / 2) ^ 2) hv,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ (n : ℝ) * (q * (q ^ 2 - 1) / 2) ^ 2 by positivity)]

/-- Each off-diagonal sign has a representative of small centered error. -/
lemma small_sign (h : Frame v q) (j : Fin n) {a m σ : ℝ}
    (ha : a = q * (q ^ 2 - 1) / 2) (hqa : 1 + q ≤ a) (ha' : 10 * a < n)
    (hm : 0 < m) (hσ : σ = 1 ∨ σ = -1) (H : Fin n → Fin n → ℝ)
    (he : 30 * (∑ l, ∑ i, H i l ^ 2) < (n : ℝ) ^ 2 * m ^ 2) :
    ∃ i l, i ≠ l ∧ (v i ⬝ᵥ v l = σ) ∧ |H i l| < 3 * m / 10 := by
  by_contra! hbad
  have ht (i l : Fin n) :
      (1 + σ * (v i ⬝ᵥ v l) - (if l = i then 1 + σ * q else 0)) * (9 * m ^ 2)
      ≤ 200 * H i l ^ 2 := by
    by_cases hil : l = i
    · subst l; rw [if_pos rfl, h.diag, sub_self, zero_mul]; positivity
    rw [if_neg hil, sub_zero]
    by_cases hg : v i ⬝ᵥ v l = σ
    · have hs := pow_le_pow_left₀ (show 0 ≤ 3 * m / 10 by positivity) (hbad i l (Ne.symm hil) hg) 2
      rw [sq_abs] at hs
      rw [hg]
      rcases hσ with rfl | rfl <;> linarith only [hs]
    · have hneg : 1 + σ * (v i ⬝ᵥ v l) = 0 := by
        rcases sq_eq_one_iff.mp (h.off i l (Ne.symm hil)) with hh | hh <;>
          rcases hσ with rfl | rfl <;> first | exact False.elim (hg hh) | rw [hh]; norm_num
      rw [hneg, zero_mul]; positivity
  have hs := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i l
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  obtain ⟨hl, hu⟩ := sign_imbalance h j ha
  have hb : 4 / 5 * (n : ℝ) ^ 2 ≤ n * (n : ℝ) + σ * (∑ l, ∑ i, v i ⬝ᵥ v l) -
      n * (1 + σ * q) := by
    have hq := h.hq
    have hn : 0 ≤ (n : ℝ) := by positivity
    rcases hσ with rfl | rfl <;> nlinarith
  linarith only [hs, he, mul_le_mul_of_nonneg_right hb (sq_nonneg m),
    mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg m)]

end Gerzon.Congruences.RealFrame


namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

noncomputable def mark (c x : ℝ) : ℝ := if x = c then 0 else 1

lemma mark_nonneg (c x : ℝ) : 0 ≤ mark c x := by unfold mark; split <;> norm_num

lemma mark_dist (c x y : ℝ) : mark 0 (x - y) ≤ mark c x + mark c y := by
  by_cases hx : x = c
  · subst x
    by_cases hy : y = c
    · subst y; simp [mark]
    simp [mark, hy]; split <;> norm_num
  · have hy := mark_nonneg c y
    rw [show mark c x = 1 by simp [mark, hx]]
    unfold mark at *
    split <;> linarith

lemma support_weight (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 63 * D ≤ 64 * n) (w : V d) (hw : w ≠ 0) :
    8 / 25 * (n : ℝ) < ∑ i, mark 0 (v i ⬝ᵥ w) := by
  classical
  let S := Finset.univ.filter (fun i => v i ⬝ᵥ w = 0)
  have hs := support_strict h hD S w hw (fun i hi => (Finset.mem_filter.mp hi).2)
  have he (x : ℝ) : mark 0 x = 1 - if x = 0 then 1 else 0 := by
    unfold mark; split <;> norm_num
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_filter]
  change _ < _ - ∑ _i ∈ S, (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- §10.3, strengthening the rank argument to exact constancy. Each column
is a linear evaluation on the vᵢ. Equal evaluators give equal columns.
The sparse hypothesis is the count of entries not equal to c. -/
theorem sparse_constant (h : Frame v q) {D m c : ℝ}
    (hD : D = d * (q ^ 2 - 1) / 2) (hn : 63 * D ≤ 64 * n)
    (hn0 : 0 < (n : ℝ)) (hc : 2 * |c| < m) (Y : Fin n → V d)
    (hsym : ∀ i j, v i ⬝ᵥ Y j = v j ⬝ᵥ Y i)
    (hdiag : ∀ i j, v i ⬝ᵥ Y i = v j ⬝ᵥ Y j)
    (hsep : ∀ i j, v i ⬝ᵥ Y j ≠ c → m ≤ |v i ⬝ᵥ Y j - c|)
    (hsparse : (∑ j, ∑ i, mark c (v i ⬝ᵥ Y j)) < 7 / 100 * (n : ℝ) ^ 2) :
    ∀ i j, v i ⬝ᵥ Y j = c := by
  let R (j : Fin n) := ∑ i, mark c (v i ⬝ᵥ Y j)
  have hR (j : Fin n) : 0 ≤ R j := Finset.sum_nonneg fun _ _ => mark_nonneg _ _
  have hpivot : ∃ j, R j < 7 / 100 * (n : ℝ) := by
    by_contra! hall
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hall j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    change (∑ j, R j) < _ at hsparse
    linarith
  obtain ⟨r, hr⟩ := hpivot
  have hmismatch (j : Fin n) (hj : Y j ≠ Y r) : (n : ℝ) / 4 ≤ R j := by
    have hw := support_weight h hD hn (Y j - Y r) (sub_ne_zero.mpr hj)
    have hh : (∑ i, mark 0 (v i ⬝ᵥ (Y j - Y r))) ≤ R j + R r := by
      unfold R; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [dotProduct_sub]; exact mark_dist _ _ _
    linarith only [hh, hw, hr]
  have hkernel (w : V d) (hz : ∀ j, Y j = Y r → v j ⬝ᵥ w = 0) : w = 0 := by
    by_contra hw
    have hwgt := support_weight h hD hn w hw
    have hwt : (n : ℝ) / 4 * (∑ i, mark 0 (v i ⬝ᵥ w)) ≤ ∑ i, R i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold mark
      split
      · rw [mul_zero]; exact hR i
      · rw [mul_one]; exact hmismatch i (fun hi => by have := hz i hi; contradiction)
    change (∑ j, R j) < _ at hsparse
    linarith only [mul_lt_mul_of_pos_left hwgt hn0, hwt, hsparse, sq_nonneg (n : ℝ)]
  have hp : v r ⬝ᵥ Y r = c := by
    by_contra hne
    have hgt : (n : ℝ) / 4 * (n : ℝ) ≤ (n : ℝ) / 4 * R r + ∑ j, R j := by
      have hh (j : Fin n) :
          (n : ℝ) / 4 ≤ n / 4 * mark c (v j ⬝ᵥ Y r) + R j := by
        by_cases hj : Y j = Y r
        · rw [hsym j r, hj, mark, if_neg hne, mul_one]
          linarith only [hR j]
        · linarith only [hmismatch j hj,
            mul_nonneg (show 0 ≤ (n : ℝ) / 4 by positivity) (mark_nonneg c (v j ⬝ᵥ Y r))]
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (n : ℝ)] at hsum
      exact hsum
    change (∑ j, R j) < _ at hsparse
    linarith only [mul_lt_mul_of_pos_left hr hn0, hgt, hsparse, sq_nonneg (n : ℝ)]
  have hrow (j : Fin n) : v j ⬝ᵥ Y r = c := by
    have hlin : c • Y j - (v r ⬝ᵥ Y j) • Y r = 0 := by
      apply hkernel
      intro i hi
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hsym i j, hsym i r,
        hi, hp, hsym j r, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have hprod := congrArg (fun w => v j ⬝ᵥ w) hlin
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      hdiag j r, hp, hsym r j] at hprod
    have he : (v j ⬝ᵥ Y r) ^ 2 = c ^ 2 := by linarith only [hprod]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh
    · exact hh
    · by_contra hne
      have hs := hsep j r hne
      rw [hh, show -c - c = -(2 * c) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
      linarith
  intro i j
  have hY : Y j - Y r = 0 := by
    apply hkernel
    intro k hk
    rw [dotProduct_sub, hsym k j, hk, hrow, hrow, sub_self]
  rw [sub_eq_zero.mp hY, hrow]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma gram_odd (h : Frame v q) (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ))
    (i j : Fin n) : ∃ z : ℤ, v i ⬝ᵥ v j = 1 + 2 * (z : ℝ) := by
  by_cases hij : i = j
  · subst j; rw [h.diag]; exact hQ
  rcases sq_eq_one_iff.mp (h.off i j hij) with hh | hh
  · exact ⟨0, by push_cast; linarith only [hh]⟩
  · exact ⟨-1, by push_cast; linarith only [hh]⟩

lemma gram_square_parity (h : Frame v q) (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ))
    (i j : Fin n) : ∃ z : ℤ, (∑ k, (v i ⬝ᵥ v k) * (v k ⬝ᵥ v j)) = n + 2 * (z : ℝ) := by
  have he (k : Fin n) : ∃ t : ℤ, (v i ⬝ᵥ v k) * (v k ⬝ᵥ v j) = 1 + 2 * (t : ℝ) := by
    obtain ⟨x, hx⟩ := gram_odd h hQ i k
    obtain ⟨y, hy⟩ := gram_odd h hQ k j
    refine ⟨x + y + 2 * x * y, ?_⟩
    rw [hx, hy]; push_cast; ring
  choose t ht using he
  refine ⟨∑ k, t k, ?_⟩
  simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Int.cast_sum]

lemma shift_difference (v : Fin n → V d) (μ ℓ : ℝ) (i j : Fin n) :
    v i ⬝ᵥ (shiftF v ℓ *ᵥ v j) =
      v i ⬝ᵥ (shiftF v μ *ᵥ v j) + (μ - ℓ) * (v i ⬝ᵥ v j) := by
  rw [shift_eval, shift_eval]; ring

/-- The sign-class representatives fix a new shift and a common residue.
The argument uses oddness of all entries, including the diagonal. -/
lemma common_residue {m a c₀ μ uPos uNeg : ℝ}
    (h : Frame v q) (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ))
    (hs : ∀ i j, ∃ z : ℤ, v i ⬝ᵥ (shiftF v a *ᵥ v j) = c₀ + m * (z : ℝ))
    {i j k l : Fin n} (hp : v i ⬝ᵥ v j = 1) (hn : v k ⬝ᵥ v l = -1)
    (hu : uPos = v i ⬝ᵥ (shiftF v μ *ᵥ v j))
    (hv : uNeg = v k ⬝ᵥ (shiftF v μ *ᵥ v l))
    {lam c : ℝ} (hl : lam = μ + (uPos - uNeg) / 2) (hc : c = (uPos + uNeg) / 2) :
    (∃ t : ℤ, 2 * (a - lam) = m * (t : ℝ)) ∧
    ∀ r s, ∃ z : ℤ, v r ⬝ᵥ (shiftF v lam *ᵥ v s) - c = m * (z : ℝ) := by
  obtain ⟨tPos, htPos⟩ := hs i j
  obtain ⟨tNeg, htNeg⟩ := hs k l
  rw [shift_difference v a μ, htPos, hp] at hu
  rw [shift_difference v a μ, htNeg, hn] at hv
  constructor
  · refine ⟨tNeg - tPos, ?_⟩
    push_cast
    linarith only [hl, hu, hv]
  intro r s
  obtain ⟨z, hz⟩ := hs r s
  obtain ⟨g, hg⟩ := gram_odd h hQ r s
  refine ⟨z - tPos + g * (tNeg - tPos), ?_⟩
  rw [shift_difference v a lam, hz, hg, hl, hc, hu, hv]
  push_cast; ring

lemma sparse_energy {m μ lam c uPos uNeg : ℝ} (h : Frame v q)
    (hn : 7000 < (n : ℝ)) (hm : 0 < m)
    (hu : |uPos| < 3 * m / 10) (hv : |uNeg| < 3 * m / 10)
    (hl : lam = μ + (uPos - uNeg) / 2) (hc : c = (uPos + uNeg) / 2)
    (hres : ∀ i j, ∃ z : ℤ, v i ⬝ᵥ (shiftF v lam *ᵥ v j) - c = m * (z : ℝ))
    (he : 30 * (∑ j, ∑ i, (v i ⬝ᵥ (shiftF v μ *ᵥ v j)) ^ 2) < (n : ℝ) ^ 2 * m ^ 2) :
    (∑ j, ∑ i, mark c (v i ⬝ᵥ (shiftF v lam *ᵥ v j))) < 7 / 100 * (n : ℝ) ^ 2 := by
  let H (i j : Fin n) := v i ⬝ᵥ (shiftF v μ *ᵥ v j)
  let L (i j : Fin n) := v i ⬝ᵥ (shiftF v lam *ᵥ v j)
  have hsmall (x u : ℝ) (hx : m ^ 2 ≤ (x - u) ^ 2) (hu' : |u| < 3 * m / 10) :
      49 * m ^ 2 ≤ 100 * x ^ 2 := by
    have h1 : m ≤ |x - u| := by simpa only [abs_of_pos hm] using sq_le_sq.mp hx
    have htri : |x - u| ≤ |x| + |u| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-u)
    have h2 : 7 * m / 10 ≤ |x| := by linarith only [h1, htri, hu']
    have h3 := pow_le_pow_left₀ (show 0 ≤ 7 * m / 10 by positivity) h2 2
    rw [sq_abs] at h3; linarith only [h3]
  have hh (i j : Fin n) : 49 * m ^ 2 * mark c (L i j) ≤
      100 * H i j ^ 2 + if j = i then 49 * m ^ 2 else 0 := by
    unfold mark
    split
    · rw [mul_zero]; split <;> positivity
    rename_i hneq
    rw [mul_one]
    by_cases hij : j = i
    · rw [if_pos hij]; linarith only [sq_nonneg (H i j)]
    rw [if_neg hij, add_zero]
    have hx : m ^ 2 ≤ (L i j - c) ^ 2 := multiple_sq (sub_ne_zero.mpr hneq) (hres i j)
    have hrel : L i j = H i j + (μ - lam) * (v i ⬝ᵥ v j) := shift_difference _ _ _ _ _
    rcases sq_eq_one_iff.mp (h.off i j (Ne.symm hij)) with hsign | hsign
    · rw [hsign] at hrel
      rw [show L i j - c = H i j - uPos by linarith only [hrel, hl, hc]] at hx
      exact hsmall _ _ hx hu
    · rw [hsign] at hrel
      rw [show L i j - c = H i j - uNeg by linarith only [hrel, hl, hc]] at hx
      exact hsmall _ _ hx hv
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold L H at hsum
  have hn' : 7000 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m ^ 2 by positivity)
  linarith only [hsum, he, mul_le_mul_of_nonneg_right hn' (sq_nonneg m),
    mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg m)]

/-- §10.3 up to and including the rigidity L = cJ. -/
theorem constant_residual (h : Frame v q) {D m a c₀ μ : ℝ}
    (hq : 11 ≤ q) (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ))
    (hD : D = (d : ℝ) * (q ^ 2 - 1) / 2) (ha : a = q * (q ^ 2 - 1) / 2)
    (hn : 63 * D ≤ 64 * n) (hμ : d * μ = n * q) (hm : (q ^ 2 - 1) / 2 ≤ m)
    (hs : ∀ i j, ∃ z : ℤ, v i ⬝ᵥ (shiftF v a *ᵥ v j) = c₀ + m * (z : ℝ)) :
    ∃ lam c : ℝ, (∃ t : ℤ, 2 * (a - lam) = m * (t : ℝ)) ∧
      2 * |c| < m ∧ |lam - μ| < 3 * m / 10 ∧
      (∀ i j, v i ⬝ᵥ (shiftF v lam *ᵥ v j) = c) ∧
      (∃ L C : ℤ, lam = L ∧ c = C) := by
  obtain ⟨hn', hqa, ha'⟩ := large_parameters h hq hD ha hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < m := by linarith [positive_b h]
  obtain ⟨r⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  let H (i j : Fin n) := v i ⬝ᵥ (shiftF v μ *ᵥ v j)
  have he := energy h r (k := D - n) hq (by linarith) (by linarith [absolute_bound h])
    (by linarith) hn0 hμ hm
  obtain ⟨i, j, _, hp, hup⟩ := small_sign h r ha hqa ha' hm0 (Or.inl rfl) H he
  obtain ⟨k, l, _, hnsgn, hun⟩ := small_sign h r ha hqa ha' hm0 (Or.inr rfl) H he
  let lam := μ + (H i j - H k l) / 2
  let c := (H i j + H k l) / 2
  obtain ⟨ht, hres⟩ := common_residue h hQ hs hp hnsgn (uPos := H i j) (uNeg := H k l)
    rfl rfl (lam := lam) (c := c) rfl rfl
  have hc : 2 * |c| < m := by
    have h1 := abs_lt.mp hup
    have h2 := abs_lt.mp hun
    have : |c| < m / 2 := abs_lt.mpr (by unfold c; constructor <;> linarith)
    linarith
  have hl : |lam - μ| < 3 * m / 10 := by
    have h1 := abs_lt.mp hup
    have h2 := abs_lt.mp hun
    exact abs_lt.mpr (by unfold lam; constructor <;> linarith)
  have hsep (x y : Fin n) (hne : v x ⬝ᵥ (shiftF v lam *ᵥ v y) ≠ c) :
      m ≤ |v x ⬝ᵥ (shiftF v lam *ᵥ v y) - c| := by
    have hsq := multiple_sq (m := m) (sub_ne_zero.mpr hne) (hres x y)
    simpa only [abs_of_pos hm0] using (sq_le_sq.mp hsq)
  have hcol := sparse_constant h hD hn hn0 hc (fun j => shiftF v lam *ᵥ v j)
    (fun i j => dot_swap _ _ _ (shift_symm _ _))
    (fun i j => (diagonal_eval h lam i).trans (diagonal_eval h lam j).symm)
    hsep
    (sparse_energy h hn' hm0 hup hun rfl rfl hres he)
  refine ⟨lam, c, ht, hc, hl, hcol, ?_⟩
  obtain ⟨x, hx⟩ := gram_square_parity h hQ i j
  obtain ⟨y, hy⟩ := gram_square_parity h hQ k l
  have hi := hcol i j
  have hk := hcol k l
  rw [shift_eval, hp, hx] at hi
  rw [shift_eval, hnsgn, hy] at hk
  refine ⟨x - y, n + x + y, ?_, ?_⟩ <;> push_cast <;> linarith only [hi, hk]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma annihilator_zero (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) {w : V d} (hw : ∀ i, v i ⬝ᵥ w = 0) : w = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ := witnesses h hD hn w hne
  exact hi (hw i)

/-- §10.3. Lift the identity L = cJ to c(F - λI) = wwᵀ. This avoids
invoking the spectral theorem or algebraic integer theory. -/
theorem constant_lift (h : Frame v q) {D c lam : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) (hn0 : 0 < (n : ℝ)) (hc : c ≠ 0)
    (hL : ∀ i j, v i ⬝ᵥ (shiftF v lam *ᵥ v j) = c)
    {β : ℝ} (hβ : β = n * q - (d - 1) * lam) :
    β * (β - lam) = c * n ∧ ∃ w : V d, (∀ i, v i ⬝ᵥ w = c) ∧ w ⬝ᵥ w = c * (β - lam) := by
  obtain ⟨r⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  let B := shiftF v lam
  let w := B *ᵥ v r
  have hw (i : Fin n) : v i ⬝ᵥ w = c := hL i r
  have heval (j : Fin n) : B *ᵥ v j = w := by
    apply sub_eq_zero.mp
    apply annihilator_zero h hD hn
    intro i; rw [dotProduct_sub, hw, hL, sub_self]
  have haction (x : V d) : c • (B *ᵥ x) = (w ⬝ᵥ x) • w := by
    apply sub_eq_zero.mp
    apply annihilator_zero h hD hn
    intro i
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dot_swap _ _ _ (shift_symm v lam),
      heval, hw, smul_eq_mul, smul_eq_mul, dotProduct_comm x w, mul_comm, sub_self]
  have hmatrix : c • B = proj w := by
    ext i j
    have he := congrFun (haction (Pi.single j 1)) i
    rw [← outer_mul_vec] at he
    simp only [mulVec_single_one, transpose_apply, Pi.smul_apply] at he
    exact he
  have hnorm : w ⬝ᵥ w = c * (β - lam) := by
    have ht := congrArg trace hmatrix
    simp only [trace_smul, smul_eq_mul, proj, tr_outer, B, shiftF, trace_sub, trace_one,
      Fintype.card_fin, frame_trace h] at ht
    rw [hβ]
    linarith only [ht]
  refine ⟨?_, w, hw, hnorm⟩
  have hquad : w ⬝ᵥ (B *ᵥ w) = n * c ^ 2 - lam * (w ⬝ᵥ w) := by
    rw [shift_eval]
    simp only [hw, dotProduct_comm w (v _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sq]
  have he := congrArg (fun x => w ⬝ᵥ x) (haction w)
  simp only [dotProduct_smul, smul_eq_mul, hquad, hnorm] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  linarith only [he]

lemma zero_lift (h : Frame v q) {D lam : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) (hn0 : 0 < (n : ℝ))
    (hL : ∀ i j, v i ⬝ᵥ (shiftF v lam *ᵥ v j) = 0) : (n : ℝ) = D := by
  have hy (j : Fin n) : shiftF v lam *ᵥ v j = 0 :=
    annihilator_zero h hD hn (fun i => hL i j)
  have hzero : shiftF v lam = 0 := by
    ext i k
    have hr : shiftF v lam i = 0 := by
      apply annihilator_zero h hD hn
      intro j
      rw [dotProduct_comm]
      exact congrFun (hy j) i
    exact congrFun hr k
  have ht := congrArg trace hzero
  simp only [shiftF, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin,
    frame_trace h, trace_zero] at ht
  have hv := shifted_variance h (k := D - n) (μ := lam) (by linarith) (by linarith) lam
  change d * trace (shiftF v lam * shiftF v lam) = _ at hv
  rw [hzero, zero_mul, trace_zero, mul_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] at hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left (by positivity))).symm

end Gerzon.Congruences.RealFrame
