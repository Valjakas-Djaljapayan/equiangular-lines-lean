import CongruenceNorm
import Mathlib.LinearAlgebra.Matrix.Spectrum



namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

/-- Orthogonal diagonalization over ℝ, with rank tracked explicitly. -/
lemma spectral_data {T : M d} (hs : Tᵀ = T) :
    ∃ (U : M d) (t : Fin d → ℝ), Uᵀ * U = 1 ∧ T = U * diagonal t * Uᵀ ∧
      T.rank = Fintype.card {i // t i ≠ 0} := by
  have hh : T.IsHermitian := by
    change Tᴴ = T
    rw [conjTranspose_eq_transpose_of_trivial, hs]
  let U : M d := hh.eigenvectorUnitary
  refine ⟨U, hh.eigenvalues, ?_, ?_, hh.rank_eq_card_non_zero_eigs⟩
  · have he := unitary.coe_star_mul_self hh.eigenvectorUnitary
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at he
    exact he
  · have he := hh.spectral_theorem
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at he
    exact he

lemma orthogonal_product {U : M d} (hu : Uᵀ * U = 1) (f g : Fin d → ℝ) :
    (U * diagonal f * Uᵀ) * (U * diagonal g * Uᵀ) =
      U * diagonal (fun i => f i * g i) * Uᵀ := by
  rw [← Matrix.mul_assoc _ _ Uᵀ, ← Matrix.mul_assoc _ U, Matrix.mul_assoc (U * _),
    hu, Matrix.mul_one, Matrix.mul_assoc U (diagonal f), diagonal_mul_diagonal]

lemma orthogonal_trace {U : M d} (hu : Uᵀ * U = 1) (f : Fin d → ℝ) :
    trace (U * diagonal f * Uᵀ) = ∑ i, f i := by
  rw [trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]

lemma support_projector {T : M d} (hs : Tᵀ = T) :
    ∃ P : M d, Pᵀ = P ∧ P * P = P ∧ P * T = T ∧
      trace P = T.rank ∧ ∀ x, T *ᵥ x = 0 → P *ᵥ x = 0 := by
  classical
  obtain ⟨U, t, hu, he, hr⟩ := spectral_data hs
  let χ : Fin d → ℝ := fun i => if t i ≠ 0 then 1 else 0
  let P := U * diagonal χ * Uᵀ
  have hsym : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hid : P * P = P := by
    unfold P
    rw [orthogonal_product hu]
    have hχ : (fun i => χ i * χ i) = χ := by
      funext i; unfold χ; split <;> simp
    rw [hχ]
  have hpt : P * T = T := by
    rw [he, orthogonal_product hu]
    have hχ : (fun i => χ i * t i) = t := by
      funext i; unfold χ; by_cases h : t i = 0 <;> simp [h]
    rw [hχ]
  have ht : trace P = T.rank := by
    rw [hr, Fintype.card_subtype, orthogonal_trace hu]
    unfold χ
    rw [← Finset.sum_filter]
    simp
  refine ⟨P, hsym, hid, hpt, ht, fun x hx => ?_⟩
  let R := U * diagonal (fun i => (t i)⁻¹) * Uᵀ
  have hR : R * T = P := by
    rw [he, orthogonal_product hu]
    have hχ : (fun i => (t i)⁻¹ * t i) = χ := by
      funext i; unfold χ; by_cases h : t i = 0 <;> simp [h]
    rw [hχ]
  rw [← hR, ← mulVec_mulVec, hx, mulVec_zero]

lemma rank_positive {T : M d} (hs : Tᵀ = T) (ht : T ≠ 0) : 0 < T.rank := by
  classical
  obtain ⟨U, t, _, he, hr⟩ := spectral_data hs
  have hn : ∃ i, t i ≠ 0 := by
    by_contra! hz
    have h0 : t = (fun _ => 0) := funext hz
    rw [h0, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul] at he
    exact ht he
  obtain ⟨i, hi⟩ := hn
  rw [hr]
  exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

lemma rank_trace_sq {T : M d} (hs : Tᵀ = T) :
    trace T ^ 2 ≤ (T.rank : ℝ) * trace (T * T) := by
  by_cases h0 : T = 0
  · simp [h0]
  have hr : 0 < (T.rank : ℝ) := by exact_mod_cast rank_positive hs h0
  obtain ⟨P, hP, hPP, hPT, ht, _⟩ := support_projector hs
  have hpos := tr_nonneg (B := (T.rank : ℝ) • T - trace T • P)
    (by simp only [transpose_sub, transpose_smul, hs, hP])
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub,
    trace_smul, smul_eq_mul, trace_mul_comm T P, hPT, hPP, ht] at hpos
  apply le_of_mul_le_mul_left _ hr
  linarith only [hpos]

lemma energy_matrix (h : Frame v q) (j : Fin n) {T : M d} (hs : Tᵀ = T) :
    (∑ k, (T *ᵥ v k) ⬝ᵥ (T *ᵥ v k)) ≤ q * (q ^ 2 - 1) / 2 * trace (T * T) := by
  conv => rhs; rhs; arg 1; rhs; rw [← hs]
  simp only [trace, diag_apply, mul_apply, transpose_apply, mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  change (∑ k, (T i ⬝ᵥ v k) * (T i ⬝ᵥ v k)) ≤ _ * (T i ⬝ᵥ T i)
  simp only [dotProduct_comm (T i), ← sq]
  exact frame_estimate h j (T i)

lemma dimension_loss {r q d n D k Z ε : ℝ}
    (hr : 1 ≤ r) (hq : 3 ≤ q)
    (hD : D = d * (q ^ 2 - 1) / 2) (hn : n + k = D)
    (hk : 0 ≤ k)
    (hk' : k ≤ ε * D) (hZ : Z * (r + 2) ≤ (d - r) * (q ^ 2 - 1)) :
    (1 - 3 * ε) * r * D ≤ (n - Z) * (r + 2) := by
  have hb : 0 < q ^ 2 - 1 := by nlinarith
  have hr' : 0 < r := by linarith
  have hu : k * (r + 2) ≤ 3 * ε * D * r := by
    linarith only [mul_le_mul_of_nonneg_left (show r + 2 ≤ 3 * r by linarith) hk,
      mul_le_mul_of_nonneg_right hk' hr'.le]
  linarith only [hu, hZ, mul_pos hr' hb, hD, hn,
    congrArg (fun x : ℝ => x * r) hn]

/-- Uniform finite bound underlying Lemma 10.3. When ε tends to 0 this
gives the manuscript's coefficient 1/3 uniformly in the matrix. -/
theorem integral_rank_lower (h : Frame v q) (j : Fin n)
    {T : M d} (hs : Tᵀ = T) (ht : T ≠ 0)
    (hint : ∀ i j, ∃ z : ℤ, v j ⬝ᵥ (T *ᵥ v i) = z)
    {k μ δ ε D a : ℝ} (hD : D = (d : ℝ) * (q ^ 2 - 1) / 2)
    (ha : a = q * (q ^ 2 - 1) / 2)
    (hk : n + k = D) (hk0 : 0 ≤ k) (hμ : d * μ = n * q)
    (hδ : 0 ≤ δ) (hδ2 : 2 * n * k ≤ d * δ ^ 2)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 5)
    (hk' : k ≤ ε * D) (hq' : 2 ≤ ε * q ^ 2)
    (hl : (1 - ε) * a ≤ μ - δ) :
    (1 - 5 * ε) * q ^ 2 * T.rank ≤ 3 * (T.rank + 2 : ℝ) * trace (T * T) := by
  classical
  let Z := Finset.univ.filter (fun i => T *ᵥ v i = 0)
  let r := (T.rank : ℝ)
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ T.rank from rank_positive hs ht)
  have hr0 : 0 < r := by linarith
  have hq := h.hq
  have hq0 : 0 < q := by linarith
  have hb := positive_b h
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨P, hP, hPP, _, htr, hker⟩ := support_projector hs
  have hz := projected_support h Z P r hr0.le hP htr (by rw [hPP]; exact htr)
    (fun i hi => by rw [hker _ (Finset.mem_filter.mp hi).2, dotProduct_zero])
  have hdim := dimension_loss hr hq hD hk hk0 hk' hz
  let c := (1 - ε) * q / 3
  have hc : 0 ≤ c := by
    unfold c
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have hper (i : Fin n) (hi : T *ᵥ v i ≠ 0) : c ≤ (T *ᵥ v i) ⬝ᵥ (T *ᵥ v i) := by
    have hmin := dual_minimum h (hk.trans hD) hμ hδ hδ2 _ hi (hint i)
    apply le_of_mul_le_mul_left _ hb
    unfold c
    rw [ha] at hl
    linarith only [hl, hmin]
  have hlo : c * ((n : ℝ) - Z.card) ≤ a * trace (T * T) := by
    calc
      _ = ∑ i : Fin n, (c - if T *ᵥ v i = 0 then c else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp only [Z, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ i, (T *ᵥ v i) ⬝ᵥ (T *ᵥ v i) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · rename_i hh; rw [hh, sub_self, dotProduct_zero]
        · rw [sub_zero]; exact hper i (by assumption)
      _ ≤ _ := by rw [ha]; exact energy_matrix h j hs
  have haux : (1 - ε) * (1 - 3 * ε) * d * r ≤ 3 * (r + 2) * trace (T * T) := by
    apply le_of_mul_le_mul_left _ ha0
    have hl' := mul_le_mul_of_nonneg_left hdim hc
    have hu' := mul_le_mul_of_nonneg_right hlo (show 0 ≤ r + 2 by positivity)
    rw [hD] at hl'
    rw [ha] at hu' ⊢
    unfold c at hl' hu'
    linarith only [hl', hu']
  have hd' : (1 - ε) * q ^ 2 ≤ d := by linarith [h.dim]
  have he : 1 - 5 * ε ≤ (1 - ε) * (1 - 3 * ε) * (1 - ε) := by
    have hnon := mul_nonneg (sq_nonneg ε) (show 0 ≤ 7 - 3 * ε by linarith)
    linarith only [hnon, hε]
  have he' : 0 ≤ (1 - ε) * (1 - 3 * ε) :=
    mul_nonneg (by linarith) (by linarith)
  apply le_trans _ haux
  exact mul_le_mul_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg q),
      mul_le_mul_of_nonneg_left hd' he']) hr0.le

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix

/-- A quantitative version with only the deficiency and dimension as inputs. -/
theorem integral_rank_uniform {d n : ℕ} {v : Fin n → V d} {q D ε : ℝ}
    (h : Frame v q) (hD : D = d * (q ^ 2 - 1) / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 5) (hq' : 2 ≤ ε * q ^ 2)
    (hk : D - n ≤ ε ^ 2 / 8 * D)
    {T : M d} (hs : Tᵀ = T) (ht : T ≠ 0)
    (hint : ∀ i j, ∃ z : ℤ, v j ⬝ᵥ (T *ᵥ v i) = z) :
    (1 - 5 * ε) * q ^ 2 * T.rank ≤ 3 * (T.rank + 2 : ℝ) * trace (T * T) := by
  let a := q * (q ^ 2 - 1) / 2
  let μ := (n : ℝ) * q / d
  have hq := h.hq
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
  have hb := positive_b h
  have hD0 : 0 < D := by rw [hD]; positivity
  have ha0 : 0 < a := by unfold a; positivity
  have hμ : d * μ = n * q := by unfold μ; field_simp
  have hn : (n : ℝ) ≤ D := by linarith [absolute_bound h]
  have hsmall : D - n ≤ ε / 2 * D := hk.trans
    (mul_le_mul_of_nonneg_right (by nlinarith) hD0.le)
  have hn0 : 0 < (n : ℝ) := by nlinarith
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  apply integral_rank_lower h j hs ht hint hD (a := a) (δ := ε / 2 * a)
    (k := D - n) rfl (by ring) (by linarith) hμ (by positivity) _ hε.le hε'
    (by nlinarith) hq'
  · have heq : d * a = D * q := by unfold a; rw [hD]; ring
    apply le_of_mul_le_mul_left _ hd0
    linarith only [hμ, heq, congrArg (fun y => y * ε) heq,
      mul_le_mul_of_nonneg_right hsmall hq0.le]
  · have hcmp : D ^ 2 ≤ d * a ^ 2 := by
      unfold a; rw [hD]
      linarith only [mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ q ^ 2 by linarith [h.dim])
        (show 0 ≤ (d : ℝ) * (q ^ 2 - 1) ^ 2 by positivity)]
    have hm := mul_le_mul hn hk (by linarith) hD0.le
    linarith only [hm, mul_le_mul_of_nonneg_right hcmp (sq_nonneg ε)]

/-- Lemma 10.3, explicit ε–N quantifiers uniform in all integral pairings T.
This is the manuscript's little-oh lower bound after clearing denominators. -/
theorem integral_rank_eventually {d n : ℕ → ℕ} {q D : ℕ → ℝ}
    (v : ∀ i, Fin (n i) → V (d i)) (h : ∀ i, Frame (v i) (q i))
    (hD : ∀ i, D i = d i * (q i ^ 2 - 1) / 2)
    (hlarge : ∀ R : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → R ≤ q i)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → D i - n i ≤ ε * q i ^ 4) :
    ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ i, N ≤ i → ∀ T : M (d i),
      Tᵀ = T → T ≠ 0 → (∀ j l, ∃ z : ℤ, v i l ⬝ᵥ (T *ᵥ v i j) = z) →
      (1 / 3 - ρ) * q i ^ 2 * T.rank ≤ (T.rank + 2 : ℝ) * trace (T * T) := by
  intro ρ hρ
  let ε := min (1 / 5 : ℝ) (ρ / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε' : ε ≤ 1 / 5 := min_le_left _ _
  have he : ε ≤ ρ / 2 := min_le_right _ _
  obtain ⟨N₁, h₁⟩ := hlarge (2 / ε)
  obtain ⟨N₂, h₂⟩ := hsmall (ε ^ 2 / 80) (by positivity)
  refine ⟨max N₁ N₂, fun i hi T hsym hne hint => ?_⟩
  have hq := (h i).hq
  have hq1 := (div_le_iff₀ hε).mp (h₁ i (by omega))
  have hq2 : 2 ≤ ε * q i ^ 2 := by
    linarith only [hq1, mul_le_mul_of_nonneg_left (show q i ≤ q i ^ 2 by nlinarith) hε.le]
  have hl : q i ^ 4 ≤ 10 * D i := by
    rw [hD, (h i).dim]
    have hqa : 9 ≤ q i ^ 2 := by nlinarith
    linarith only [sq_nonneg (q i ^ 2 - 9), hqa]
  have hk : D i - n i ≤ ε ^ 2 / 8 * D i := by
    linarith only [h₂ i (by omega), mul_le_mul_of_nonneg_left hl (sq_nonneg ε)]
  have hbound := integral_rank_uniform (h i) (hD i) hε hε' hq2 hk hsym hne hint
  linarith only [hbound, mul_le_mul_of_nonneg_right (show 5 * ε ≤ 3 * ρ by linarith)
    (show 0 ≤ q i ^ 2 * T.rank by positivity)]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma dense_parameters (h : Frame v q) {D a μ : ℝ} (hq : 15 ≤ q)
    (hD : D = d * (q ^ 2 - 1) / 2) (ha : a = q * (q ^ 2 - 1) / 2)
    (hμ : d * μ = n * q) (hdense : 99999 * D ≤ 100000 * n) :
    0 < (n : ℝ) ∧ 0 < D ∧ 0 < a ∧
      2 * n * (D - n) ≤ d * (a / 200) ^ 2 ∧ 99 / 100 * a ≤ μ - a / 200 ∧
      d * a ^ 2 ≤ 21 / 20 * n * ((n : ℝ) - 1) := by
  have hq0 : 0 < q := by linarith
  have hd : 223 ≤ (d : ℝ) := by nlinarith [h.dim]
  have hd0 : 0 < (d : ℝ) := by linarith
  have hb : 224 ≤ q ^ 2 - 1 := by nlinarith
  have hb0 := positive_b h
  have ha0 : 0 < a := by rw [ha]; positivity
  have hD' : 24976 ≤ D := by nlinarith [mul_le_mul hd hb (by norm_num) hd0.le]
  have hn0 : 0 < (n : ℝ) := by linarith
  have hD0 : 0 < D := by linarith
  have hn : (n : ℝ) ≤ D := by rw [hD]; exact absolute_bound h
  have hcmp : D ^ 2 ≤ d * a ^ 2 := by
    rw [hD, ha]
    linarith only [mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ q ^ 2 by linarith [h.dim])
      (show 0 ≤ (d : ℝ) * (q ^ 2 - 1) ^ 2 by positivity)]
  refine ⟨hn0, hD0, ha0, ?_, ?_, ?_⟩
  · have hs := mul_le_mul hn (show D - n ≤ D / 100000 by linarith) (by linarith) hD0.le
    linarith only [hs, hcmp, sq_nonneg D]
  · have heq : d * a = D * q := by rw [hD, ha]; ring
    apply le_of_mul_le_mul_left _ hd0
    linarith only [heq, hμ, mul_le_mul_of_nonneg_right
      (show 199 / 200 * D ≤ n by linarith) hq0.le]
  · have hbound : d * a ^ 2 ≤ 101 / 100 * D ^ 2 := by
      rw [hD, ha]
      linarith only [mul_le_mul_of_nonneg_right (show q ^ 2 ≤ 101 / 100 * d by linarith [h.dim])
        (show 0 ≤ (d : ℝ) * (q ^ 2 - 1) ^ 2 by positivity)]
    linarith only [hbound, mul_le_mul (show 99 / 100 * D ≤ (n : ℝ) by linarith)
      (show 99 / 100 * D ≤ (n : ℝ) - 1 by linarith) (by positivity) hn0.le, sq_nonneg D]

/-- Explicit cutoff replacing the little-oh estimates in the lower bound. -/
theorem dense_integral_rank (h : Frame v q) {D : ℝ} (hq : 15 ≤ q)
    (hD : D = d * (q ^ 2 - 1) / 2) (hdense : 99999 * D ≤ 100000 * n)
    {T : M d} (hs : Tᵀ = T) (ht : T ≠ 0)
    (hint : ∀ i j, ∃ z : ℤ, v j ⬝ᵥ (T *ᵥ v i) = z) :
    19 / 20 * q ^ 2 * T.rank ≤ 3 * (T.rank + 2 : ℝ) * trace (T * T) := by
  let a := q * (q ^ 2 - 1) / 2
  let μ := (n : ℝ) * q / d
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
  have hμ : d * μ = n * q := by unfold μ; field_simp
  obtain ⟨hn0, hD0, ha0, hδ, he, _⟩ := dense_parameters h hq hD (a := a) rfl hμ hdense
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  have hh := integral_rank_lower h j hs ht hint hD (a := a) (ε := 1 / 100)
    (k := D - n) rfl (by ring) (by linarith [absolute_bound h]) hμ
    (by positivity : 0 ≤ a / 200) hδ (by norm_num) (by norm_num)
    (by linarith) (by nlinarith) (by linarith)
  linarith only [hh]

lemma force_rank_one {r d q V : ℝ} (hr : 1 ≤ r) (hd : 223 ≤ d) (hq : 15 ≤ q)
    (hlo : 19 / 20 * q ^ 2 * r ≤ 3 * (r + 2) * V)
    (hhi : V ≤ 41 / 160 * q ^ 2)
    (hcomp : d * V ≤ d * q ^ 2 / 8 + r * V) :
    r < 2 ∧ V ≤ 13 / 100 * q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hV0 : 0 ≤ V := by
    have hr0 : 0 < r := by linarith
    have hmul : 0 < 19 / 20 * q ^ 2 * r := by positivity
    exact (pos_of_mul_pos_right (hmul.trans_le hlo) (by linarith)).le
  have hr' : r ≤ 9 := by
    apply le_of_mul_le_mul_right _ (show 0 < q ^ 2 by positivity)
    linarith only [hlo, mul_le_mul_of_nonneg_left hhi (show 0 ≤ r + 2 by linarith),
      sq_nonneg q]
  have hV1 : V ≤ 14 / 100 * q ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
    linarith only [hcomp, mul_le_mul hr' hhi hV0 (by norm_num),
      mul_le_mul_of_nonneg_right hd (sq_nonneg q), sq_nonneg q]
  have hr2 : r < 2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg q)
    linarith only [hlo, mul_le_mul_of_nonneg_left hV1 (show 0 ≤ r + 2 by linarith),
      show 0 < q ^ 2 by positivity]
  refine ⟨hr2, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
  linarith only [hcomp, mul_le_mul hr2.le hV1 hV0 (by norm_num),
    mul_le_mul_of_nonneg_right hd (sq_nonneg q), sq_nonneg q]

/-- A rank-one factor with small norm and integral pair-products is already
a dual vector. A moment estimate forces at least one pairing to be ±1. -/
theorem small_dual_factor (h : Frame v q) {D : ℝ} (hq : 15 ≤ q)
    (hD : D = d * (q ^ 2 - 1) / 2) (hdense : 99999 * D ≤ 100000 * n)
    (w : V d) (hw : w ≠ 0) (hsmall : (w ⬝ᵥ w) ^ 2 ≤ 13 / 100 * q ^ 2)
    (hint : ∀ i j, ∃ z : ℤ, (v i ⬝ᵥ w) * (v j ⬝ᵥ w) = z) :
    ∀ j, ∃ z : ℤ, v j ⬝ᵥ w = z := by
  let a := q * (q ^ 2 - 1) / 2
  let μ := (n : ℝ) * q / d
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
  have hμ : d * μ = n * q := by unfold μ; field_simp
  obtain ⟨hn0, hD0, ha0, hδ, he, _⟩ := dense_parameters h hq hD (a := a) rfl hμ hdense
  have hunit : ∃ i, (v i ⬝ᵥ w) ^ 2 = 1 := by
    by_contra! hbad
    have h24 : 2 * (∑ i, (v i ⬝ᵥ w) ^ 2) ≤ ∑ i, (v i ⬝ᵥ w) ^ 4 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨z, hz⟩ := hint i i
      rw [← sq] at hz
      have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ sq_nonneg (v i ⬝ᵥ w) : 0 ≤ (z : ℝ))
      have hne : z ≠ 1 := by intro h1; exact hbad i (by rw [hz, h1]; norm_num)
      by_cases h0 : z = 0
      · rw [show (v i ⬝ᵥ w) ^ 4 = ((v i ⬝ᵥ w) ^ 2) ^ 2 by ring, hz, h0]; norm_num
      have h2 : 2 ≤ (v i ⬝ᵥ w) ^ 2 := by rw [hz]; exact_mod_cast (show 2 ≤ z by omega)
      nlinarith [mul_nonneg (sq_nonneg (v i ⬝ᵥ w)) (sub_nonneg.mpr h2)]
    have hv := shifted_variance h (k := D - n) (by linarith) hμ μ
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hv
    have hr := lower_rayleigh (shift_symm v μ) (show 0 ≤ a / 200 by positivity)
      (le_of_mul_le_mul_left (hv.trans_le hδ) hd0) hw
    have hsmul : (μ • (1 : M d)) *ᵥ w = μ • w := by
      have hs : (μ • (1 : M d)) *ᵥ w = μ • ((1 : M d) *ᵥ w) := by
        ext i; exact smul_dotProduct μ ((1 : M d) i) w
      rw [hs, one_mulVec]
    rw [shiftF, sub_mulVec, hsmul, dotProduct_sub, dotProduct_smul, smul_eq_mul, gram_form] at hr
    have hnorm : w ⬝ᵥ w < 2 / 5 * q := by
      nlinarith [dot_pos hw, sq_nonneg (w ⬝ᵥ w - 2 / 5 * q)]
    have hb := positive_b h
    have hpos := dot_pos hw
    have hc := mul_lt_mul_of_pos_left hnorm (mul_pos hb hpos)
    have hd := mul_le_mul_of_nonneg_right he hpos.le
    unfold a at hr hd
    linarith only [h24, hr, hd, hc, dual_fourth_moment h w, mul_self_nonneg (w ⬝ᵥ w),
      mul_nonneg hb.le (sq_nonneg (w ⬝ᵥ w))]
  obtain ⟨i, hi⟩ := hunit
  intro j
  obtain ⟨z, hz⟩ := hint i j
  rcases sq_eq_one_iff.mp hi with hx | hx
  · rw [hx, one_mul] at hz; exact ⟨z, hz⟩
  · rw [hx, neg_one_mul] at hz; exact ⟨-z, by push_cast; linarith only [hz]⟩

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

noncomputable def subsetOp (v : Fin n → V d) (S : Finset (Fin n)) : M d :=
  combine v (fun i => if i ∈ S then 1 else 0)

noncomputable def centered (U : M d) (t : ℝ) : M d := U - t • (1 : M d)

lemma centered_sym {U : M d} (hu : Uᵀ = U) (t : ℝ) : (centered U t)ᵀ = centered U t := by
  simp [centered, hu]

lemma centered_eval (U : M d) (t : ℝ) (x y : V d) :
    x ⬝ᵥ (centered U t *ᵥ y) = x ⬝ᵥ (U *ᵥ y) - t * (x ⬝ᵥ y) := by
  rw [← tr_outer_mul, centered, mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub,
    trace_smul, smul_eq_mul, tr_outer, tr_outer_mul, dotProduct_comm y x]

lemma scaled_eval (U : M d) (a : ℝ) (x y : V d) :
    x ⬝ᵥ ((a • U) *ᵥ y) = a * (x ⬝ᵥ (U *ᵥ y)) := by
  rw [← tr_outer_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, tr_outer_mul]

lemma centered_trace (U : M d) (t : ℝ) :
    trace (centered U t * centered U t) =
      trace (U * U) - 2 * t * trace U + d * t ^ 2 := by
  simp only [centered, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin]
  ring

lemma subframe_stats (h : Frame v q) (S : Finset (Fin n)) :
    trace (subsetOp v S) = q * S.card ∧
    trace (subsetOp v S * subsetOp v S) = S.card * ((S.card : ℝ) + (q ^ 2 - 1)) ∧
    ∀ i, v i ⬝ᵥ (subsetOp v S *ᵥ v i) =
      (q ^ 2 - 1) * (if i ∈ S then 1 else 0) + S.card := by
  have hs : (∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [← Finset.sum_filter]; simp
  refine ⟨by rw [subsetOp, tr_combine h, hs], ?_, fun i => ?_⟩
  · rw [subsetOp, tr_combine_sq h]
    have hs' (i : Fin n) :
        (if i ∈ S then (1 : ℝ) else 0) ^ 2 = if i ∈ S then (1 : ℝ) else 0 := by
      split <;> norm_num
    simp only [hs', hs]; ring
  · rw [← tr_outer_mul]
    exact (tr_proj_combine h (fun i => if i ∈ S then 1 else 0) i).trans (by rw [hs])

lemma subframe_variance (h : Frame v q) {D t b : ℝ}
    (hb : b = q ^ 2 - 1) (hD : D = d * b / 2)
    (S : Finset (Fin n)) (hs : 0 < (S.card : ℝ)) (hs' : (S.card : ℝ) < D)
    (ht : d * t = q * S.card) :
    0 < trace (centered (subsetOp v S) t * centered (subsetOp v S) t) ∧
    trace (centered (subsetOp v S) t * centered (subsetOp v S) t) ≤ d * b ^ 2 / 8 := by
  obtain ⟨hu, hu2, _⟩ := subframe_stats h S
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.hq, h.dim]
  rw [centered_trace, hu, hu2, ← hb]
  have hid : d * (S.card * ((S.card : ℝ) + b) - 2 * t * (q * S.card) + d * t ^ 2) =
      2 * (S.card : ℝ) * (D - S.card) := by
    rw [hD]
    linarith only [congrArg (fun x : ℝ => x ^ 2) ht, congrArg (fun x : ℝ => x * (q * S.card)) ht,
      congrArg (fun x : ℝ => x * (S.card : ℝ) ^ 2) h.dim]
  constructor
  · apply pos_of_mul_pos_right _ hd0.le
    rw [hid]
    exact mul_pos (by positivity) (sub_pos.mpr hs')
  · apply le_of_mul_le_mul_left _ hd0
    rw [hid, hD]
    linarith only [sq_nonneg ((S.card : ℝ) - d * b / 4)]

lemma deviation_identities {U : M d} {b t ℓ : ℝ} (hb : 0 < b) (ht : d * t = trace U)
    (T : M d) (hT : T = b⁻¹ • centered U ℓ) :
    b ^ 2 * trace (T * T) = trace (centered U t * centered U t) + d * (t - ℓ) ^ 2 ∧
      b * trace T = d * (t - ℓ) := by
  rw [hT, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, centered_trace, centered_trace,
    centered, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, ← ht]
  constructor <;> field_simp <;> ring

lemma subframe_rank_arith {d q b a n A V τ ℓ t r : ℝ}
    (hq : 15 ≤ q) (hd : d = q ^ 2 - 2) (hb : 0 < b) (hn : 1 < n)
    (hr : 1 ≤ r)
    (ha : d * a ^ 2 ≤ 21 / 20 * n * (n - 1))
    (hA : A ≤ d * b ^ 2 / 8)
    (hV : b ^ 2 * V = A + d * (t - ℓ) ^ 2)
    (ht : b * τ = d * (t - ℓ))
    (hl : 19 / 20 * q ^ 2 * r ≤ 3 * (r + 2) * V)
    (hτ : τ ^ 2 ≤ r * V)
    (hoff : n * (n - 1) * (t - ℓ) ^ 2 ≤ a ^ 2 * A) :
    r < 2 ∧ V ≤ 13 / 100 * q ^ 2 := by
  have hd' : 223 ≤ d := by nlinarith
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n * (n - 1) := mul_pos (by linarith) (by linarith)
  have hgap : d * (t - ℓ) ^ 2 ≤ 21 / 20 * (d * b ^ 2 / 8) := by
    apply le_of_mul_le_mul_left _ hn0
    linarith only [mul_le_mul_of_nonneg_left hoff hd0.le,
      mul_le_mul_of_nonneg_left hA (mul_nonneg hd0.le (sq_nonneg a)),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ d * b ^ 2 / 8 by positivity)]
  apply force_rank_one hr hd' hq hl
  · apply le_of_mul_le_mul_left _ (show 0 < b ^ 2 by positivity)
    linarith only [hA, hgap, hV, mul_le_mul_of_nonneg_right (show d ≤ q ^ 2 by linarith)
      (sq_nonneg b)]
  · apply le_of_mul_le_mul_left _ (show 0 < b ^ 2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hA hd0.le, congrArg (fun x : ℝ => x * d) hV,
      congrArg (fun x : ℝ => x ^ 2) ht, mul_le_mul_of_nonneg_left hτ (sq_nonneg b),
      mul_le_mul_of_nonneg_right (show d ≤ q ^ 2 by linarith)
        (show 0 ≤ d * b ^ 2 by positivity)]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

def subsetCongruence (v : Fin n → V d) (S : Finset (Fin n)) (b z : ℝ) : Prop :=
  ∀ i j, ∃ t : ℤ, v i ⬝ᵥ (subsetOp v S *ᵥ v j) - z * (v i ⬝ᵥ v j) = b * t

lemma subset_nearest (h : Frame v q) {S : Finset (Fin n)} {b z t : ℝ}
    (hc : subsetCongruence v S b z) (k : ℤ)
    (hnear : ∀ j : ℤ, |t - (z + b * k)| ≤ |t - (z + b * j)|) :
    n * ((n : ℝ) - 1) * (t - (z + b * k)) ^ 2 ≤
      ∑ j, ∑ i, (v i ⬝ᵥ (centered (subsetOp v S) t *ᵥ v j)) ^ 2 := by
  let r := (t - (z + b * k)) ^ 2
  have hentry (i j : Fin n) (hij : i ≠ j) :
      r ≤ (v i ⬝ᵥ (centered (subsetOp v S) t *ᵥ v j)) ^ 2 := by
    obtain ⟨u, hu⟩ := hc i j
    rw [centered_eval]
    unfold r
    rcases sq_eq_one_iff.mp (h.off i j hij) with hg | hg
    · rw [hg] at hu ⊢
      rw [show v i ⬝ᵥ (subsetOp v S *ᵥ v j) - t * 1 =
        -(t - (z + b * u)) by linarith only [hu], neg_sq]
      exact sq_le_sq.mpr (hnear u)
    · rw [hg] at hu ⊢
      rw [show v i ⬝ᵥ (subsetOp v S *ᵥ v j) - t * -1 =
        t - (z + b * ((-u : ℤ) : ℝ)) by push_cast; linarith only [hu]]
      exact sq_le_sq.mpr (hnear (-u))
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

lemma subframe_integral (h : Frame v q) (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ))
    {S : Finset (Fin n)} {b z : ℝ} (hb : 0 < b) (hc : subsetCongruence v S b z)
    (k : ℤ) (i j : Fin n) :
    ∃ a : ℤ, v j ⬝ᵥ ((b⁻¹ • centered (subsetOp v S) (z + b * k)) *ᵥ v i) = a := by
  obtain ⟨u, hu⟩ := hc j i
  obtain ⟨g, hg⟩ := gram_odd h hQ j i
  refine ⟨u - k * (1 + 2 * g), ?_⟩
  rw [scaled_eval, centered_eval, hg]
  rw [hg] at hu
  push_cast
  field_simp
  linarith only [hu]

theorem subset_rank (h : Frame v q) {D b z : ℝ} (hq : 15 ≤ q)
    (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ)) (hb : b = q ^ 2 - 1)
    (hD : D = d * (q ^ 2 - 1) / 2) (hdense : 99999 * D ≤ 100000 * n)
    (S : Finset (Fin n)) (hs : 0 < (S.card : ℝ)) (hs' : (S.card : ℝ) < n)
    (hc : subsetCongruence v S b z) :
    ∃ (k : ℤ) (T : M d), T = b⁻¹ • centered (subsetOp v S) (z + b * k) ∧
      Tᵀ = T ∧ T.rank = 1 ∧ trace (T * T) ≤ 13 / 100 * q ^ 2 ∧
      ∀ i j, ∃ a : ℤ, v j ⬝ᵥ (T *ᵥ v i) = a := by
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
  let t := q * S.card / d
  let a := q * (q ^ 2 - 1) / 2
  let μ := (n : ℝ) * q / d
  have ht : d * t = q * S.card := by unfold t; field_simp
  have hμ : d * μ = n * q := by unfold μ; field_simp
  obtain ⟨hn0, _, _, _, _, ha⟩ := dense_parameters h hq hD (a := a) rfl hμ hdense
  have hn' : 1 < (n : ℝ) := by
    have hs0 : 1 ≤ S.card := by exact (show 0 < S.card by exact_mod_cast hs)
    linarith [show 1 ≤ (S.card : ℝ) by exact_mod_cast hs0]
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  have hb0 : 0 < b := by rw [hb]; exact positive_b h
  obtain ⟨k, hnear⟩ := nearest_progression b z t hb0
  let ℓ := z + b * k
  let U := subsetOp v S
  let T := b⁻¹ • centered U ℓ
  have hu : Uᵀ = U := symmetric_combine _ _
  have hT : Tᵀ = T := by rw [show T = _ from rfl, transpose_smul, centered_sym hu]
  have hint := subframe_integral h hQ hb0 hc k
  have huc : d * t = trace U := ht.trans (subframe_stats h S).1.symm
  obtain ⟨hV, hτ⟩ := deviation_identities hb0 huc T (ℓ := ℓ) rfl
  obtain ⟨hA0, hA⟩ := subframe_variance h (D := D) hb (by rw [hb, hD]) S hs
    (by linarith [absolute_bound h]) ht
  have hne : T ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, trace_zero, mul_zero] at hV
    change 0 < trace (centered U t * centered U t) at hA0
    linarith only [hA0, hV, mul_nonneg hd0.le (sq_nonneg (t - ℓ))]
  have hlow := dense_integral_rank h hq hD hdense hT hne hint
  have hr : 1 ≤ (T.rank : ℝ) := by exact_mod_cast (show 1 ≤ T.rank from rank_positive hT hne)
  have hf := frobenius h j (centered U t)
  rw [centered_sym hu] at hf
  have hoff := (subset_nearest h hc k hnear).trans hf
  obtain ⟨hr2, htr⟩ := subframe_rank_arith hq h.dim hb0 hn' hr ha hA hV hτ hlow
    (rank_trace_sq hT) hoff
  exact ⟨k, T, rfl, hT, by
    have hr' : T.rank < 2 := by exact_mod_cast hr2
    have := rank_positive hT hne
    omega, htr, hint⟩

lemma rank_one_factor {T : M d} (hs : Tᵀ = T) (hr : T.rank = 1) :
    ∃ w : V d, w ≠ 0 ∧ (T = proj w ∨ T = -proj w) := by
  classical
  obtain ⟨U, t, hu, he, hcard⟩ := spectral_data hs
  rw [hr, Fintype.card_subtype] at hcard
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard.symm
  have hk' : k ∈ Finset.univ.filter (fun i => t i ≠ 0) := by rw [hk]; simp
  have htk : t k ≠ 0 := (Finset.mem_filter.mp hk').2
  have hent (i j : Fin d) : T i j = t k * U i k * U j k := by
    rw [he, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · ring
    intro l _ hl
    have htl : t l = 0 := by
      by_contra hne
      have hh : l ∈ Finset.univ.filter (fun i => t i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
      rw [hk, Finset.mem_singleton] at hh
      exact hl hh
    rw [htl]; ring
  let w : V d := fun i => Real.sqrt |t k| * U i k
  have hcase : T = proj w ∨ T = -proj w := by
    have hsqrt := Real.sq_sqrt (abs_nonneg (t k))
    rcases lt_or_gt_of_ne htk with ht | ht
    · right
      ext i j
      rw [hent, Matrix.neg_apply, proj, vecMulVec_apply]
      rw [abs_of_neg ht] at hsqrt
      unfold w; rw [abs_of_neg ht]
      linarith only [congrArg (fun x : ℝ => x * U i k * U j k) hsqrt]
    · left
      ext i j
      rw [hent, proj, vecMulVec_apply]
      rw [abs_of_pos ht] at hsqrt
      unfold w; rw [abs_of_pos ht]
      linarith only [congrArg (fun x : ℝ => x * U i k * U j k) hsqrt]
  refine ⟨w, ?_, hcase⟩
  intro hw
  have hz : proj w = 0 := by ext i j; simp [hw, proj, vecMulVec_apply]
  have hT : T = 0 := by rcases hcase with h | h <;> simp [h, hz]
  rw [hT, rank_zero] at hr
  contradiction

end Gerzon.Congruences.RealFrame


namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma integer_square_gap {x y : ℝ} (hx : ∃ a : ℤ, x = a) (hy : ∃ a : ℤ, y = a)
    (h : x ^ 2 = y ^ 2 + 1) : x ^ 2 = 1 ∧ y ^ 2 = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab : (a : ℤ) ^ 2 = b ^ 2 + 1 := by exact_mod_cast h
  have ha : |b| < |a| := by
    apply lt_of_not_ge
    intro hh
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, sq_abs] at hsq
    omega
  have hle : |b| + 1 ≤ |a| := by omega
  have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ |b| + 1 by positivity) hle 2
  rw [sq_abs, add_sq, sq_abs] at hsq
  have hb : |b| = 0 := by nlinarith [abs_nonneg b]
  have hb' := abs_eq_zero.mp hb
  rw [hb'] at h ⊢
  norm_num at h ⊢
  exact h

lemma subset_moment (v : Fin n → V d) (S : Finset (Fin n)) (w : V d) :
    w ⬝ᵥ (subsetOp v S *ᵥ w) = ∑ i ∈ S, (v i ⬝ᵥ w) ^ 2 := by
  rw [← tr_outer_mul, trace_mul_comm, subsetOp, tr_combine_mul]
  simp only [outer_mul_vec, dotProduct_smul, smul_eq_mul, dotProduct_comm w (v _),
    ite_mul, one_mul, zero_mul, ← sq, ← Finset.sum_filter]
  simp

lemma factor_dual (h : Frame v q) {D : ℝ} (hq : 15 ≤ q)
    (hD : D = d * (q ^ 2 - 1) / 2) (hdense : 99999 * D ≤ 100000 * n)
    {T : M d} (htr : trace (T * T) ≤ 13 / 100 * q ^ 2)
    (hint : ∀ i j, ∃ z : ℤ, v j ⬝ᵥ (T *ᵥ v i) = z) {w : V d}
    (hw : w ≠ 0) (hcase : T = proj w ∨ T = -proj w) :
    ∀ i, ∃ z : ℤ, v i ⬝ᵥ w = z := by
  apply small_dual_factor h hq hD hdense w hw
  · rcases hcase with hh | hh <;>
      simpa only [hh, neg_mul_neg, proj, tr_outer_pair, sq] using htr
  intro i j
  obtain ⟨z, hz⟩ := hint i j
  rcases hcase with hh | hh
  · rw [hh, proj, outer_mul_vec, dotProduct_smul, smul_eq_mul, dotProduct_comm w] at hz
    exact ⟨z, hz⟩
  · rw [hh, ← tr_outer_mul, Matrix.mul_neg, trace_neg, proj, tr_outer_pair] at hz
    rw [dotProduct_comm w] at hz
    exact ⟨-z, by push_cast; linarith only [hz]⟩

lemma undo_centering {U T : M d} {b ℓ : ℝ} (hb : 0 < b)
    (ht : T = b⁻¹ • centered U ℓ) :
    U = ℓ • (1 : M d) + b • T := by
  rw [ht, smul_smul, mul_inv_cancel₀ hb.ne', one_smul, centered]
  rw [add_comm, sub_add_cancel]

lemma classify_positive (h : Frame v q) (S : Finset (Fin n))
    (hs : 0 < (S.card : ℝ)) (hs' : (S.card : ℝ) < n)
    {b ℓ : ℝ} (hb : b = q ^ 2 - 1) {w : V d}
    (hint : ∀ i, ∃ z : ℤ, v i ⬝ᵥ w = z)
    (hu : subsetOp v S = ℓ • (1 : M d) + b • proj w) :
    w ⬝ᵥ w = q / 3 ∧ (S.card : ℝ) = q ^ 2 * b / 6 ∧ ℓ = b * q / 6 ∧
    ∀ i, (v i ⬝ᵥ w) ^ 2 = if i ∈ S then 1 else 0 := by
  obtain ⟨ht, _, he⟩ := subframe_stats h S
  have hb0 : 0 < b := by rw [hb]; exact positive_b h
  have hs0 : 0 < S.card := by exact_mod_cast hs
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hs0
  have hcompl : ∃ j, j ∉ S := by
    by_contra! hfull
    have : S = Finset.univ := Finset.eq_univ_of_forall hfull
    simp [this] at hs'
  obtain ⟨j, hj⟩ := hcompl
  have hpair (l : Fin n) : ℓ * q + b * (v l ⬝ᵥ w) ^ 2 =
      b * (if l ∈ S then 1 else 0) + S.card := by
    have hv := he l
    rw [hu, add_mulVec, dotProduct_add, scaled_eval, scaled_eval, one_mulVec, h.diag,
      eval_proj, ← hb] at hv
    exact hv
  have hi' := hpair i
  have hj' := hpair j
  rw [if_pos hi] at hi'
  rw [if_neg hj] at hj'
  have hgap : (v i ⬝ᵥ w) ^ 2 = (v j ⬝ᵥ w) ^ 2 + 1 := by
    apply mul_left_cancel₀ hb0.ne'; linarith only [hi', hj']
  have hwj := (integer_square_gap (hint i) (hint j) hgap).2
  rw [hwj] at hj'
  have hsℓ : (S.card : ℝ) = ℓ * q := by linarith only [hj']
  have hℓ : ℓ ≠ 0 := by intro hh; rw [hh, zero_mul] at hsℓ; linarith
  have hp (l : Fin n) : (v l ⬝ᵥ w) ^ 2 = if l ∈ S then 1 else 0 := by
    apply mul_left_cancel₀ hb0.ne'; linarith only [hpair l, hsℓ]
  rw [hu, trace_add, trace_smul, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul, proj, tr_outer, hsℓ, h.dim] at ht
  have hx : b * (w ⬝ᵥ w) = 2 * ℓ := by linarith only [ht]
  have hm := subset_moment v S w
  rw [hu, add_mulVec, dotProduct_add, scaled_eval, scaled_eval, one_mulVec, eval_proj] at hm
  have hsum : (∑ l ∈ S, (v l ⬝ᵥ w) ^ 2) = S.card := by
    calc
      _ = ∑ _l ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun l hmem => by rw [hp, if_pos hmem]
      _ = _ := by simp
  rw [hsum, hsℓ] at hm
  have hnorm : w ⬝ᵥ w = q / 3 := by
    apply mul_left_cancel₀ hℓ
    linarith only [hm, congrArg (fun x => x * (w ⬝ᵥ w)) hx]
  rw [hnorm] at hx
  exact ⟨hnorm, by linarith only [hsℓ, congrArg (fun x => x * q) hx],
    by linarith only [hx], hp⟩

lemma classify_negative (h : Frame v q) (S : Finset (Fin n))
    (hs : 0 < (S.card : ℝ)) (hs' : (S.card : ℝ) < n)
    {b ℓ : ℝ} (hb : b = q ^ 2 - 1) {w : V d} (hw : w ≠ 0)
    (hint : ∀ i, ∃ z : ℤ, v i ⬝ᵥ w = z)
    (hu : subsetOp v S = ℓ • (1 : M d) - b • proj w) :
    w ⬝ᵥ w = q / 3 ∧ (S.card : ℝ) = (q ^ 2 - 3) * b / 3 ∧ ℓ = b * q / 3 ∧
    ∀ i, (v i ⬝ᵥ w) ^ 2 = 1 - if i ∈ S then 1 else 0 := by
  obtain ⟨ht, _, he⟩ := subframe_stats h S
  have hb0 : 0 < b := by rw [hb]; exact positive_b h
  have hs0 : 0 < S.card := by exact_mod_cast hs
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hs0
  have hcompl : ∃ j, j ∉ S := by
    by_contra! hfull
    have : S = Finset.univ := Finset.eq_univ_of_forall hfull
    simp [this] at hs'
  obtain ⟨j, hj⟩ := hcompl
  have hpair (l : Fin n) : ℓ * q - b * (v l ⬝ᵥ w) ^ 2 =
      b * (if l ∈ S then 1 else 0) + S.card := by
    have hv := he l
    rw [hu, sub_mulVec, dotProduct_sub, scaled_eval, scaled_eval, one_mulVec, h.diag,
      eval_proj, ← hb] at hv
    exact hv
  have hi' := hpair i
  have hj' := hpair j
  rw [if_pos hi] at hi'
  rw [if_neg hj] at hj'
  have hgap : (v j ⬝ᵥ w) ^ 2 = (v i ⬝ᵥ w) ^ 2 + 1 := by
    apply mul_left_cancel₀ hb0.ne'; linarith only [hi', hj']
  have hwi := (integer_square_gap (hint j) (hint i) hgap).2
  rw [hwi] at hi'
  have hsℓ : (S.card : ℝ) = ℓ * q - b := by linarith only [hi']
  have hp (l : Fin n) : (v l ⬝ᵥ w) ^ 2 = 1 - if l ∈ S then 1 else 0 := by
    apply mul_left_cancel₀ hb0.ne'; linarith only [hpair l, hsℓ]
  rw [hu, trace_sub, trace_smul, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul, proj, tr_outer, hsℓ, h.dim] at ht
  have hm := subset_moment v S w
  rw [hu, sub_mulVec, dotProduct_sub, scaled_eval, scaled_eval, one_mulVec, eval_proj] at hm
  have hsum : (∑ l ∈ S, (v l ⬝ᵥ w) ^ 2) = 0 :=
    Finset.sum_eq_zero fun l hmem => by rw [hp, if_pos hmem, sub_self]
  rw [hsum] at hm
  have hx : b * (w ⬝ᵥ w) = ℓ := by
    apply mul_right_cancel₀ (dot_pos hw).ne'
    linarith only [hm]
  have hℓ : ℓ = b * q / 3 := by linarith only [ht, hx]
  have hnorm : w ⬝ᵥ w = q / 3 := by
    apply mul_left_cancel₀ hb0.ne'; linarith only [hℓ, hx]
  exact ⟨hnorm, by rw [hsℓ, hℓ]; ring, hℓ, hp⟩


/-- §10.4. Explicit finite version of Theorem 10.4. The hypothesis k=o(q⁴)
implies the numeric threshold for all sufficiently large q. The congruence
on z is expressed by an integer k such that ℓ = z + b k. -/
theorem subset_classification (h : Frame v q) {D b z : ℝ} (hq : 15 ≤ q)
    (hQ : ∃ z : ℤ, q = 1 + 2 * (z : ℝ)) (hb : b = q ^ 2 - 1)
    (hD : D = d * (q ^ 2 - 1) / 2) (hdense : 99999 * D ≤ 100000 * n)
    (S : Finset (Fin n)) (hs : 0 < (S.card : ℝ)) (hs' : (S.card : ℝ) < n)
    (hc : subsetCongruence v S b z) :
    ∃ (w : V d) (k : ℤ), w ⬝ᵥ w = q / 3 ∧ (∀ i, ∃ a : ℤ, v i ⬝ᵥ w = a) ∧
      (((S.card : ℝ) = q ^ 2 * b / 6 ∧ z + b * k = b * q / 6 ∧
        subsetOp v S = (b * q / 6) • (1 : M d) + b • proj w ∧
        ∀ i, (v i ⬝ᵥ w) ^ 2 = if i ∈ S then 1 else 0) ∨
       ((S.card : ℝ) = (q ^ 2 - 3) * b / 3 ∧ z + b * k = b * q / 3 ∧
        subsetOp v S = (b * q / 3) • (1 : M d) - b • proj w ∧
        ∀ i, (v i ⬝ᵥ w) ^ 2 = 1 - if i ∈ S then 1 else 0)) := by
  obtain ⟨k, T, hT, hsym, hr, htr, hint⟩ := subset_rank h hq hQ hb hD hdense S hs hs' hc
  obtain ⟨w, hw, hcase⟩ := rank_one_factor hsym hr
  have hd := factor_dual h hq hD hdense htr hint hw hcase
  have hu := undo_centering (by rw [hb]; exact positive_b h) hT
  rcases hcase with hp | hn
  · rw [hp] at hu
    obtain ⟨hnorm, hsize, hℓ, hpair⟩ := classify_positive h S hs hs' hb hd hu
    rw [hℓ] at hu
    exact ⟨w, k, hnorm, hd, Or.inl ⟨hsize, hℓ, hu, hpair⟩⟩
  · rw [hn, smul_neg, ← sub_eq_add_neg] at hu
    obtain ⟨hnorm, hsize, hℓ, hpair⟩ := classify_negative h S hs hs' hb hw hd hu
    rw [hℓ] at hu
    exact ⟨w, k, hnorm, hd, Or.inr ⟨hsize, hℓ, hu, hpair⟩⟩

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame

/-- The finite cutoff above follows as soon as k ≤ q⁴/10⁶. -/
lemma density_from_q4 {d n : ℕ} {v : Fin n → V d} {q D : ℝ}
    (h : Frame v q) (hD : D = d * (q ^ 2 - 1) / 2)
    (hk : D - n ≤ q ^ 4 / 1000000) : 99999 * D ≤ 100000 * (n : ℝ) := by
  have hl : q ^ 4 ≤ 10 * D := by
    rw [hD, h.dim]
    have hq2 : 9 ≤ q ^ 2 := by nlinarith [h.hq]
    linarith only [sq_nonneg (q ^ 2 - 9), hq2]
  linarith only [hl, hk]

/-- Direct quantifier form of the implication from k=o(q⁴), uniform in S.
The exact conclusions are those of subset_classification. -/
theorem subset_eventually {d n : ℕ → ℕ} {q D : ℕ → ℝ}
    (v : ∀ i, Fin (n i) → V (d i)) (h : ∀ i, Frame (v i) (q i))
    (hQ : ∀ i, ∃ z : ℤ, q i = 1 + 2 * (z : ℝ))
    (hD : ∀ i, D i = d i * (q i ^ 2 - 1) / 2)
    (hlarge : ∀ R : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → R ≤ q i)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → D i - n i ≤ ε * q i ^ 4) :
    ∃ N : ℕ, ∀ i, N ≤ i → ∀ (S : Finset (Fin (n i))) (z b : ℝ),
      b = q i ^ 2 - 1 → 0 < (S.card : ℝ) → (S.card : ℝ) < n i →
      subsetCongruence (v i) S b z →
      ∃ (w : V (d i)) (k : ℤ), w ⬝ᵥ w = q i / 3 ∧
        (∀ j, ∃ a : ℤ, v i j ⬝ᵥ w = a) ∧
        (((S.card : ℝ) = q i ^ 2 * b / 6 ∧ z + b * k = b * q i / 6 ∧
          subsetOp (v i) S = (b * q i / 6) • (1 : M (d i)) + b • proj w ∧
          ∀ j, (v i j ⬝ᵥ w) ^ 2 = if j ∈ S then 1 else 0) ∨
         ((S.card : ℝ) = (q i ^ 2 - 3) * b / 3 ∧ z + b * k = b * q i / 3 ∧
          subsetOp (v i) S = (b * q i / 3) • (1 : M (d i)) - b • proj w ∧
          ∀ j, (v i j ⬝ᵥ w) ^ 2 = 1 - if j ∈ S then 1 else 0)) := by
  obtain ⟨N₁, h₁⟩ := hlarge 15
  obtain ⟨N₂, h₂⟩ := hsmall (1 / 1000000) (by norm_num)
  refine ⟨max N₁ N₂, ?_⟩
  intro i hi S z b hb hs hs' hc
  have he := h₂ i (by omega)
  have hdense := density_from_q4 (h i) (hD i) (by linarith only [he])
  exact subset_classification (h i) (h₁ i (by omega)) (hQ i) hb (hD i) hdense S hs hs' hc

end Gerzon.Congruences.RealFrame


namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

lemma trace_sq_zero {B : M d} (hs : Bᵀ = B) (ht : trace (B * B) = 0) : B = 0 := by
  have he (i j : Fin d) : B j i = B i j := congrArg (fun A => A i j) hs
  have hh (i j : Fin d) : 0 ≤ B i j * B j i := by rw [he]; exact mul_self_nonneg _
  simp only [trace, diag_apply, mul_apply] at ht
  ext i j
  have hi := Finset.single_le_sum (s := Finset.univ)
    (f := fun k => ∑ l, B k l * B l k) (fun k _ => Finset.sum_nonneg fun l _ => hh k l)
    (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s := Finset.univ)
    (f := fun l => B i l * B l i) (fun l _ => hh i l) (Finset.mem_univ j)
  have hsq := hj.trans hi
  rw [ht] at hsq
  change B i j * B j i ≤ 0 at hsq
  rw [he i j] at hsq
  rw [Matrix.zero_apply]
  exact (mul_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _))).elim id id

theorem tight_frame (h : Frame v q) (hn : (n : ℝ) = d * (q ^ 2 - 1) / 2) :
    frameOp v = (q * (q ^ 2 - 1) / 2) • (1 : M d) := by
  let a := q * (q ^ 2 - 1) / 2
  have hμ : d * a = n * q := by unfold a; rw [hn]; ring
  have hv := shifted_variance h (k := 0) (by linarith) hμ a
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.hq, h.dim]
  have ht : trace (shiftF v a * shiftF v a) = 0 := by
    apply mul_left_cancel₀ hd0.ne'
    change d * trace ((frameOp v - a • (1 : M d)) * (frameOp v - a • (1 : M d))) = _
    rw [hv]; ring
  exact sub_eq_zero.mp (trace_sq_zero (shift_symm _ _) ht)

lemma tight_ternary (h : Frame v q) (hn : (n : ℝ) = d * (q ^ 2 - 1) / 2)
    (w : V d) (hw : w ⬝ᵥ w = q / 3) (hint : ∀ i, ∃ a : ℤ, v i ⬝ᵥ w = a) :
    (∑ i, (v i ⬝ᵥ w) ^ 2) = q ^ 2 * (q ^ 2 - 1) / 6 ∧
    ∀ i, (v i ⬝ᵥ w) ^ 2 = 0 ∨ (v i ⬝ᵥ w) ^ 2 = 1 := by
  have hs : (∑ i, (v i ⬝ᵥ w) ^ 2) = q ^ 2 * (q ^ 2 - 1) / 6 := by
    rw [← gram_form, tight_frame h hn, scaled_eval, one_mulVec, hw]
    ring
  refine ⟨hs, fun j => ?_⟩
  have h4 := dual_fourth_moment h w
  rw [hw] at h4
  have hnon (i : Fin n) : 0 ≤ (v i ⬝ᵥ w) ^ 4 - (v i ⬝ᵥ w) ^ 2 := by
    by_cases hz : v i ⬝ᵥ w = 0
    · simp [hz]
    obtain ⟨z, hz'⟩ := hint i
    have h1 := multiple_sq (m := 1) hz ⟨z, by rw [one_mul, hz']⟩
    nlinarith [mul_nonneg (sq_nonneg (v i ⬝ᵥ w)) (sub_nonneg.mpr h1)]
  have hj := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => (v i ⬝ᵥ w) ^ 4 - (v i ⬝ᵥ w) ^ 2)
    (fun i _ => hnon i) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib, hs] at hj
  have he : (v j ⬝ᵥ w) ^ 2 * ((v j ⬝ᵥ w) ^ 2 - 1) = 0 := by
    linarith only [hj, h4, hnon j]
  rcases mul_eq_zero.mp he with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma support_polarization (h : Frame v q) (S : Finset (Fin n)) (w : V d)
    (hw : w ⬝ᵥ w = q / 3)
    (hs : (S.card : ℝ) = q ^ 2 * (q ^ 2 - 1) / 6)
    (hi : ∀ i ∈ S, (v i ⬝ᵥ w) ^ 2 = 1) :
    subsetOp v S = ((q ^ 2 - 1) * q / 6) • (1 : M d) + (q ^ 2 - 1) • proj w := by
  let b := q ^ 2 - 1
  let ℓ := b * q / 6
  let U := subsetOp v S
  let V' := U - b • proj w
  have hu : Uᵀ = U := symmetric_combine _ _
  have hsym : V'ᵀ = V' := by simp only [V', transpose_sub, hu, transpose_smul, symmetric_proj]
  obtain ⟨htr, htr2, _⟩ := subframe_stats h S
  have hcross : trace (proj w * U) = S.card := by
    rw [proj, tr_outer_mul, subset_moment]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl hi
      _ = _ := by simp
  have hprod : trace (U * proj w) = S.card := (trace_mul_comm _ _).trans hcross
  have hpp : trace (proj w * proj w) = (q / 3) ^ 2 := by rw [proj, tr_outer_pair, hw, sq]
  have hp : trace (proj w) = q / 3 := by rw [proj, tr_outer, hw]
  have hz : trace (centered V' ℓ * centered V' ℓ) = 0 := by
    rw [centered_trace]
    change trace U = _ at htr
    change trace (U * U) = _ at htr2
    simp only [V', sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      smul_eq_mul, hcross, hprod, hpp, hp, htr, htr2, hs, h.dim]
    unfold ℓ b
    ring
  have hz' := trace_sq_zero (centered_sym hsym ℓ) hz
  have hsub : U - b • proj w = ℓ • (1 : M d) := sub_eq_zero.mp hz'
  exact (sub_eq_iff_eq_add.mp hsub)

/-- Equality case after Theorem 10.4. No lower bound q ≥ 15 is needed. -/
theorem tight_dual_partition (h : Frame v q) (hn : (n : ℝ) = d * (q ^ 2 - 1) / 2)
    (w : V d) (hw : w ⬝ᵥ w = q / 3) (hint : ∀ i, ∃ a : ℤ, v i ⬝ᵥ w = a) :
    ∃ S : Finset (Fin n),
      (S.card : ℝ) = q ^ 2 * (q ^ 2 - 1) / 6 ∧
      ((Sᶜ).card : ℝ) = (q ^ 2 - 3) * (q ^ 2 - 1) / 3 ∧
      (∀ i, (v i ⬝ᵥ w) ^ 2 = if i ∈ S then 1 else 0) ∧
      subsetOp v S = ((q ^ 2 - 1) * q / 6) • (1 : M d) + (q ^ 2 - 1) • proj w ∧
      subsetOp v Sᶜ = ((q ^ 2 - 1) * q / 3) • (1 : M d) - (q ^ 2 - 1) • proj w := by
  classical
  obtain ⟨hs, hz⟩ := tight_ternary h hn w hw hint
  let S := Finset.univ.filter fun i => (v i ⬝ᵥ w) ^ 2 = 1
  have he (i : Fin n) : (v i ⬝ᵥ w) ^ 2 = if i ∈ S then 1 else 0 := by
    rcases hz i with h0 | h1
    · have hnot : i ∉ S := fun hi => zero_ne_one (h0.symm.trans (Finset.mem_filter.mp hi).2)
      rw [if_neg hnot, h0]
    · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
      rw [if_pos hmem, h1]
  have hsize : (S.card : ℝ) = q ^ 2 * (q ^ 2 - 1) / 6 := by
    rw [← hs]
    simp only [he, ← Finset.sum_filter]
    simp
  have hsize' : ((Sᶜ).card : ℝ) = (q ^ 2 - 3) * (q ^ 2 - 1) / 3 := by
    have hc : ((Sᶜ).card : ℝ) + S.card = n := by
      exact_mod_cast (show (Sᶜ).card + S.card = n by simp)
    rw [h.dim] at hn
    linarith only [hc, hn, hsize]
  have hu := support_polarization h S w hw hsize (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨S, hsize, hsize', he, hu, ?_⟩
  have hall : subsetOp v Sᶜ + subsetOp v S = frameOp v := by
    simp only [subsetOp, frameOp, combine, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  have hv := eq_sub_of_add_eq hall
  rw [hu, tight_frame h hn] at hv
  rw [hv, ← sub_sub, ← sub_smul]
  rw [show q * (q ^ 2 - 1) / 2 - (q ^ 2 - 1) * q / 6 = (q ^ 2 - 1) * q / 3 by ring]

end Gerzon.Congruences.RealFrame


namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

/-- §11.3. If removing h representatives from a tight frame leaves v,
then the error matrix is the negative Gram product of the deleted columns.
For h=1 this gives the displayed rank-one correction. -/
theorem deleted_residual {h : ℕ} (y : Fin h → V d) {a : ℝ}
    (hfull : frameOp v + frameOp y = a • (1 : M d)) (i j : Fin n) :
    (∑ r, (v i ⬝ᵥ v r) * (v r ⬝ᵥ v j)) - a * (v i ⬝ᵥ v j) =
      - ∑ l, (v i ⬝ᵥ y l) * (v j ⬝ᵥ y l) := by
  have he : shiftF v a = - shiftF y 0 := by
    rw [shiftF, shiftF, zero_smul, sub_zero, ← hfull, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [← shift_eval, he, ← tr_outer_mul, Matrix.mul_neg, trace_neg, tr_outer_mul,
      shift_eval, zero_mul, sub_zero]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ => by rw [dotProduct_comm (y l)])

theorem no_scalar_after_deletion (h : Frame v q) {Q : ℤ} (hQ : q = (Q : ℝ))
    (hn : (n : ℝ) + 1 = d * (q ^ 2 - 1) / 2)
    {m : ℝ} (hm : (q ^ 2 - 1) / 2 ≤ m) (z : ℝ) :
    ¬scalarCongruence v m z := by
  intro hc
  have hd : 7 ≤ (d : ℝ) := by nlinarith [h.hq, h.dim]
  have hb : 8 ≤ q ^ 2 - 1 := by nlinarith [h.hq]
  have hD : 28 ≤ (d : ℝ) * (q ^ 2 - 1) / 2 := by
    linarith [mul_le_mul hd hb (by norm_num) (by positivity)]
  rcases scalar_congruence_gap h hQ hm hc hn with he | he <;> linarith

end Gerzon.Congruences.RealFrame
