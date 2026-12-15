import RankOneError
import CongruenceSubset
import Coordinates
import Mathlib.Tactic.FinCases

/-!
Connections between the matrix form of the congruence theorems, arbitrary
subspaces, deletion of columns, and the numerical observations in §§10–11.
-/
noncomputable section
namespace Gerzon.Congruences.RealFrame
open Matrix
variable {n d : ℕ} {q : ℝ} {v : Fin n → V d}

def gram (v : Fin n → V d) : M n := (Matrix.of v) * (Matrix.of v)ᵀ

lemma gram_entry (v : Fin n → V d) (i j) : gram v i j = v i ⬝ᵥ v j := rfl

lemma gram_error_entry (v : Fin n → V d) (z : ℝ) (i j : Fin n) :
    (gram v ^ 2 - z • gram v) i j = v i ⬝ᵥ (shiftF v z *ᵥ v j) := by
  rw [sq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, shift_eval]
  rfl

lemma scalar_matrix_iff (v : Fin n → V d) (m z : ℝ) :
    scalarCongruence v m z ↔
      ∀ i j, ∃ t : ℤ, (gram v ^ 2 - z • gram v) i j = m * t := by
  simp only [scalarCongruence, gram_error_entry, shift_eval]

theorem gram_range (v : Fin n → V d) : LinearMap.range (gram v).mulVecLin =
    LinearMap.range (Matrix.of v).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Matrix.of v)ᵀ *ᵥ x, mulVec_mulVec x (Matrix.of v) (Matrix.of v)ᵀ⟩
  · change (gram v).rank = (Matrix.of v).rank
    rw [gram, Matrix.rank_self_mul_transpose]

lemma gram_support (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    {z : V n} (hz : z ∈ LinearMap.range (gram v).mulVecLin) (hne : z ≠ 0) :
    n - 2 * D / 3 < ((Finset.univ.filter (fun i => z i ≠ 0)).card : ℝ) := by
  classical
  rw [gram_range] at hz
  obtain ⟨w, hw⟩ := hz
  have hzero : w ≠ 0 := by
    intro he
    rw [he, map_zero] at hw
    exact hne hw.symm
  have hbound := support_strict h hD (Finset.univ.filter fun i => z i = 0) w hzero
    (fun i hi => (congrFun hw i).trans (Finset.mem_filter.mp hi).2)
  have hcard := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
    (p := fun i => z i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have he : ((Finset.univ.filter (fun i => z i = 0)).card : ℝ) +
      ((Finset.univ.filter (fun i => z i ≠ 0)).card : ℝ) = n := by exact_mod_cast hcard
  linarith only [he,hbound]

open Gerzon.Geometry in
lemma subspace_rank (h : Frame v q) (S : Finset (Fin n)) (hs : 0 < S.card)
    (L : Submodule ℝ (V d)) (hl : ∀ i ∈ S, v i ∈ L) :
    S.card * q ^ 2 ≤ Module.finrank ℝ L * (S.card + (q ^ 2 - 1)) := by
  let y : ↥S → V d := fun i => v i.val
  have hq : 1 < q := by linarith [h.hq]
  have hx := unitFromScaled (d := Module.finrank ℝ (space y))
    (x := inSpan y) hq (fun i => by rw [inSpan_ip]; exact h.diag i)
    (fun i j hij => by
      rw [inSpan_ip]
      exact h.off i j (fun he => hij (Subtype.ext he)))
  have hdim : Module.finrank ℝ (space y) ≤ Module.finrank ℝ L := by
    rw [space, LinearEquiv.finrank_map_eq]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hl _ i.property
  have hd : (Module.finrank ℝ (space y) : ℝ) ≤ Module.finrank ℝ L := by exact_mod_cast hdim
  have hf := hx.frame
  rw [Fintype.card_coe] at hf
  have hq0 : 0 < q := by linarith
  have hs' : 0 < (S.card : ℝ) := by exact_mod_cast hs
  field_simp at hf
  rw [le_div_iff₀ (by positivity)] at hf
  have hbase : S.card * q ^ 2 ≤ Module.finrank ℝ (space y) * (S.card + (q ^ 2 - 1)) := by
    apply le_of_mul_le_mul_left _ hs'
    linarith only [hf]
  exact hbase.trans (mul_le_mul_of_nonneg_right hd (by linarith [positive_b h]))

theorem subspace_support (h : Frame v q) (S : Finset (Fin n)) (hs : 0 < S.card)
    (L : Submodule ℝ (V d)) (hl : ∀ i ∈ S, v i ∈ L)
    {j : ℕ} (hj : Module.finrank ℝ L + j = d) :
    S.card * q ^ 2 / (S.card + (q ^ 2 - 1)) ≤ (d : ℝ) - j ∧
    (S.card : ℝ) ≤ ((d : ℝ) - j) * (q ^ 2 - 1) / (j + 2) := by
  have hx := subspace_rank h S hs L hl
  have hc : (Module.finrank ℝ L : ℝ) + j = d := by exact_mod_cast hj
  rw [show (Module.finrank ℝ L : ℝ) = d - (j : ℝ) by linarith] at hx
  have hb := positive_b h
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr hx
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hx, congrArg (fun z : ℝ => z * S.card) h.dim]

theorem spans (h : Frame v q) {D : ℝ} (hD : D = d * (q ^ 2 - 1) / 2)
    (hn : 2 * D / 3 < n) : Submodule.span ℝ (Set.range v) = ⊤ := by
  let L := Submodule.span ℝ (Set.range v)
  have hd : 0 < (d : ℝ) := by nlinarith [h.hq, h.dim]
  have hb := positive_b h
  have hD0 : 0 < D := by rw [hD]; positivity
  have hn' : 0 < (n : ℝ) := by linarith
  have hs : 0 < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hn'
  have hx := subspace_rank h Finset.univ hs L (fun i _ => Submodule.subset_span (Set.mem_range_self i))
  rw [Finset.card_univ, Fintype.card_fin] at hx
  by_contra hne
  have hl := Submodule.finrank_lt (show L ≠ ⊤ from hne)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hl
  have hr : (Module.finrank ℝ L : ℝ) + 1 ≤ d := by exact_mod_cast hl
  linarith only [hx, mul_le_mul_of_nonneg_right hr (show 0 ≤ (n : ℝ) + (q ^ 2 - 1) by linarith),
    hD, hn, hb, congrArg (fun z : ℝ => z * n) h.dim]

lemma minor_of_rank (E : Matrix (Fin n) (Fin n) ℤ)
    (hr : (E.map (Int.castRingHom ℚ)).rank ≤ 1) (i j k l : Fin n) :
    E i j * E k l = E i l * E k j := by
  let A := E.map (Int.castRingHom ℚ)
  let a : Fin 2 → Fin n := ![i,k]
  let b : Fin 2 → Fin n := ![j,l]
  have hlt : A.cRank < Cardinal.aleph0 := Module.rank_lt_aleph0 _ _
  have hsub := Cardinal.toNat_le_toNat (A.cRank_submatrix_le a b) hlt
  rw [Matrix.cRank_toNat_eq_rank, Matrix.cRank_toNat_eq_rank] at hsub
  have hs : (A.submatrix a b).rank ≤ 1 := hsub.trans hr
  have hdet : (A.submatrix a b).det = 0 := by
    by_contra hne
    have htop := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hne))
    rw [Fintype.card_fin] at htop
    omega
  rw [Matrix.det_fin_two, sub_eq_zero] at hdet
  change (E i j : ℚ) * E k l = (E i l : ℚ) * E k j at hdet
  exact_mod_cast hdet

lemma nat_prime_divisor {p : ℕ} (hp : p.Prime) : primeDivisor p := by
  refine ⟨by exact_mod_cast hp.two_le, fun x y h => ?_⟩
  have hxy := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at hxy
  exact (hp.dvd_mul.mp hxy).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr

/-- Theorem 10.2 in the matrix language of the paper, with the conventional
rational rank and Nat.Coprime hypotheses. -/
theorem rank_one_matrix (h : Frame v q) {Q : ℤ} {p e : ℕ}
    (hQ : q = (Q : ℝ)) (hq : 11 ≤ Q) (hodd : Q % 2 = 1)
    (hp : p.Prime) (hpodd : 2 < p) (he : 0 < e)
    (hcop : Nat.Coprime (p ^ e) (Q * Q - 1).natAbs)
    {D a : ℝ} (hD : D = (d : ℝ) * (q ^ 2 - 1) / 2) (ha : a = q * (q ^ 2 - 1) / 2)
    (hm : (q ^ 2 - 1) / 2 ≤ (p : ℝ) ^ e) (E : Matrix (Fin n) (Fin n) ℤ)
    (hr : (E.map (Int.castRingHom ℚ)).rank ≤ 1)
    (herr : ∀ i j, ∃ t : ℤ, (gram v ^ 2 - a • gram v) i j =
      (E i j : ℝ) + (p : ℝ) ^ e * (t : ℝ)) :
    ((n : ℝ) = D ∨ (n : ℝ) + 1 = D ∨ (n : ℝ) < 63 / 64 * D) ∧
    ((n : ℝ) + 1 = D → oneMore v q) := by
  have hc : ¬ (p : ℤ) ∣ Q * Q - 1 := by
    intro hd
    have hx := Nat.dvd_gcd (dvd_pow_self p he.ne') (Int.natCast_dvd.mp hd)
    rw [hcop.gcd_eq_one] at hx
    exact hp.ne_one (Nat.dvd_one.mp hx)
  refine rank_one_error h (e := e) hQ hq hodd (nat_prime_divisor hp) (by exact_mod_cast hpodd)
    hc hD ha (by simpa using hm) (fun i j => E i j) (minor_of_rank E hr) ?_
  simpa only [gram_error_entry, Int.cast_pow, Int.cast_natCast] using herr

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {n d r N : ℕ} {q : ℝ} {w : Fin N → V d} {v : Fin n → V d}

theorem gram_tight (h : Frame v q) (hn : (n : ℝ) = d * (q ^ 2 - 1) / 2) :
    gram v ^ 2 = (q * (q ^ 2 - 1) / 2) • gram v := by
  apply sub_eq_zero.mp
  ext i j
  rw [gram_error_entry, shiftF, tight_frame h hn, sub_self, zero_mulVec,
    dotProduct_zero, Matrix.zero_apply]

lemma subframe (h : Frame w q) {f : Fin n → Fin N} (hf : Function.Injective f) :
    Frame (fun i => w (f i)) q :=
  ⟨h.hq, h.dim, fun _ => h.diag _, fun _ _ he => h.off _ _ (fun h' => he (hf h'))⟩

def retained (w : Fin N → V d) (e : Fin n ⊕ Fin r ≃ Fin N) : Fin n → V d :=
  fun i => w (e (.inl i))

def crossGram (w : Fin N → V d) (e : Fin n ⊕ Fin r ≃ Fin N) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j => w (e (.inl i)) ⬝ᵥ w (e (.inr j))

/-- Removing any r columns from an actual tight system produces a negative
Gram correction of rank at most r. The remaining vectors may be reordered. -/
theorem deletion (h : Frame w q) (hn : (N : ℝ) = d * (q ^ 2 - 1) / 2)
    (e : Fin n ⊕ Fin r ≃ Fin N) :
    let v := retained w e
    let U := crossGram w e
    let B := gram v ^ 2 - (q * (q ^ 2 - 1) / 2) • gram v
    Frame v q ∧ B = -(U * Uᵀ) ∧ B.rank ≤ r ∧ ∀ i j, U i j = 1 ∨ U i j = -1 := by
  intro v U B
  let y : Fin r → V d := fun j => w (e (.inr j))
  have hfull : frameOp v + frameOp y = (q * (q ^ 2 - 1) / 2) • (1 : M d) := by
    rw [← tight_frame h hn]
    unfold frameOp combine
    rw [← Equiv.sum_comp e (fun i => (1 : ℝ) • proj (w i)), Fintype.sum_sum_type]
    rfl
  have he : B = -(U * Uᵀ) := by
    ext i j
    unfold B
    rw [gram_error_entry, shift_eval, deleted_residual y hfull, Matrix.neg_apply, mul_apply]
    rfl
  refine ⟨subframe h (f := fun i => e (.inl i))
    (fun _ _ hij => Sum.inl.inj (e.injective hij)), he, ?_, ?_⟩
  · rw [he, ← Matrix.neg_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · intro i j
    exact sq_eq_one_iff.mp (h.off (e (.inl i)) (e (.inr j))
      (fun hh => Sum.inl_ne_inr (e.injective hh)))

theorem delete_one (h : Frame w q) {Q : ℤ} (hQ : q = (Q : ℝ))
    (hn : (N : ℝ) = d * (q ^ 2 - 1) / 2) (e : Fin n ⊕ Fin 1 ≃ Fin N) :
    let v := retained w e
    (∃ s : V n, (∀ i, s i = 1 ∨ s i = -1) ∧
      gram v ^ 2 - (q * (q ^ 2 - 1) / 2) • gram v = -(vecMulVec s s)) ∧
    ∀ z, ¬scalarCongruence v ((q ^ 2 - 1) / 2) z := by
  intro v
  obtain ⟨hv, he, _, hs⟩ := deletion h hn e
  refine ⟨⟨fun i => crossGram w e i 0, fun i => hs i 0, he.trans ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_one,
      vecMulVec_apply]
  · have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    have hn' : (n : ℝ) + 1 = N := by exact_mod_cast hc
    exact no_scalar_after_deletion hv hQ (hn'.trans hn) le_rfl

lemma tight_small_examples (h : Frame v q) (hn : (n : ℝ) = d * (q ^ 2 - 1) / 2)
    (w : V d) (hw : w ⬝ᵥ w = q / 3) (hint : ∀ i, ∃ a : ℤ, v i ⬝ᵥ w = a) :
    ∃ S : Finset (Fin n), (∀ i, (v i ⬝ᵥ w) ^ 2 = if i ∈ S then 1 else 0) ∧
      (q = 3 → S.card = 12 ∧ Sᶜ.card = 16) ∧
      (q = 5 → S.card = 100 ∧ Sᶜ.card = 176) := by
  obtain ⟨S, hs, hs', hu, _, _⟩ := tight_dual_partition h hn w hw hint
  refine ⟨S, hu, ?_, ?_⟩
  · intro hq
    rw [hq] at hs hs'
    norm_num at hs hs'
    exact ⟨by exact_mod_cast hs, by exact_mod_cast hs'⟩
  · intro hq
    rw [hq] at hs hs'
    norm_num at hs hs'
    exact ⟨by exact_mod_cast hs, by exact_mod_cast hs'⟩

theorem zero_coefficient (h : Frame v q) {Q : ℤ} (hQ : q = (Q : ℝ))
    (hodd : Q % 2 = 1) (hc : scalarCongruence v (q ^ 2 - 1) 0) :
    (n : ℝ) ≤ 23 / 48 * d * ((d : ℝ) + 1) := by
  have hz := zero_congruence_gap h hQ hodd hc rfl
  rw [show q ^ 2 - 1 = d + (1 : ℝ) by linarith [h.dim]] at hz
  linarith only [hz]

theorem zero_coefficient_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d n : ℕ, d₀ ≤ d → ∀ (v : Fin n → V d) (Q : ℤ),
      Frame v (Q : ℝ) → Q % 2 = 1 → scalarCongruence v ((Q : ℝ) ^ 2 - 1) 0 →
      (n : ℝ) ≤ (23 / 48 + ε) * (d : ℝ) ^ 2 := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨d₀, fun d n hd v Q h ho hc => ?_⟩
  have ha := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hd₀ (show (d₀ : ℝ) ≤ d by exact_mod_cast hd))
  linarith only [zero_coefficient h rfl ho hc, mul_le_mul_of_nonneg_right ha.le
    (Nat.cast_nonneg (α := ℝ) d), Nat.cast_nonneg (α := ℝ) d]

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {n d : ℕ} {q : ℝ} {v : Fin n → V d}

/-- Positive definiteness of the bracket on symmetric matrices, the
inner product used in the frame estimates. -/
lemma bracket_positive {B : M d} (hs : Bᵀ = B) (hne : B ≠ 0) (hd : (d : ℝ) < q ^ 2) :
    0 < trace (B * B) - trace B * trace B / q ^ 2 := by
  have hp : 0 < trace (B * B) :=
    lt_of_le_of_ne (tr_nonneg hs) (fun h => hne (trace_sq_zero hs h.symm))
  have he (i j : Fin d) : B j i = B i j := congrArg (fun A => A i j) hs
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ))
    (fun i => B i i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
  have hh : ∑ i, B i i ^ 2 ≤ trace (B * B) := by
    simp only [trace, diag_apply, mul_apply]
    apply Finset.sum_le_sum
    intro i _
    rw [sq]
    exact Finset.single_le_sum (f := fun j => B i j * B j i)
      (fun j _ => by change 0 ≤ B i j * B j i; rw [he i j]; exact mul_self_nonneg _) (Finset.mem_univ i)
  have ht : trace B ^ 2 ≤ d * trace (B * B) :=
    hc.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d))
  have hq : 0 < q ^ 2 := (Nat.cast_nonneg d).trans_lt hd
  rw [sub_pos, div_lt_iff₀ hq, ← sq, mul_comm (trace _)]
  exact ht.trans_lt (mul_lt_mul_of_pos_right hd hp)

lemma frame_close {D ε a : ℝ} (h : Frame v q) (hD : D = d * (q ^ 2 - 1) / 2)
    (ha : a = q * (q ^ 2 - 1) / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 5)
    (hk : D - n ≤ ε ^ 2 / 8 * D) :
    Submodule.span ℝ (Set.range v) = ⊤ ∧
    ∀ w, |w ⬝ᵥ (shiftF v a *ᵥ w)| ≤ ε * a * (w ⬝ᵥ w) := by
  let μ := (n : ℝ) * q / d
  have hq := h.hq
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
  have hb := positive_b h
  have hD0 : 0 < D := by rw [hD]; positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hμ : d * μ = n * q := by unfold μ; field_simp
  have hn : (n : ℝ) ≤ D := by linarith [absolute_bound h]
  have hsmall : D - n ≤ ε / 2 * D := hk.trans
    (mul_le_mul_of_nonneg_right (by nlinarith) hD0.le)
  have hn' : 2 * D / 3 < n := by nlinarith
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp (show 0 < n by
    exact_mod_cast (show 0 < (n : ℝ) by linarith))
  have heq : d * a = D * q := by rw [ha, hD]; ring
  have hmean : (1 - ε) * a ≤ μ - ε / 2 * a := by
    apply le_of_mul_le_mul_left _ hd0
    linarith only [hμ, heq, congrArg (fun y => y * ε) heq,
      mul_le_mul_of_nonneg_right hsmall hq0.le]
  have hcmp : D ^ 2 ≤ d * a ^ 2 := by
    rw [ha,hD]
    linarith only [mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ q ^ 2 by linarith [h.dim])
      (show 0 ≤ (d : ℝ) * (q ^ 2 - 1) ^ 2 by positivity)]
  have hm := mul_le_mul hn hk (by linarith) hD0.le
  have ht : trace (shiftF v μ * shiftF v μ) ≤ (ε / 2 * a) ^ 2 := by
    apply le_of_mul_le_mul_left _ hd0
    have hv := shifted_variance h (k := D - n) (by linarith) hμ μ
    unfold shiftF
    linarith only [hm, hv, mul_le_mul_of_nonneg_right hcmp (sq_nonneg ε)]
  refine ⟨spans h hD hn', fun w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have ht' := lower_rayleigh (shift_symm v μ) (by positivity) ht hw
  have hl := mul_le_mul_of_nonneg_right hmean (dot_pos hw).le
  have hu := frame_estimate h j w
  rw [← gram_form, ← ha] at hu
  rw [shiftF, sub_mulVec, smul_mulVec_assoc, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at ht' ⊢
  have hpos := mul_nonneg (mul_nonneg hε.le ha0.le) (dot_pos hw).le
  exact abs_le.mpr ⟨by linarith only [hl,ht'], by linarith only [hu,hpos]⟩

/-- Operator-norm convergence stated as a uniform quadratic form estimate
for the real symmetric operator F−aI. -/
theorem frame_close_eventually {d n : ℕ → ℕ} {q D : ℕ → ℝ}
    (v : ∀ i, Fin (n i) → V (d i)) (h : ∀ i, Frame (v i) (q i))
    (hD : ∀ i, D i = d i * (q i ^ 2 - 1) / 2)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → D i - n i ≤ ε * q i ^ 4) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i →
      Submodule.span ℝ (Set.range (v i)) = ⊤ ∧
      ∀ w, |w ⬝ᵥ (shiftF (v i) (q i * (q i ^ 2 - 1) / 2) *ᵥ w)| ≤
        ε * (q i * (q i ^ 2 - 1) / 2) * (w ⬝ᵥ w) := by
  intro ε hε
  let ρ := min (1 / 5 : ℝ) ε
  have hρ : 0 < ρ := lt_min (by norm_num) hε
  obtain ⟨N,hN⟩ := hsmall (ρ ^ 2 / 80) (by positivity)
  refine ⟨N,fun i hi => ?_⟩
  have hq := (h i).hq
  have hl : q i ^ 4 ≤ 10 * D i := by
    rw [hD, (h i).dim]
    have hqa : 9 ≤ q i ^ 2 := by nlinarith
    linarith only [sq_nonneg (q i ^ 2 - 9), hqa]
  have hk : D i - n i ≤ ρ ^ 2 / 8 * D i := by
    linarith only [hN i hi, mul_le_mul_of_nonneg_left hl (sq_nonneg ρ)]
  obtain ⟨hsp, hw⟩ := frame_close (h i) (hD i) rfl hρ (min_le_left _ _) hk
  refine ⟨hsp, fun w => (hw w).trans ?_⟩
  have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hb := positive_b (h i)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hw0

/-- Entrywise centered reduction modulo five can raise the rational rank. -/
theorem centered_rank_example :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j, (5 : ℤ) ∣ A i j - B i j ∧ |B i j| ≤ 2) ∧
      (A.map (Int.castRingHom ℚ)).rank ≤ 1 ∧ (B.map (Int.castRingHom ℚ)).rank = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1,2;2,4]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![1,2;2,-1]
  let U : Matrix (Fin 2) (Fin 1) ℚ := !![1;2]
  refine ⟨A,B,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,B]
  · have he : A.map (Int.castRingHom ℚ) = U * Uᵀ := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A,U,mul_apply,Fin.sum_univ_one]
    rw [he]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have hd : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by norm_num [B, Matrix.det_fin_two]
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))

end Gerzon.Congruences.RealFrame

namespace Gerzon.Congruences
open Gerzon.Bounds

lemma dim_sum {k r N : ℕ} (hk : 0 < k) (hr : 0 < r) (hn : r ≤ N)
    (h : k < N - r + 1) : (k - 1) + (r - 1) < N - 1 := by omega

lemma projective_range {q k : ℕ} (hq : 5 ≤ q) (hk : 0 < k) (hu : 4 * k ≤ q ^ 4) :
    (k - 1) + (d q - 1) < D q - 1 := by
  have h2 : D q * 2 = d q * (d q+1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self (d q)).two_dvd
  have hq2 : 25 ≤ q * q := sq_mono hq
  have hd : q * q = d q + 2 := by unfold d; omega
  have hd' : 23 ≤ d q := by omega
  have h4 : q ^ 4 = (d q + 2) * (d q + 2) := by rw [← hd]; ring
  have hn : q ^ 4 + 4 * d q ≤ 4 * D q := by
    nlinarith only [h4, h2, hd', Nat.mul_le_mul_right (d q) hd']
  omega

/-- At k=o(q⁴) the two projective dimensions eventually sum to less
than the ambient projective dimension. This is solely a comparison. -/
theorem projective_eventually {q k : ℕ → ℕ}
    (hq : ∀ Q : ℕ, ∃ N : ℕ, ∀ i, N ≤ i → Q ≤ q i)
    (hk : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → (k i : ℝ) ≤ ε * (q i : ℝ) ^ 4) :
    ∃ N : ℕ, ∀ i, N ≤ i → 0 < k i → (k i - 1) + (d (q i) - 1) < D (q i) - 1 := by
  obtain ⟨N₁,h₁⟩ := hq 5
  obtain ⟨N₂,h₂⟩ := hk (1/4) (by norm_num)
  refine ⟨max N₁ N₂, fun i hi hp => projective_range (h₁ i (by omega)) hp ?_⟩
  exact_mod_cast (show 4 * (k i : ℝ) ≤ (q i : ℝ) ^ 4 by linarith only [h₂ i (by omega)])

/-- q³ is an example of a numerical deficiency scale between q² and q⁴.
This does not assert existence of a system at that size. -/
theorem cubic_deficiency (C ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      L q < q ^ 3 ∧ q ^ 3 < D q ∧
      C * (q : ℝ) ^ 2 < (q : ℝ) ^ 3 ∧ (q : ℝ) ^ 3 < ε * (q : ℝ) ^ 4 := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max C (1/ε))
  refine ⟨max 5 Q, fun q hq => ?_⟩
  have hp : 5 ≤ q := by omega
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hmax := hQ.trans_le (show (Q:ℝ) ≤ q by exact_mod_cast (show Q ≤ q by omega))
  have h1 := (le_max_left _ _).trans_lt hmax
  have h2 := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hmax)
  have hmid : (q ^ 3 - 1) + (d q - 1) < D q - 1 := by
    refine projective_range hp (pow_pos (by omega) _) ?_
    have hu := Nat.mul_le_mul_right (q ^ 3) (show 4 ≤ q by omega)
    rw [pow_succ' q 3]
    exact hu
  refine ⟨?_, by omega, ?_, ?_⟩
  · have hL := L_lt_d (show 3 ≤ q by omega)
    have hsq : q * q ≤ q ^ 3 := by
      have hs := Nat.mul_le_mul_left (q * q) (show 1 ≤ q by omega)
      rw [Nat.mul_one] at hs
      rw [pow_succ,sq]
      exact hs
    unfold d at hL
    omega
  · linarith only [mul_lt_mul_of_pos_right h1 (show 0 < (q : ℝ) ^ 2 by positivity)]
  · linarith only [mul_lt_mul_of_pos_right h2 (show 0 < (q : ℝ) ^ 3 by positivity)]

lemma completion_density_loss {q k : ℝ} (hq : 3 ≤ q) (hk : k ≤ 0.503 * q ^ 2) :
    k / (q ^ 2 - 2) ^ 2 ≤ 2.012 / q ^ 2 := by
  have hq2 : 0 < q ^ 2 - 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := pow_le_pow_left₀ (sq_nonneg q)
    (show q ^ 2 ≤ 2 * (q ^ 2 - 2) by nlinarith) 2
  linarith only [hm,mul_le_mul_of_nonneg_right hk (sq_nonneg q)]

end Gerzon.Congruences
end
