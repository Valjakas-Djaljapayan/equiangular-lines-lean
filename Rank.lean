import Residual
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.Matrix.Rank

noncomputable section
namespace Gerzon.Geometry
open Matrix Finset
variable {n ι κ : Type} [Fintype n] [Fintype ι] [Fintype κ] {d : ℕ}

lemma trace_rank (A : Matrix n n ℝ) (h : A.IsHermitian) :
    A.trace^2 ≤ (A.rank:ℝ) * (A*A).trace := by
  classical
  let U : Matrix n n ℝ := h.eigenvectorUnitary
  let f := h.eigenvalues
  have hu : star U * U = 1 := unitary.coe_star_mul_self _
  have ha : A = U * diagonal f * star U := by simpa [U, f] using h.spectral_theorem
  have ht : A.trace = ∑ i, f i := by
    rw [ha, trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]
  have hs : (A*A).trace = ∑ i, (f i)^2 := by
    rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * diagonal f),
        hu, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal, trace_mul_cycle,
        hu, Matrix.one_mul, trace_diagonal]
    simp only [sq]
  rw [ht, hs, h.rank_eq_card_non_zero_eigs]
  let S := univ.filter (fun i => f i ≠ 0)
  have hc : S.card = Fintype.card {i // h.eigenvalues i ≠ 0} := by
    exact (Fintype.card_subtype _).symm
  have h₁ : ∑ i ∈ S, f i = ∑ i, f i := sum_filter_of_ne (fun _ _ h => h)
  have h₂ : ∑ i ∈ S, (f i)^2 = ∑ i, (f i)^2 := by
    refine sum_filter_of_ne fun i _ hi he => hi ?_
    rw [he]; norm_num
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, h₁, h₂, hc] using cs

def mat (A : Symm d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => A s(i,j)

lemma mat_herm (A : Symm d) : (mat A).IsHermitian := by
  ext i j
  simp [mat, @Sym2.eq_swap _ j i]

lemma frob_rank (A : Symm d) :
    tr A ^ 2 ≤ ((mat A).rank:ℝ) * frob A A := by
  have e : (mat A * mat A).trace = frob A A := by
    simp only [Matrix.trace, diag_apply, mul_apply, mat, of_apply, frob]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [@Sym2.eq_swap _ j i]
  rw [← e]
  exact trace_rank (mat A) (mat_herm A)

/-- Lower half of Proposition 3.2, with exact integer rounding after clearing denominators. -/
theorem Residual.lower {q : ℕ} {v : ι → Vec d} {B : κ → Symm d}
    (h : Residual (q:ℝ) v B) (hk : 0 < Fintype.card κ) :
    q*q * Fintype.card κ ≤ (mat (R B)).rank * (q*q-1 + Fintype.card κ) := by
  have hq := h.qgt
  have hq2 : 1 < (q:ℝ)^2 := by nlinarith
  have hb := sub_pos.mpr hq2
  have ht := frob_rank (R B)
  obtain ⟨h₁,h₂⟩ := h.traces
  rw [h₁, h₂] at ht
  have hp : 0 < (q:ℝ)^2 * ((Fintype.card κ : ℝ) / ((q:ℝ)^2-1)) := by positivity
  rw [sq ((q:ℝ)^2 * _), mul_left_comm ((mat (R B)).rank:ℝ)] at ht
  have he := le_of_mul_le_mul_left ht hp
  have he' : (q:ℝ)^2 * Fintype.card κ ≤ ((mat (R B)).rank:ℝ) *
      ((q:ℝ)^2 - 1 + Fintype.card κ) := by
    field_simp at he
    exact (div_le_div_iff_of_pos_right hb).mp he
  have hnat : 1 ≤ q^2 := by exact_mod_cast hq2.le
  simp only [← sq q]
  apply Nat.cast_le (α := ℝ) |>.mp
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hnat, Nat.cast_one, Nat.cast_pow] using he' 

def columns (v : ι → Vec d) : Matrix (Fin d) ι ℝ := Matrix.of fun a i => v i a

lemma gram_rank {q : ℝ} (v : ι → Vec d) (hn : ∀ i, ip (v i) (v i) = q)
    (ha : ∀ i j, i ≠ j → ip (v i) (v j)^2 = 1) :
    ((Fintype.card ι : ℝ)*q)^2 ≤ ((columns v).rank:ℝ) *
      (Fintype.card ι * (q^2 + (Fintype.card ι:ℝ)-1)) := by
  classical
  let G := (columns v)ᵀ * columns v
  have e (i j : ι) : G i j = ip (v i) (v j) := rfl
  have hsym (i j : ι) : G j i = G i j := by
    simp only [e, ip, mul_comm]
  have hh : G.IsHermitian := by ext i j; simp [hsym i j]
  have ht := trace_rank G hh
  have hr : G.rank ≤ (columns v).rank := rank_mul_le_right _ _
  have h₁ : G.trace = (Fintype.card ι : ℝ)*q := by
    simp [Matrix.trace, e, hn]
  have hs (i j : ι) : G i j * G j i = (if i = j then q^2-1 else 0) + 1 := by
    rw [hsym i j, ← sq, e]
    by_cases h : i = j
    · subst j; simp [hn]
    · simp [h, ha i j h]
  have h₂ : (G*G).trace = (Fintype.card ι : ℝ)*(q^2+(Fintype.card ι : ℝ)-1) := by
    simp only [Matrix.trace, diag_apply, mul_apply, hs, sum_add_distrib,
        sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hz : 0 ≤ (G*G).trace := by
    simp only [Matrix.trace, diag_apply, mul_apply]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by rw [hsym i j]; exact mul_self_nonneg _
  have hz' := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hz)
  rwa [h₁, h₂] at hz' 

/-- A relation on l projectors and one extra projector, with no zero
coefficient, forces the original columns to have rank at most (l+1)/2. -/
theorem relation_rank (v : ι → Vec d) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (y : Vec d) (he : ∑ i, c i • P (v i) = P y) :
    2 * (columns v).rank ≤ Fintype.card ι + 1 := by
  classical
  let w : ι ⊕ Unit → Vec d := Sum.elim v (fun _ => y)
  let t : ι ⊕ Unit → ℝ := Sum.elim c (fun _ => -1)
  have ht : IsUnit (diagonal t).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    apply prod_ne_zero_iff.mpr
    intro z _
    cases z with
    | inl i => exact hc i
    | inr => simp [t]
  have hz : columns w * diagonal t * (columns w)ᵀ = 0 := by
    ext a b
    have h := congrFun he s(a,b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entryP] at h
    rw [mul_apply, Fintype.sum_sum_type, zero_apply]
    simp only [mul_diagonal, transpose_apply]
    change (∑ i, v i a * c i * v i b) + (∑ _ : Unit, y a * (-1:ℝ) * y b) = 0
    simp only [Fintype.sum_unique]
    rw [show (∑ i, v i a * c i * v i b) = y a * y b by
          rw [← h]; apply sum_congr rfl; intro i _; ring]
    ring
  have hr := rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rank_mul_eq_left_of_isUnit_det _ _ ht, rank_transpose, Fintype.card_sum, Fintype.card_unit] at hr
  have hl : (columns v).rank ≤ (columns w).rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  omega
end Gerzon.Geometry
