import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real equiangular systems. The unordered pair coordinates retain all entries of
a symmetric matrix and have exactly the Gerzon dimension. -/
noncomputable section
namespace Gerzon.Geometry
open Finset
variable {d : ℕ} {ι : Type} [Fintype ι]
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Symm (d : ℕ) := Sym2 (Fin d) → ℝ
def ip (x y : Vec d) := ∑ a, x a * y a
def P (x : Vec d) : Symm d := Sym2.lift ⟨fun a b => x a * x b, fun _ _ => mul_comm _ _⟩
def tr (A : Symm d) : ℝ := ∑ a, A s(a,a)
def frob (A B : Symm d) : ℝ := ∑ a, ∑ b, A s(a,b) * B s(a,b)

@[simp] lemma entryP (x : Vec d) (a b : Fin d) : P x s(a,b) = x a * x b := rfl
@[simp] lemma trP (x : Vec d) : tr (P x) = ip x x := rfl
lemma frob_comm (A B : Symm d) : frob A B = frob B A := by
  unfold frob
  simp_rw [mul_comm]
lemma frob_P (x y : Vec d) : frob (P x) (P y) = ip x y ^ 2 := by
  unfold frob ip
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [entryP]
  ring

lemma frob_sum (A : ι → Symm d) (B : Symm d) :
    frob (∑ i, A i) B = ∑ i, frob (A i) B := by
  unfold frob
  simp only [sum_apply, sum_mul]
  rw [sum_comm (f := fun i a => ∑ b, A i s(a,b) * B s(a,b))]
  exact sum_congr rfl fun _ _ => sum_comm
lemma tr_sum (A : ι → Symm d) : tr (∑ i, A i) = ∑ i, tr (A i) := by
  simp only [tr, sum_apply]
  exact sum_comm
lemma frob_smul (r : ℝ) (A B : Symm d) : frob (r • A) B = r * frob A B := by
  simp only [frob, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
lemma tr_smul (r : ℝ) (A : Symm d) : tr (r • A) = r * tr A := by
  simp only [tr, Pi.smul_apply, smul_eq_mul, mul_sum]
lemma trace_sq_bound (A : Symm d) : tr A ^ 2 ≤ (d:ℝ) * frob A A := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ)) (fun a => A s(a,a))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  refine le_trans h (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity))
  rw [sq]
  exact single_le_sum (f := fun b => A s(a,b) * A s(a,b))
    (fun _ _ => mul_self_nonneg _) (mem_univ a)

structure System (x : ι → Vec d) (α : ℝ) : Prop where
  angle : 0 ≤ α ∧ α < 1
  unit : ∀ i, ip (x i) (x i) = 1
  equi : ∀ i j, i ≠ j → |ip (x i) (x j)| = α

variable {x : ι → Vec d} {α : ℝ}

omit [Fintype ι] in
lemma System.entry [DecidableEq ι] (h : System x α) (i j : ι) :
    frob (P (x i)) (P (x j)) = (if i = j then 1-α^2 else 0) + α^2 := by
  rw [frob_P]
  by_cases hij : i = j
  · subst j
    simp [h.unit]
  · rw [if_neg hij, zero_add, ← h.equi i j hij, sq_abs]

lemma System.coeff (h : System x α) (c : ι → ℝ) (j : ι) :
    frob (∑ i, c i • P (x i)) (P (x j)) = c j * (1-α^2) + (∑ i, c i) * α^2 := by
  classical
  rw [frob_sum]
  simp only [frob_smul, h.entry, mul_add, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_eq', mem_univ, if_true, sum_mul]

lemma System.independent (h : System x α) :
    LinearIndependent ℝ (fun i => P (x i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have ht := congrArg tr hc
  rw [tr_sum] at ht
  simp only [tr_smul, trP, h.unit, mul_one] at ht
  have hz : (∑ i, c i) = 0 := ht.trans (by simp [tr])
  have e := h.coeff c j
  rw [hc, hz] at e
  simp only [zero_mul, add_zero, show frob (0 : Symm d) (P (x j)) = 0 by simp [frob]] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (by nlinarith [h.angle.1,h.angle.2])

/-- Gerzon bound, for any finite family of real unit representatives. -/
theorem System.absolute (h : System x α) :
    Fintype.card ι ≤ (d+1).choose 2 := by
  have hm := h.independent.fintype_card_le_finrank
  simpa only [Symm, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] using hm

lemma System.frame (h : System x α) :
    (Fintype.card ι : ℝ)^2 ≤ (d:ℝ) * ((Fintype.card ι : ℝ) *
      (1 + ((Fintype.card ι : ℝ) - 1)*α^2)) := by
  classical
  let A := ∑ i, P (x i)
  have ht : tr A = Fintype.card ι := by simp [A, tr_sum, h.unit]
  have hf : frob A A = (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1)*α^2) := by
    unfold A
    rw [frob_sum]
    simp_rw [frob_comm (P _) (∑ i, P (x i)), frob_sum, h.entry, sum_add_distrib,
      sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [← hf, ← ht]
  exact trace_sq_bound A

/-- Relative bound, with the empty family included. -/
theorem System.relative (h : System x α) (hd : (d:ℝ)*α^2 < 1) :
    (Fintype.card ι : ℝ) ≤ d*(1-α^2)/(1-d*α^2) := by
  apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) with e | e
  · rw [← e, zero_mul]
    exact mul_nonneg (by positivity) (by nlinarith [h.angle.1, h.angle.2])
  · apply le_of_mul_le_mul_left _ e
    nlinarith only [h.frame]

end Gerzon.Geometry
