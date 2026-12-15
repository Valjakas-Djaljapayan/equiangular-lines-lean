import Geometry
import Mathlib.Tactic.LinearCombination

/-! Residual tensor at critical dimension. We take a g-orthonormal family B
of the stated cardinality in the orthogonal complement. Completeness is proved. -/
noncomputable section
namespace Gerzon.Geometry
open Finset
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
def g (q : ℝ) (A B : Symm d) := frob A B - tr A * tr B / q^2
def eye (d : ℕ) : Symm d := Sym2.lift ⟨fun a b => if a = b then 1 else 0,
  fun a b => by simp [eq_comm]⟩
@[simp] lemma eye_entry (a b : Fin d) : eye d s(a,b) = if a = b then 1 else 0 := rfl
@[simp] lemma tr_eye : tr (eye d) = (d:ℝ) := by simp [tr]
@[simp] lemma frob_eye (A : Symm d) : frob (eye d) A = tr A := by
  simp [frob, tr, ite_mul]
lemma g_comm (q : ℝ) (A B : Symm d) : g q A B = g q B A := by
  rw [g,g,frob_comm, mul_comm (tr A)]
lemma g_sum (q : ℝ) (A : ι → Symm d) (B : Symm d) :
    g q (∑ i, A i) B = ∑ i, g q (A i) B := by
  simp only [g, frob_sum, tr_sum, div_eq_mul_inv, sum_mul, sum_sub_distrib]
lemma g_smul (q r : ℝ) (A B : Symm d) : g q (r • A) B = r * g q A B := by
  rw [g, g, frob_smul, tr_smul]; ring
lemma g_add (q : ℝ) (A B C : Symm d) : g q (A+B) C = g q A C + g q B C := by
  simp only [g, frob, tr, Pi.add_apply, add_mul, sum_add_distrib]; ring

structure Critical (q : ℝ) (v : ι → Vec d) : Prop where
  qgt : 1 < q
  dim : q^2 = (d:ℝ)+2
  norm : ∀ i, ip (v i) (v i) = q
  angle : ∀ i j, i ≠ j → ip (v i) (v j) ^ 2 = 1
structure Residual (q : ℝ) (v : ι → Vec d) (B : κ → Symm d) : Prop extends Critical q v where
  count : Fintype.card ι + Fintype.card κ = (d+1).choose 2
  perp : ∀ i j, g q (P (v i)) (B j) = 0
  diag : ∀ j, g q (B j) (B j) = 1
  off : ∀ i j, i ≠ j → g q (B i) (B j) = 0

variable {q : ℝ} {v : ι → Vec d} {B : κ → Symm d}
omit [Fintype ι] in
lemma Critical.qne (h : Critical q v) : q ≠ 0 := by linarith [h.qgt]
omit [Fintype ι] in
lemma Critical.bne (h : Critical q v) : q^2-1 ≠ 0 := by nlinarith [h.qgt]
omit [Fintype ι] in
lemma Critical.pair (h : Critical q v) (i j : ι) :
    g q (P (v i)) (P (v j)) = ip (v i) (v j)^2 - 1 := by
  rw [g, frob_P, trP, trP, h.norm, h.norm, ← sq, div_self (pow_ne_zero 2 h.qne)]
omit [Fintype ι] in
lemma Critical.addable (h : Critical q v) (y : Vec d) (hy : ip y y = q) :
    (∀ i, g q (P (v i)) (P y) = 0) ↔ ∀ i, ip (v i) y ^ 2 = 1 := by
  simp only [g, frob_P, trP, hy, h.norm, ← sq, div_self (pow_ne_zero 2 h.qne), sub_eq_zero]

def cols (v : ι → Vec d) (B : κ → Symm d) : ι ⊕ κ → Symm d := Sum.elim (P ∘ v) B
def weight (q : ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun _ => q^2-1) (fun _ => 1)

lemma Residual.orth [DecidableEq ι] [DecidableEq κ] (h : Residual q v B) (i j : ι ⊕ κ) :
    g q (cols v B i) (cols v B j) = if i = j then weight q i else 0 := by
  cases i <;> cases j
  · rename_i i j
    by_cases he : i = j
    · subst j; simp [cols, weight, h.toCritical.pair, h.norm]
    · simp [cols, weight, h.toCritical.pair, h.angle i j he, he]
  · simp [cols, h.perp]
  · rw [g_comm]; simp [cols, h.perp]
  · rename_i i j
    by_cases he : i = j
    · subst j; simp [cols, weight, h.diag]
    · simp [cols, weight, h.off i j he, he]

lemma Residual.weight_ne (h : Residual q v B) (i : ι ⊕ κ) : weight q i ≠ 0 := by
  cases i
  · exact h.toCritical.bne
  · exact one_ne_zero

lemma Residual.eval (h : Residual q v B) (c : ι ⊕ κ → ℝ) (j : ι ⊕ κ) :
    g q (∑ i, c i • cols v B i) (cols v B j) = c j * weight q j := by
  classical
  simp only [g_sum, g_smul, h.orth, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]

lemma Residual.independent (h : Residual q v B) : LinearIndependent ℝ (cols v B) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have he := h.eval c j
  rw [hc] at he
  have hz : c j * weight q j = 0 := he.symm.trans (by simp [g,tr,frob])
  exact (mul_eq_zero.mp hz).resolve_right (h.weight_ne j)

lemma Residual.expand (h : Residual q v B) (A : Symm d) :
    A = ∑ i, (g q A (cols v B i) / weight q i) • cols v B i := by
  have hs : Submodule.span ℝ (Set.range (cols v B)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card h.independent, Fintype.card_sum, h.count]
    simp [Symm, Module.finrank_fintype_fun_eq_card, Sym2.card]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show A ∈ Submodule.span ℝ (Set.range (cols v B)) by rw [hs]; trivial)
  apply sum_congr rfl
  intro i _
  rw [h.eval, mul_div_cancel_right₀ _ (h.weight_ne i)]

def Phi (B : κ → Symm d) (A : Symm d) := ∑ j, frob A (B j) • B j
def R (B : κ → Symm d) := Phi B (eye d)

omit [Fintype ι] in
lemma Critical.inverse (h : Critical q v) (A C : Symm d) :
    g q (A + (tr A / 2) • eye d) C = frob A C := by
  rw [g_add, g_smul, g, g, tr_eye, frob_eye, h.dim]
  have hd : (d:ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem Residual.tensor (h : Residual q v B) (A : Symm d) :
    Phi B A = A + (tr A / 2) • eye d - ∑ i, (frob A (P (v i)) / (q^2-1)) • P (v i) := by
  have he := h.expand (A + (tr A / 2) • eye d)
  rw [Fintype.sum_sum_type] at he
  simp only [cols, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, h.toCritical.inverse,
      weight, div_one] at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he.symm)

lemma Residual.phi_pair (h : Residual q v B) (A : Symm d) (j : κ) :
    g q (Phi B A) (B j) = frob A (B j) := by
  rw [Phi, g_sum, sum_eq_single j]
  · rw [g_smul, h.diag, mul_one]
  · intro b _ hb; rw [g_smul, h.off b j hb, mul_zero]
  · simp

theorem Residual.isometry (h : Residual q v B) (A C : Symm d) :
    g q (Phi B A) (Phi B C) = frob A (Phi B C) := by
  rw [g_comm, frob_comm A]
  rw [show Phi B C = ∑ j, frob C (B j) • B j from rfl]
  rw [g_sum, frob_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [g_smul, g_comm, h.phi_pair, frob_smul, frob_comm A]

lemma trace_Phi (B : κ → Symm d) (A : Symm d) : tr (Phi B A) = frob A (R B) := by
  rw [frob_comm A, R, Phi, Phi, tr_sum, frob_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [tr_smul, frob_smul, frob_eye, frob_comm A, mul_comm]


/-- The symmetric elementary matrix representing evaluation at (a,b). -/
def probe (a b : Fin d) : Symm d := Sym2.lift
  ⟨fun c e => ((if a = c then if b = e then 1 else 0 else 0) +
      (if b = c then if a = e then 1 else 0 else 0) : ℝ)/2, by
    intro c e
    simp only [← ite_and]
    simp only [add_comm, and_comm]⟩

lemma probe_pair (a b : Fin d) (A : Symm d) : frob (probe a b) A = A s(a,b) := by
  unfold frob
  simp only [probe, Sym2.lift_mk, div_mul_eq_mul_div, add_mul, ite_mul,
    one_mul, zero_mul, div_eq_mul_inv, sum_add_distrib, ← sum_mul]
  simp [sum_ite_eq, @Sym2.eq_swap _ b a]
  ring

lemma probe_trace (a b : Fin d) : tr (probe a b) = if a=b then 1 else 0 := by
  rw [← frob_eye, frob_comm, probe_pair, eye_entry]

def delta (a b : Fin d) : ℝ := if a = b then 1 else 0
lemma probe_entry (a b c e : Fin d) : probe a b s(c,e) =
    (delta a c * delta b e + delta b c * delta a e) / 2 := by
  simp only [probe, Sym2.lift_mk, delta, ite_mul, one_mul, zero_mul]

lemma Residual.entries (h : Residual q v B) (a b c e : Fin d) :
    ∑ j, B j s(a,b) * B j s(c,e) =
      (delta a c * delta b e + delta b c * delta a e + delta a b * delta c e)/2 -
        ∑ i, v i a * v i b / (q^2-1) * (v i c * v i e) := by
  have H := congrFun (h.tensor (probe a b)) s(c,e)
  simp only [Phi, sum_apply, Pi.smul_apply, smul_eq_mul, probe_pair,
    Pi.sub_apply, Pi.add_apply, probe_entry, trP, entryP, probe_trace, eye_entry] at H
  rw [H]
  unfold delta
  ring

/-- Full four-index symmetry follows from this adjacent exchange and the
two intrinsic symmetries of Sym2 coordinates. -/
theorem Residual.flat (h : Residual q v B) (a b c e : Fin d) :
    ∑ j, B j s(a,b) * B j s(c,e) = ∑ j, B j s(a,c) * B j s(b,e) := by
  rw [h.entries, h.entries, show delta c b = delta b c by simp [delta,eq_comm]]
  congr 1
  · ring
  · apply sum_congr rfl; intro i _; ring

theorem Residual.sandwich (h : Residual q v B) (A : Symm d) (a b : Fin d) :
    Phi B A s(a,b) = ∑ j, ∑ c, ∑ e, B j s(a,c) * A s(c,e) * B j s(e,b) := by
  simp only [Phi, frob, sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm, sum_comm (f := fun j c => ∑ e, B j s(a,c) * A s(c,e) * B j s(e,b))]
  apply sum_congr rfl
  intro c _
  rw [sum_comm, sum_comm (f := fun j e => B j s(a,c) * A s(c,e) * B j s(e,b))]
  apply sum_congr rfl
  intro e _
  calc
    _ = A s(c,e) * (∑ j, B j s(a,b) * B j s(c,e)) := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ = _ := by
      rw [h.flat, mul_sum, @Sym2.eq_swap _ e b]
      apply sum_congr rfl; intro j _; ring

theorem Residual.squares (h : Residual q v B) (a b : Fin d) :
    R B s(a,b) = ∑ j, ∑ c, B j s(a,c) * B j s(c,b) := by
  rw [R, h.sandwich]
  simp [mul_ite, ite_mul]

theorem Residual.frame (h : Residual q v B) :
    R B = (q^2/2) • eye d - ∑ i, (q / (q^2-1)) • P (v i) := by
  rw [R, h.tensor, tr_eye]
  simp only [frob_eye, trP, h.norm]
  congr 1
  rw [h.dim, show ((d:ℝ) + 2)/2 = 1 + (d:ℝ)/2 by ring, add_smul, one_smul]

lemma Residual.trace_formula (h : Residual q v B) :
    tr (R B) = q^2 * ((Fintype.card κ : ℝ) / (q^2-1)) := by
  have ht : ∀ A C : Symm d, tr (A-C) = tr A - tr C := by
    intros; simp [tr, sum_sub_distrib]
  rw [h.frame, ht, tr_sum, tr_smul, tr_eye]
  simp only [tr_smul, trP, h.norm, sum_const, card_univ, nsmul_eq_mul]
  have hc : ((Fintype.card ι : ℝ)+Fintype.card κ)*2 = ((d:ℝ)+1)*d := by
    have hh := h.count
    rw [Nat.choose_two_right, Nat.add_sub_cancel] at hh
    have ht' := Nat.even_mul_succ_self d
    have hh' : (Fintype.card ι + Fintype.card κ)*2 = (d+1)*d := by
      rw [hh, Nat.div_mul_cancel]
      rw [mul_comm]; exact ht'.two_dvd
    exact_mod_cast hh'
  have hb := h.toCritical.bne
  field_simp
  rw [← sq q, h.dim]
  linear_combination -((d:ℝ)+2)*(d+1:ℝ)*hc

theorem Residual.traces (h : Residual q v B) :
    let c := (Fintype.card κ : ℝ)/(q^2-1)
    tr (R B) = q^2*c ∧ frob (R B) (R B) = q^2*c*(1+c) := by
  intro c
  refine ⟨h.trace_formula, ?_⟩
  have he : g q (R B) (R B) = tr (R B) :=
    (h.isometry (eye d) (eye d)).trans (frob_eye _)
  have ht : tr (R B) = q^2*c := h.trace_formula
  rw [g, ht, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 h.toCritical.qne)] at he
  linear_combination he

end Gerzon.Geometry
