import Residual
noncomputable section
namespace Gerzon.Geometry
open Finset Module
variable {d : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d}

lemma frob_pos (A : Symm d) (hne : A ≠ 0) : 0 < frob A A := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
  revert hp
  refine Sym2.ind ?_ p
  intro a b hab
  have h₁ : 0 < A s(a,b) * A s(a,b) := mul_self_pos.mpr hab
  have h₂ : A s(a,b) * A s(a,b) ≤ ∑ c, A s(a,c) * A s(a,c) :=
    single_le_sum (f := fun c => A s(a,c)*A s(a,c)) (fun _ _ => mul_self_nonneg _) (mem_univ b)
  exact lt_of_lt_of_le (lt_of_lt_of_le h₁ h₂) (single_le_sum
    (f := fun i => ∑ j, A s(i,j) * A s(i,j))
      (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ a))

omit [Fintype ι] in
lemma Critical.pos (h : Critical q v) {A : Symm d} (hne : A ≠ 0) : 0 < g q A A := by
  rw [g, sub_pos, div_lt_iff₀ (sq_pos_of_ne_zero h.qne), h.dim]
  nlinarith [trace_sq_bound A, frob_pos A hne]

def measure (q : ℝ) (C : ι → Symm d) : Symm d →ₗ[ℝ] (ι → ℝ) where
  toFun X i := g q X (C i)
  map_add' A B := by ext i; exact g_add q _ _ _
  map_smul' r A := by ext i; exact g_smul q _ _ _

omit [Fintype ι] in
lemma Critical.new_unit (h : Critical q v) {κ : Type} [Fintype κ] (C : κ → Symm d)
    (hc : Fintype.card κ < (d+1).choose 2) :
    ∃ A : Symm d, g q A A = 1 ∧ ∀ i, g q A (C i) = 0 := by
  have hl : finrank ℝ (κ → ℝ) < finrank ℝ (Symm d) := by
    simpa only [Symm, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] using hc
  have hk : LinearMap.ker (measure q C) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hl
  obtain ⟨X,hX,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hh := h.pos hn
  have hz (i : κ) : g q X (C i) = 0 := congrFun (LinearMap.mem_ker.mp hX) i
  refine ⟨(Real.sqrt (g q X X))⁻¹ • X, ?_, fun i => ?_⟩
  · rw [g_smul, g_comm q X (_ • X), g_smul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hh.le,
      inv_mul_cancel₀ hh.ne']
  · rw [g_smul, hz, mul_zero]

/-- Construct a full residual family by finite orthogonal extension. -/
theorem Critical.exists_residual (h : Critical q v) {k : ℕ}
    (hc : Fintype.card ι + k = (d+1).choose 2) :
    ∃ B : Fin k → Symm d, Residual q v B := by
  have aux : ∀ m : ℕ, m ≤ k → ∃ B : Fin m → Symm d,
      (∀ i j, g q (P (v i)) (B j) = 0) ∧ (∀ j, g q (B j) (B j) = 1) ∧
      (∀ i j, i ≠ j → g q (B i) (B j) = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      obtain ⟨B,hperp,hn,hoff⟩ := ih (by omega)
      obtain ⟨X,hx,hz⟩ := h.new_unit (cols v B)
        (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
      refine ⟨Fin.cons X B, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun l => ?_) j
        · rw [Fin.cons_zero, g_comm]; exact hz (.inl i)
        · rw [Fin.cons_succ]; exact hperp i l
      · intro j
        refine Fin.cases ?_ (fun l => ?_) j
        · rw [Fin.cons_zero]; exact hx
        · rw [Fin.cons_succ]; exact hn l
      · intro i j
        refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
        · exact fun he => (he rfl).elim
        · intro _; rw [Fin.cons_zero, Fin.cons_succ]; exact hz (.inr b)
        · intro _; rw [Fin.cons_zero, Fin.cons_succ, g_comm]; exact hz (.inr a)
        · intro he; rw [Fin.cons_succ, Fin.cons_succ]
          exact hoff a b (fun he' => he (congrArg Fin.succ he'))
  obtain ⟨B,hp,hn,ho⟩ := aux k le_rfl
  exact ⟨B,h, by rwa [Fintype.card_fin],hp,hn,ho⟩
end Gerzon.Geometry
