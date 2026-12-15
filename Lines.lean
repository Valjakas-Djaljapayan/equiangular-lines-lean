import Rank
import Basis

/-! A line is recorded by its scaled rank-one projector. This quotients
out both orientations and allows equality of completions as unordered sets. -/
noncomputable section
namespace Gerzon.Geometry
open Finset
open scoped Classical
variable {d : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d}

/-- All coefficients in the displayed relation are assumed nonzero. -/
theorem support_one (h : Critical q v) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (y : Vec d) (hy : ip y y = q) (he : ∑ i, c i • P (v i) = P y)
    (hs : Fintype.card ι ≤ d) : ∃ i, P y = P (v i) := by
  have hr := relation_rank v c hc y he
  have hg := gram_rank v h.norm h.angle
  have hl : Fintype.card ι ≤ 1 := by
    by_contra! hmany
    let l : ℝ := Fintype.card ι
    have hl : 1 < l := by unfold l; exact_mod_cast hmany
    have hbig : l ≤ (d:ℝ) := by unfold l; exact_mod_cast hs
    have hu : 2*((columns v).rank:ℝ) ≤ l+1 := by unfold l; exact_mod_cast hr
    have hit : 0 < (l-1)*(q^2-l-1) := mul_pos (by linarith) (by linarith [h.dim])
    have hupper := mul_le_mul_of_nonneg_right hu
      (show 0 ≤ l*(q^2+l-1) from mul_nonneg (by linarith) (by nlinarith))
    change (l*q)^2 ≤ _ * (l * (q^2+l-1)) at hg
    nlinarith only [hg, hupper, mul_pos (show 0 < l by linarith) hit]
  have ht := congrArg tr he
  simp only [tr_sum, tr_smul, trP, h.norm, hy, ← sum_mul] at ht
  have hs1 : ∑ i, c i = 1 := mul_right_cancel₀ h.qne (ht.trans (one_mul q).symm)
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (hs1.trans_ne one_ne_zero)
  haveI : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hl
  rw [sum_eq_single i (by intro j _ hj; exact (hj (Subsingleton.elim _ _)).elim) (by simp)] at he hs1
  rw [hs1, one_smul] at he
  exact ⟨i,he.symm⟩

structure Lines (q : ℝ) (S : Finset (Symm d)) : Prop where
  qgt : 1 < q
  dim : q^2 = (d:ℝ) + 2
  repr : ∀ A ∈ S, ∃ x : Vec d, ip x x = q ∧ P x = A
  ortho : ∀ A ∈ S, ∀ C ∈ S, A ≠ C → g q A C = 0

variable {S T U : Finset (Symm d)}
def Lines.vec (h : Lines q S) (i : S) : Vec d := (h.repr i i.property).choose
lemma Lines.norm (h : Lines q S) (i : S) : ip (h.vec i) (h.vec i) = q :=
  (h.repr i i.property).choose_spec.1
lemma Lines.proj (h : Lines q S) (i : S) : P (h.vec i) = i.val :=
  (h.repr i i.property).choose_spec.2
lemma Lines.critical (h : Lines q S) : Critical q h.vec := by
  refine ⟨h.qgt, h.dim, h.norm, ?_⟩
  intro i j hij
  have e := h.ortho i i.property j j.property (fun he => hij (Subtype.ext he))
  have hn : q ≠ 0 := by linarith [h.qgt]
  rw [← h.proj i, ← h.proj j, g, frob_P, trP, trP, h.norm, h.norm,
      ← sq q, div_self (pow_ne_zero 2 hn)] at e
  exact sub_eq_zero.mp e

lemma Lines.subfamily (h : Lines q T) (hs : S ⊆ T) : Lines q S :=
  ⟨h.qgt,h.dim, fun A ha => h.repr A (hs ha),
    fun A ha B hb => h.ortho A (hs ha) B (hs hb)⟩

lemma Lines.diagonal (h : Lines q S) {A : Symm d} (ha : A ∈ S) :
    g q A A = q^2-1 := by
  let i : S := ⟨A,ha⟩
  change g q i.val i.val = _
  rw [← h.proj i, h.critical.pair, h.norm]

lemma Lines.independent (h : Lines q S) :
    LinearIndependent ℝ (fun i : S => i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have he := congrArg (fun A => g q A j.val) hc
  dsimp only at he
  rw [g_sum, sum_eq_single j] at he
  · rw [g_smul, h.diagonal j.property] at he
    have hz : c j * (q^2-1) = 0 := he.trans (by simp [g, frob, tr])
    exact (mul_eq_zero.mp hz).resolve_right h.critical.bne
  · intro i _ hi
    rw [g_smul, h.ortho _ i.property _ j.property (fun he => hi (Subtype.ext he)),mul_zero]
  · simp

lemma Lines.bound (h : Lines q S) : S.card ≤ (d+1).choose 2 := by
  simpa only [Symm, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Fintype.card_coe] using h.independent.fintype_card_le_finrank

lemma Lines.expand (h : Lines q T) (ht : T.card = (d+1).choose 2) (A : Symm d) :
    ∑ i : T, (g q A i.val / (q^2-1)) • i.val = A := by
  have hs : Submodule.span ℝ (Set.range (fun i : T => i.val)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card h.independent, Fintype.card_coe, ht]
    simp [Symm, Module.finrank_fintype_fun_eq_card, Sym2.card]
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show A ∈ Submodule.span ℝ (Set.range (fun i : T => i.val)) by rw [hs]; trivial)
  rw [← he]
  apply sum_congr rfl
  intro i _
  rw [g_sum, sum_eq_single i]
  · rw [g_smul, h.diagonal i.property, mul_div_cancel_right₀ _ h.critical.bne]
  · intro j _ hj
    rw [g_smul, h.ortho _ j.property _ i.property (fun e => hj (Subtype.ext e)), mul_zero]
  · simp

theorem Lines.exhaustive (h : Lines q T) (ht : T.card = (d+1).choose 2)
    (hst : S ⊆ T) (small : T.card - S.card ≤ d)
    (y : Vec d) (hy : ip y y = q) (hadd : ∀ A ∈ S, g q (P y) A = 0) :
    P y ∈ T := by
  let c := fun i : T => g q (P y) i.val / (q^2-1)
  let F := univ.filter (fun i : T => c i ≠ 0)
  have hf : F.card ≤ d := by
    have him : F.image Subtype.val ⊆ T \ S := by
      intro A hA
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
      refine mem_sdiff.mpr ⟨i.property, fun hs => (mem_filter.mp hi).2 ?_⟩
      simp [c, hadd _ hs]
    have hh := card_le_card him
    rw [card_image_of_injective _ Subtype.val_injective, card_sdiff hst] at hh
    exact hh.trans small
  let w : F → Vec d := fun i => h.vec i.val
  have hw : Critical q w := ⟨h.qgt, h.dim, fun i => h.norm i.val,
    fun i j hij => h.critical.angle i.val j.val (fun e => hij (Subtype.ext e))⟩
  have he : ∑ i : F, c i.val • P (w i) = P y := by
    simp only [w, h.proj]
    rw [← sum_subtype F (fun _ => Iff.rfl) (fun i : T => c i • i.val)]
    unfold F
    rw [sum_filter_of_ne (by intro i _ hn he; exact hn (by rw [he, zero_smul]))]
    exact h.expand ht (P y)
  obtain ⟨i,hi⟩ := support_one hw (fun i => c i.val)
    (fun i => (mem_filter.mp i.property).2) y hy he (by simpa using hf)
  rw [hi, show P (w i) = i.val.val from h.proj _]
  exact i.val.property

/-- Lemma 3.3. Any two completions coincide as sets of projectors. -/
theorem smallUnique (hT : Lines q T) (hU : Lines q U)
    (ht : T.card = (d+1).choose 2) (hu : U.card = (d+1).choose 2)
    (hst : S ⊆ T) (hsu : S ⊆ U) (small : T.card - S.card ≤ d) : T = U := by
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (le_of_eq (ht.trans hu.symm))
  intro A ha
  by_cases hs : A ∈ S
  · exact hst hs
  obtain ⟨y,hy,rfl⟩ := hU.repr _ ha
  apply hT.exhaustive ht hst small y hy
  intro C hc
  exact hU.ortho _ ha _ (hsu hc) (fun e => hs (e.symm ▸ hc))

end Gerzon.Geometry
