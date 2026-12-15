import Maximal

/-! Corollary 5.2 applied to completions of a fixed partial system. -/
noncomputable section
open Finset
open scoped Classical
namespace Gerzon.Geometry
variable {d : ℕ} {q : ℝ} {S T U : Finset (Symm d)}

private lemma unit_projector (h : Lines q T) (i : T) :
    P ((Real.sqrt q)⁻¹ • h.vec i) = ((Real.sqrt q)⁻¹ ^ 2) • i.val := by
  have hp : ∀ (z : Vec d) (c : ℝ), P (c • z) = c^2 • P z := by
    intro z c
    funext u
    induction u using Sym2.inductionOn with
    | _ a b => simp only [entryP,Pi.smul_apply,smul_eq_mul]; ring
  rw [hp,h.proj]

theorem largeUnique (hq : 11 ≤ q) (hT : Completes q S T) (hU : Completes q S U)
    (hk : (T.card:ℝ)-S.card < (q-1)*(q^2-1)) : T = U := by
  obtain ⟨hst,ht,ct⟩ := hT
  obtain ⟨hsu,hu,cu⟩ := hU
  let f : S → T := fun i => ⟨i.val,hst i.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun i : T => i.val) h)
  let s := univ.image f
  have hs : s.card = S.card := by rw [show s = _ from rfl,card_image_of_injective _ hf,
    card_univ,Fintype.card_coe]
  have hr := Uniqueness.overlap hq (by linarith [ht.dim] : (d:ℝ) ≤ q^2)
    ht.units hu.units (by rw [Fintype.card_coe,ct]) (by rw [Fintype.card_coe,cu]) s
    (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact ⟨⟨j.val,hsu j.property⟩, by rw [unit_projector,unit_projector]⟩)
    (by rw [Fintype.card_coe,hs]; exact hk)
  have hpos : 0 < q := by linarith
  have hne : (Real.sqrt q)⁻¹ ^ 2 ≠ 0 := by positivity
  apply eq_of_subset_of_card_le _ (cu.trans ct.symm).le
  intro A hA
  have h : P ((Real.sqrt q)⁻¹ • ht.vec ⟨A,hA⟩) ∈
      Set.range (fun i => P ((Real.sqrt q)⁻¹ • ht.vec i)) := ⟨⟨A,hA⟩,rfl⟩
  rw [hr] at h
  obtain ⟨j,hj⟩ := h
  simp only [unit_projector] at hj
  have hval : j.val = A := smul_right_injective _ hne hj
  exact hval ▸ j.property

end Gerzon.Geometry

/-! Proposition 6.1 for the maximum at a fixed angle, including attainment. -/
namespace Gerzon.Maximal
open Gerzon.Geometry
variable {m : ℕ} {α : ℝ}

def attainableAt (α : ℝ) (m n : ℕ) := ∃ x : Fin n → Vec m, System x α

def Nα (α : ℝ) (m : ℕ) := Nat.findGreatest (attainableAt α m) (N m)

theorem fixedRealizes (ha : 0 ≤ α ∧ α < 1) (m : ℕ) :
    attainableAt α m (Nα α m) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  refine ⟨fun _ => 0,ha,?_,?_⟩
  all_goals intro i; exact Fin.elim0 i

theorem fixedLower {n : ℕ} {x : Fin n → Vec m} (h : System x α) : n ≤ Nα α m :=
  Nat.le_findGreatest (by simpa using lower h) ⟨x,h⟩

/-- Even an arbitrarily indexed family is finite. -/
theorem familyFinite {ι : Type} {x : ι → Vec m} (h : System x α) : Finite ι := by
  by_contra hi
  haveI : Infinite ι := not_finite_iff_infinite.mp hi
  let e : Fin (Nα α m+1) → ι := fun i => Infinite.natEmbedding ι i.val
  have he : Function.Injective e :=
    fun _ _ h => Fin.ext ((Infinite.natEmbedding ι).injective h)
  have hs : System (x ∘ e) α := ⟨h.angle,fun i => h.unit _,fun i j hij =>
    h.equi _ _ (fun h => hij (he h))⟩
  exact Nat.not_succ_le_self _ (fixedLower hs)

theorem familyBound {ι : Type} {x : ι → Vec m} (h : System x α) :
    Nat.card ι ≤ Nα α m := by
  haveI := familyFinite h
  let e := (Finite.equivFin ι).symm
  exact fixedLower (x := x ∘ e) ⟨h.angle,fun _ => h.unit _,fun _ _ hij =>
    h.equi _ _ (fun he => hij (e.injective he))⟩

theorem maximumOverAngles (m : ℕ) :
    IsGreatest {n | ∃ a : ℝ, (0 ≤ a ∧ a < 1) ∧ n = Nα a m} (N m) := by
  constructor
  · obtain ⟨x,a,h⟩ := realizes m
    exact ⟨a,h.angle,le_antisymm (fixedLower h) (Nat.findGreatest_le _)⟩
  · rintro _ ⟨a,_,rfl⟩
    exact Nat.findGreatest_le _

theorem relativeMaximum (ha : 0 ≤ α ∧ α < 1) (hd : (m:ℝ)*α^2 < 1) :
    (Nα α m : ℝ) ≤ m*(1-α^2)/(1-m*α^2) := by
  obtain ⟨x,h⟩ := fixedRealizes ha m
  simpa only [Fintype.card_fin] using h.relative hd

end Gerzon.Maximal
end
