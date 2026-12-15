import DenseBound
import Neumann
import TightDesign

/-! Angle rigidity and the global alternative without any external input. -/
noncomputable section
open Gerzon.Geometry Gerzon.Bounds
namespace Gerzon.Maximal
set_option maxHeartbeats 600000
variable {m n p k : ℕ} {x : Fin n → Vec m} {α : ℝ}

theorem angleRigid (hm : 7 ≤ m) (h : System x α) (hn : cap (m-1) < n)
    :
    Submodule.span ℝ (Set.range x) = ⊤ ∧
      ∃ p : ℕ, 3 ≤ p ∧ p%2=1 ∧ p*p=m+2 ∧ α=1/(p:ℝ) := by
  have ht : 2*m < n := by
    have := Nat.mul_le_mul_right m hm
    rw [cap_prev] at hn; omega
  refine ⟨h.fullSpan (by simpa using hn),?_⟩
  obtain ⟨p,hp,ho,rfl⟩ := OddAngle.oddReciprocal h ht
  have hd := hn
  rw [cap_prev] at hd
  have hmul := Nat.mul_le_mul_right m hm
  have h4 : 29 ≤ n → 4*(m-1) ≤ n := by
    intro h29
    by_cases h8 : m ≤ 8
    · omega
    have := Nat.mul_le_mul_right m (by omega : 9 ≤ m)
    omega
  have h5 : m*m ≤ 5*n := by omega
  have hu := Dense.bound hp ho h h4 h5
  have hl := Interval.relative_numeric hp h
  rw [Fintype.card_fin] at hl
  exact ⟨p,hp,ho,angle_localization hm hn (Or.inl hu) hl,rfl⟩

lemma excludedDense (hm : 7 ≤ m) (hn : N m < cap m) :
    N m ≤ cap (m-1) ∨ ∃ p, 3 ≤ p ∧ p%2=1 ∧ m = d p ∧ L p < D p-N m := by
  by_cases hsmall : N m ≤ cap (m-1)
  · exact Or.inl hsmall
  obtain ⟨x,α,hx⟩ := realizes m
  obtain ⟨_,p,hp,ho,hd,rfl⟩ := angleRigid hm hx (by omega)
  have hd' : m = d p := by have := dim_eq hp; omega
  refine Or.inr ⟨p,hp,ho,hd',?_⟩
  by_contra! hc
  rw [D,← hd'] at hc
  exact hn.ne (forceTight hp ho hd hx (by rw [Fintype.card_fin]; omega))

theorem globalAlternative (hm : 7 ≤ m) :
    N m = cap m ∨ N m ≤ (m*m-5)/2 := by
  rcases (absolute m).eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr (global_gap hm (excludedDense hm h))

theorem otherDimension (hm : 7 ≤ m)
    (hne : ∀ p : ℕ, 3 ≤ p → p%2=1 → p*p ≠ m+2) :
    N m ≤ cap (m-1) := by
  by_contra! hn
  obtain ⟨x,α,hx⟩ := realizes m
  obtain ⟨_,p,hp,ho,hd,_⟩ := angleRigid hm hx hn
  exact hne p hp ho hd

theorem criticalDimension (hp : 3 ≤ p) (ho : p%2=1)
    (hn : N (d p) < D p) : N (d p) ≤ D p-L p-1 := by
  have hd := dim_eq hp
  have hb : 7 ≤ d p := by have := sq_mono hp; omega
  rcases excludedDense hb hn with hs | ⟨r,hr,hr',hd',hu⟩
  · have hl := L_lt_d hp
    rw [cap_prev] at hs
    rw [D,cap_expand]
    omega
  have heq : r = p := by
    have h := dim_eq hr
    have hs : r*r=p*p := by omega
    nlinarith
  subst r
  exact (critical_gap hp ho hu).1


lemma excludeDesign (hp : 3 ≤ p) (he : ¬ TightDesign p) : N (d p) < D p := by
  apply lt_of_le_of_ne (absolute (d p))
  intro hN
  have hr := realizes (d p)
  rw [hN] at hr
  obtain ⟨y,α,h⟩ := hr
  have hd := dim_eq hp
  have hm : 7 ≤ d p := by have := sq_mono hp; omega
  have hc : cap (d p-1) < D p := by
    rw [cap_prev,D,cap_expand]
    have := Nat.mul_le_mul_right (d p) hm
    omega
  obtain ⟨_,r,hr,_,h₁,rfl⟩ := angleRigid hm h hc
  have hrp : r=p := by nlinarith
  subst r
  exact he (designOfSystem hp h)

end Gerzon.Maximal
end
