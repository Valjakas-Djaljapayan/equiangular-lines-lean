import Coordinates
import Full
import FurtherBounds
import Mathlib.Data.Nat.Find

/-! Sections 1, 6, 7 and 8. The maximum is taken over all real systems at any angle.
The two external angle results used in the paper are parameters of the relevant theorems. -/
noncomputable section
open scoped Classical
open Gerzon.Geometry Gerzon.Bounds
namespace Gerzon.Maximal
set_option maxHeartbeats 650000
variable {m n p k : ℕ} {x : Fin n → Vec m} {α : ℝ}

def attainable (m n : ℕ) : Prop := ∃ (x : Fin n → Vec m) (α : ℝ), System x α

def N (m : ℕ) := Nat.findGreatest (attainable m) (cap m)

lemma realizes (m : ℕ) : attainable m (N m) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  refine ⟨fun _ => 0,0,⟨by norm_num,by norm_num⟩,?_,?_⟩
  · intro i; exact Fin.elim0 i
  intro i; exact Fin.elim0 i

lemma absolute (m : ℕ) : N m ≤ cap m := Nat.findGreatest_le _

lemma lower {ι : Type} [Fintype ι] {y : ι → Vec m} (h : System y α) :
    Fintype.card ι ≤ N m := by
  have hu := h.absolute
  rw [cap_choose] at hu
  apply Nat.le_findGreatest hu
  let e := (Fintype.equivFin ι).symm
  exact ⟨y ∘ e,α,h.angle,fun i => h.unit _,fun i j hij =>
    h.equi _ _ (fun he => hij (e.injective he))⟩

lemma dim_eq (hp : 3 ≤ p) : p*p = d p+2 := by
  have := sq_mono hp
  unfold d
  omega

lemma unitCompletion {ι : Type} [Fintype ι] {y : ι → Vec m}
    (hp : 3 ≤ p) (ho : p%2=1) (hd : p*p=m+2)
    (h : System y (1/(p:ℝ))) (hc : Fintype.card ι + k = cap m)
    (hs : k ≤ L p) : ∃! T, Completes p (project p y) T := by
  obtain ⟨hl,he⟩ := h.toLines (by exact_mod_cast (show 1 < p by omega)) (realDimension hd)
  exact completion hp ho hl (by rw [he,cap_choose]; exact hc) hs

lemma forceTight {ι : Type} [Fintype ι] {y : ι → Vec m}
    (hp : 3 ≤ p) (ho : p%2=1) (hd : p*p=m+2)
    (h : System y (1/(p:ℝ))) (hc : cap m-L p ≤ Fintype.card ι) :
    N m = cap m := by
  have hu := h.absolute
  rw [cap_choose] at hu
  obtain ⟨T,⟨_,hT,ht⟩,_⟩ := unitCompletion hp ho hd h
    (k := cap m-Fintype.card ι) (by omega) (by omega)
  have e := lower hT.units
  rw [Fintype.card_coe,ht,cap_choose] at e
  exact le_antisymm (absolute _) e

theorem angle (hm : 7 ≤ m) (h : System x α) (hn : cap (m-1) < n)
    (hN : Interval.Neumann x) (hB : Interval.Balla x) :
    Submodule.span ℝ (Set.range x) = ⊤ ∧
      ∃ p : ℕ, 3 ≤ p ∧ p%2=1 ∧ p*p=m+2 ∧ α=1/(p:ℝ) := by
  have ht : 2*m < n := by
    have := Nat.mul_le_mul_right m hm
    rw [cap_prev] at hn; omega
  refine ⟨h.fullSpan (by simpa using hn),?_⟩
  obtain ⟨p,hp,ho,rfl⟩ := hN _ h (by simpa using ht)
  have hu := hB _ hp ho h
  have hl := Interval.relative_numeric hp h
  simp only [Fintype.card_fin] at hu hl
  exact ⟨p,hp,ho,angle_localization hm hn (le_max_iff.mp hu) hl,rfl⟩

def Cited (m : ℕ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → Vec m), Interval.Neumann x ∧ Interval.Balla x

lemma excluded (hm : 7 ≤ m) (he : Cited m) (hn : N m < cap m) :
    N m ≤ cap (m-1) ∨ ∃ p, 3 ≤ p ∧ p%2=1 ∧ m = d p ∧ L p < D p-N m := by
  by_cases hsmall : N m ≤ cap (m-1)
  · exact Or.inl hsmall
  obtain ⟨x,α,hx⟩ := realizes m
  obtain ⟨_,p,hp,ho,hd,rfl⟩ := angle hm hx (by omega) (he x).1 (he x).2
  have hd' : m = d p := by have := dim_eq hp; omega
  refine Or.inr ⟨p,hp,ho,hd',?_⟩
  by_contra! hc
  rw [D,← hd'] at hc
  exact hn.ne (forceTight hp ho hd hx (by rw [Fintype.card_fin]; omega))

theorem alternative (hm : 7 ≤ m) (he : Cited m) :
    N m = cap m ∨ N m ≤ (m*m-5)/2 := by
  rcases (absolute m).eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr (global_gap hm (excluded hm he h))

theorem noncritical (hm : 7 ≤ m) (he : Cited m)
    (hne : ∀ p : ℕ, 3 ≤ p → p%2=1 → p*p ≠ m+2) :
    N m ≤ cap (m-1) := by
  by_contra! hn
  obtain ⟨x,α,hx⟩ := realizes m
  obtain ⟨_,p,hp,ho,hd,_⟩ := angle hm hx hn (he x).1 (he x).2
  exact hne p hp ho hd

theorem critical (hp : 3 ≤ p) (ho : p%2=1) (he : Cited (d p))
    (hn : N (d p) < D p) : N (d p) ≤ D p-L p-1 := by
  have hd := dim_eq hp
  have hb : 7 ≤ d p := by have := sq_mono hp; omega
  rcases excluded hb he hn with hs | ⟨r,hr,hr',hd',hu⟩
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

end Gerzon.Maximal
end

noncomputable section
open scoped Classical
open Gerzon.Geometry Gerzon.Bounds
namespace Gerzon.Maximal
set_option maxHeartbeats 700000
variable {m n p k : ℕ} {x : Fin n → Vec m} {α : ℝ}

lemma sizeOne (hp : 5 ≤ p) : ((D p - 1 : ℕ) : ℝ) = Hole.n p := by
  have hd := dim_eq (p := p) (by omega)
  have hd' : (p:ℝ)^2 = d p + (2:ℝ) := realDimension hd
  have h2 : D p * 2 = d p * (d p+1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self (d p)).two_dvd
  have hD : (D p:ℝ)*2 = (d p:ℝ)*(d p+1:ℝ) := by exact_mod_cast h2
  have hd0 : 1 ≤ d p := by have := sq_mono hp; omega
  have hpos : 1 ≤ D p := by
    have hh := Nat.mul_le_mul hd0 (Nat.add_le_add_right hd0 1)
    omega
  rw [Nat.cast_sub hpos,Nat.cast_one,Hole.n,hd']
  linarith only [hD]

lemma scaledSystem (hq : 1 < (p:ℝ)) (h : System x (1/(p:ℝ))) :
    let y := fun i => Real.sqrt p • x i
    (∀ i, ip (y i) (y i) = (p:ℝ)) ∧ ∀ i j, i ≠ j → ip (y i) (y j)^2 = 1 := by
  intro y
  have hh := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · unfold y; rw [ip_scale,hh,h.unit,mul_one]
  unfold y
  rw [ip_scale,hh,mul_pow,← sq_abs (ip _ _),h.equi i j hij,← mul_pow,
    mul_one_div,div_self (by linarith : (p:ℝ) ≠ 0),one_pow]

lemma span_tight {ι : Type} [Fintype ι] {v : ι → Vec m}
    (hp : 3 ≤ p) (ho : p%2=1)
    (hn : ∀ i, ip (v i) (v i) = (p:ℝ)) (he : ∀ i j, i ≠ j → ip (v i) (v j)^2=1)
    (hr : (columns v).rank = d p) (hc : D p - L p ≤ Fintype.card ι) :
    N (d p) = D p := by
  have hq : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hx : System (fun i => (Real.sqrt p)⁻¹ • inSpan v i) (1/(p:ℝ)) :=
    unitFromScaled hq (fun i => by rw [inSpan_ip,hn])
      (fun i j hne => by rw [inSpan_ip,he i j hne])
  have hs : Module.finrank ℝ (space v) = d p := by rw [space_dim,hr]
  have hd := dim_eq hp
  have h := forceTight hp ho (by omega : p*p=Module.finrank ℝ (space v)+2) hx
    (by rw [hs];exact hc)
  rw [hs] at h
  exact h

lemma oneTilt (hp : 5 ≤ p) (ho : p%2 = 1) (hm : m ≤ Gerzon.Bounds.R p)
    {y : Fin (D p - 1) → Vec m} (hy : System y (1/(p:ℝ))) :
    N (d p) = D p := by
  let v := fun i => Real.sqrt p • y i
  have hp' : 5 ≤ (p:ℝ) := by exact_mod_cast hp
  obtain ⟨hn,he⟩ := scaledSystem (by linarith) hy
  have hu : Hole.Data p v := ⟨hp',by rw [Fintype.card_fin,sizeOne hp],hn,he⟩
  have hodd : Hole.IsOdd p := by
    refine ⟨(↑(p/2 : ℕ) : ℤ),?_⟩
    have hnat : p = 2*(p/2)+1 := by omega
    exact_mod_cast hnat
  have hr : (columns v).rank ≤ Gerzon.Bounds.R p :=
    (by simpa using (columns v).rank_le_card_height : (columns v).rank ≤ m).trans hm
  have hr' : ((columns v).rank : ℝ) ≤ Hole.extent p := by
    rw [R_expand] at hr
    unfold Hole.extent
    have hu' : ((columns v).rank : ℝ) ≤ p*(p:ℝ)+4*p+1 := by exact_mod_cast hr
    linarith
  have hdim : (columns v).rank = d p := by
    have h0 := (Hole.ambient_one hu hodd hr').1
    have h1 := realDimension (dim_eq (p := p) (by omega))
    exact_mod_cast (by linarith only [h0,h1] : ((columns v).rank : ℝ) = (d p : ℝ))
  apply span_tight (by omega : 3 ≤ p) ho hn he hdim
  rw [Fintype.card_fin]
  have := (L_bounds (by omega : 3 ≤ p) ho).1
  omega

lemma truncate (h : System x α) {k : ℕ} (hk : k ≤ n) :
    ∃ y : Fin k → Vec m, System y α := by
  let e : Fin k → Fin n := Fin.castLE hk
  exact ⟨x ∘ e,h.angle,fun i => h.unit _, fun i j hij => h.equi _ _
    (fun he => hij (Fin.ext (congrArg (fun z : Fin n => z.val) he)))⟩

theorem interval_one (hp : 19 ≤ p) (ho : p%2 = 1) (hm : m ≤ Gerzon.Bounds.R p)
    (hc : Cited m) (hex : N (d p) < D p) : N m ≤ D p - 2 := by
  by_contra! hn
  obtain ⟨x,α,hx⟩ := realizes m
  obtain ⟨y,hy⟩ := truncate hx (by omega : D p - 1 ≤ N m)
  have hlim := (L_bounds (by omega : 3 ≤ p) ho).1
  obtain ⟨rfl,_⟩ := Interval.large (hc y).1 (hc y).2 hy hp ho hm
    (by rw [Fintype.card_fin]; omega)
  exact hex.ne (oneTilt (by omega) ho hm hy)

end Gerzon.Maximal
end
