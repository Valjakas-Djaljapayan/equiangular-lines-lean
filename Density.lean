import EvenMoment
import EvenDual
import LatticeDet
import ParityBasis
import NumericTables

/-! A direct proof of the arithmetic exclusion needed for the density
argument. It suffices to treat the subprogression q = 24j + 21.
There is no appeal to any external nonexistence result in positiveDensity. -/
noncomputable section
namespace Gerzon.Even
open Gerzon.Geometry Gerzon.Bounds Gerzon.Maximal Finset
set_option maxHeartbeats 700000

theorem latticeExclusion {n m q : ℕ} {v : Fin n → Vec m} (hm : m%4=3) (hq : q%4=1)
    (hsp : Submodule.span ℝ (Set.range v) = ⊤)
    (hv : ∀ i, ip (v i) (v i) = (q : ℝ))
    (he : ∀ i j, i ≠ j → ip (v i) (v j) ^ 2 = 1)
    (hl : ∀ w, (∀ i, ∃ z : ℤ, ip (v i) w = (z:ℝ)) → ∃ z : ℤ, ip w w = (z:ℝ)) :
    False := by
  cases m with
  | zero => omega
  | succ r =>
    obtain ⟨b,A,hc,_,hA,ha,hh,h₁,h₂⟩ := parityBasis hsp hq hv he
    exact impossible A (gramSymm b A hA) (gramPos b A hA) (by omega) ha hh h₁ h₂
      (gramDual b A hA hc hl)

lemma endpoint {p : ℕ} (hp : 3 ≤ p) (ho : p%4=1)
    (hl : ∀ (v : Fin (D p) → Vec (d p)),
      Residual (p:ℝ) v (fun _ : Fin 0 => 0) →
      ∀ w, (∀ i, ∃ z : ℤ, ip (v i) w = (z:ℝ)) → ∃ z : ℤ, ip w w = (z:ℝ)) :
    N (d p) < D p := by
  apply lt_of_le_of_ne (absolute (d p))
  intro hN
  have hr := realizes (d p)
  rw [hN] at hr
  obtain ⟨x,α,h⟩ := hr
  have hd := dim_eq hp
  have hm : 7 ≤ d p := by nlinarith
  have hc : cap (d p-1) < D p := by
    rw [cap_prev,D,cap_expand]
    have := Nat.mul_le_mul_right (d p) hm
    omega
  obtain ⟨hsp,r,hr,_,h₁,rfl⟩ := angleRigid hm h hc
  have hrp : r=p := by nlinarith
  subst r
  let v := fun i => Real.sqrt p • x i
  have hres := emptyResidual hp h
  have hs : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← hsp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h₀ : Real.sqrt p ≠ 0 := by
      have hp0 : 0 < p := by omega
      positivity
    have hi := (Submodule.span ℝ (Set.range v)).smul_mem (Real.sqrt p)⁻¹
      (Submodule.subset_span (Set.mem_range_self (f:=v) i))
    rw [show v i=Real.sqrt p • x i from rfl,inv_smul_smul₀ h₀] at hi
    exact hi
  have hm' : d p%4=3 := by
    have hh : p*p%4=1 := by rw [Nat.mul_mod,ho]
    omega
  exact latticeExclusion hm' ho hs hres.norm hres.angle (hl v hres)

theorem sieveEndpoint (j : ℕ)
    (hs : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p*p ∣ (12*j+10)*(12*j+10+1)) :
    N (d (24*j+21)) < D (24*j+21) := by
  apply endpoint (by omega) (by omega)
  exact fun _ h => dualLength h rfl hs

theorem endpoint21 : N (d 21) < D 21 := by
  apply sieveEndpoint 0
  intro p hp h3 hd
  change p*p ∣ 110 at hd
  have hle : p*p ≤ 110 := Nat.le_of_dvd (by decide) hd
  have h10 : p ≤ 10 := by nlinarith
  have hne : p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by omega
  rcases hne with h|h|h|h|h|h|h|h <;> subst p <;> norm_num at hd

theorem concrete21 : Gerzon.Bounds.R 21=526 ∧ Comparison 21 439 526 96579 96358 96578 :=
  comparison21 endpoint21

open Gerzon.Sieve
open scoped Classical
/-- A lower bound proportional to Y for the good odd parameters below Y.
Constants deliberately allow discarding the entire finite initial segment. -/
theorem positiveDensity :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, Y ≤ 384 * ((range Y).filter intervalOK).card := by
  let A := 3*margin+101
  refine ⟨192*(A+1024),?_⟩
  intro Y hY
  let X := Y/24
  let T := good X \ range A
  have hx : 1024 ≤ X := by unfold X; omega
  have hh : X ≤ 4*T.card + 4*A := by
    have hb := good_count X
    have ht := card_le_card_sdiff_add_card (s := good X) (t := range A)
    rw [card_range] at ht
    unfold T
    omega
  let f : ℕ → ℕ := fun j => 24*j+21
  have hfi : Function.Injective f := by intro a b h; unfold f at h; omega
  have hi : T.image f ⊆ (range Y).filter intervalOK := by
    intro p h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hg,ha⟩ := mem_sdiff.mp hj
    have hj' := mem_range.mp (mem_sdiff.mp hg).1
    have hlo : A ≤ j := by simpa using ha
    obtain ⟨he,h8,h3,hs⟩ := progression hx hg
    have hn := sieveEndpoint j hs
    have hp : 3*margin+101 ≤ f j := by change A ≤ 24*j+21; omega
    have ho : f j%2=1 := by unfold f; omega
    refine mem_filter.mpr ⟨mem_range.mpr ?_,ho,?_⟩
    · unfold f; unfold X at hj'; omega
    intro m _ hm
    have hmain := intervalStrong hp ho hm hn
    rwa [L, if_neg (show ¬f j < 101 by omega)] at hmain
  have hh' := card_le_card hi
  rw [card_image_of_injective _ hfi] at hh'
  unfold X at hh
  omega

end Gerzon.Even
end
