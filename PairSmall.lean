import PairRank
import Rayleigh

/-!
The one- and two-dimensional cases of the pairing-rank lemma.
Equality with dim U forces all B_{β(x,y)}, y in U, to factor through U.
Then a positive definite pencil on U has a singular member.
-/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
set_option maxHeartbeats 900000

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {V U : Submodule ℝ W}

theorem coeff_swap (hs : Symmetric β) (hf : IsFlat β) (x y w a : W) :
    coeff β (β x y) w a = ⟪β x w, β y a⟫ := by
  rw [coeff_apply, hs x y, hf y x w a, hs w x]

theorem coeff_symm (hs : Symmetric β) (e : E) (x y : W) :
    coeff β e x y = coeff β e y x := by
  rw [coeff_apply, coeff_apply, hs x y]

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]

private theorem reduction (hs : Symmetric β) (hf : IsFlat β)
    (hn : NoZeros β V U) (hp : pairRank (supportSpan β V) (supportSpan β U) ≤ finrank ℝ U)
    {x : W} (hx : x ∈ V) (hx0 : x ≠ 0) :
    ∀ w : W, ∃ u ∈ U, ∀ y ∈ U, coeff β (β x y) w = coeff β (β x y) u := by
  let A := supportSpan β V
  let B := supportSpan β U
  let J := (β x).comp U.subtype
  let H := LinearMap.range J
  let K := A ⊓ Bᗮ
  have hH : H ≤ A := by
    rintro _ ⟨u,rfl⟩
    exact mem_support hx u.val
  have hB : H ≤ B := by
    rintro _ ⟨u,rfl⟩
    change β x u.val ∈ B
    rw [hs]
    exact mem_support u.property x
  have hHK : H ⊓ K = ⊥ :=
    le_bot_iff.mp ((inf_le_inf hB (show K ≤ Bᗮ from inf_le_right)).trans
      B.inf_orthogonal_eq_bot.le)
  have hJ : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra hu0
    exact hn x hx u.val u.property hx0 (fun h => hu0 (Subtype.ext h)) hu
  have hdim : finrank ℝ H = finrank ℝ U := LinearMap.finrank_range_of_inj hJ
  have hsup : H ⊔ K = A := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hH inf_le_left)
    change finrank ℝ A ≤ finrank ℝ (H ⊔ K : Submodule ℝ E)
    have h := H.finrank_sup_add_finrank_inf_eq K
    rw [hHK,finrank_bot] at h
    change pairRank A B ≤ finrank ℝ U at hp
    have hadd : pairRank A B + finrank ℝ K = finrank ℝ A := pairRank_add A B
    omega
  intro w
  have hm : β x w ∈ H ⊔ K := by rw [hsup]; exact mem_support hx w
  obtain ⟨_,⟨u,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp hm
  refine ⟨u.val,u.property,?_⟩
  intro y hy
  apply LinearMap.ext
  intro a
  have ho : ⟪z, β y a⟫ = 0 := (B.mem_orthogonal' z).mp hz.2 _ (mem_support hy a)
  rw [coeff_swap hs hf, coeff_swap hs hf, ← he, inner_add_left, ho, add_zero]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem reducedRank (hr : NoRankOne β)
    {x y : W} (hxy : β x y ≠ 0)
    (red : ∀ w : W, ∃ u ∈ U, coeff β (β x y) w = coeff β (β x y) u) :
    2 + finrank ℝ (LinearMap.ker ((coeff β (β x y)).comp U.subtype)) ≤ finrank ℝ U := by
  let G := coeff β (β x y)
  have he : LinearMap.range (G.comp U.subtype) = LinearMap.range G := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      exact ⟨u.val,rfl⟩
    · rintro _ ⟨w,rfl⟩
      obtain ⟨u,hu,hw⟩ := red w
      exact ⟨⟨u,hu⟩,hw.symm⟩
  have hne : LinearMap.range G ≠ ⊥ := by
    intro hz
    have hmem : G x ∈ LinearMap.range G := ⟨x,rfl⟩
    rw [hz, Submodule.mem_bot] at hmem
    have hz' : ⟪β x y, β x y⟫ = 0 := LinearMap.congr_fun hmem y
    exact hxy (inner_self_eq_zero.mp hz')
  have hpos : finrank ℝ (LinearMap.range G) ≠ 0 :=
    fun h => hne (Submodule.finrank_eq_zero.mp h)
  have hnot : finrank ℝ (LinearMap.range G) ≠ 1 := hr _
  have hdim := (G.comp U.subtype).finrank_range_add_finrank_ker
  rw [he] at hdim
  change 2 + finrank ℝ (LinearMap.ker (G.comp U.subtype)) ≤ finrank ℝ U
  omega

/-- If U is a line or a plane, a nonsingular pairing with a nonzero V
must have rank strictly larger than dim U. -/
theorem smallPair (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (hV : V ≠ ⊥) (hU : U ≠ ⊥) (hn : NoZeros β V U) (hu : finrank ℝ U ≤ 2) :
    finrank ℝ U < pairRank (supportSpan β V) (supportSpan β U) := by
  by_contra! hp
  obtain ⟨x,hx,hx0⟩ := V.ne_bot_iff.mp hV
  obtain ⟨t,ht,ht0⟩ := U.ne_bot_iff.mp hU
  have red := reduction hs hf hn hp hx hx0
  have rank : ∀ y ∈ U, y ≠ 0 →
      2 + finrank ℝ (LinearMap.ker ((coeff β (β x y)).comp U.subtype)) ≤ finrank ℝ U := by
    intro y hy hy0
    apply reducedRank hr (hn x hx y hy hx0 hy0)
    intro w
    obtain ⟨u,hu',hw⟩ := red w
    exact ⟨u,hu',hw y hy⟩
  have hdim : finrank ℝ U = 2 := by have := rank t ht ht0; omega
  obtain ⟨z,hz,hred⟩ := red x
  let D (r : W) := (coeff β (β x r)).compl₁₂ U.subtype U.subtype
  have hA : ∀ u : U, u ≠ 0 → 0 < D z u u := by
    intro u hu0
    change 0 < coeff β (β x z) u.val u.val
    have he := LinearMap.congr_fun (hred u.val u.property) u.val
    rw [coeff_swap hs hf, coeff_swap hs hf] at he
    rw [coeff_apply, ← he, ← coeff_apply, coeff_swap hs hf, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr
      (hn x hx u.val u.property hx0 (fun h => hu0 (Subtype.ext h)))) 2
  have hline : span ℝ {z} < U := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hz) ?_
    intro he
    by_cases hz0 : z = 0
    · exact hU (he.symm.trans (Submodule.span_singleton_eq_bot.mpr hz0))
    · have hh := finrank_span_singleton (K := ℝ) hz0
      rw [he,hdim] at hh
      omega
  obtain ⟨y,hy,hyz⟩ := SetLike.exists_of_lt hline
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hU
  have sd : ∀ r (v w : U), D r v w = D r w v :=
    fun r v w => coeff_symm hs (β x r) v.val w.val
  obtain ⟨c,v,hv0,hv⟩ := rayleigh (D z) (D y) hA (sd z) (sd y)
  let r := y - c • z
  have hrU : r ∈ U := U.sub_mem hy (U.smul_mem c hz)
  have hr0 : r ≠ 0 := fun h =>
    hyz (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  let G := coeff β (β x r)
  have hrow : ∀ w ∈ U, G v.val w = 0 := by
    intro w hw
    change ⟪β x (y-c • z), β v.val w⟫ = 0
    rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left]
    exact sub_eq_zero.mpr (hv ⟨w,hw⟩)
  have hker : v ∈ LinearMap.ker (G.comp U.subtype) := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro w
    obtain ⟨u,hum,he⟩ := red w
    change G v.val w = 0
    rw [show G v.val w = G w v.val from coeff_symm hs _ _ _,
      show G w = G u from he r hrU,
      show G u v.val = G v.val u from coeff_symm hs _ _ _,hrow u hum]
  have hnker : LinearMap.ker (G.comp U.subtype) ≠ ⊥ :=
    Submodule.ne_bot_iff _ |>.mpr ⟨v,hker,hv0⟩
  have hpos : finrank ℝ (LinearMap.ker (G.comp U.subtype)) ≠ 0 :=
    fun h => hnker (Submodule.finrank_eq_zero.mp h)
  have hfin : 2 + finrank ℝ (LinearMap.ker (G.comp U.subtype)) ≤ finrank ℝ U := rank r hrU hr0
  omega

end Gerzon.Flat
