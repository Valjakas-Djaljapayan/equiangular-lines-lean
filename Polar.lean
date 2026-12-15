import Pairing
import Refinement
import Threshold


/-!
§4, regular elements. Instead of differentiating minors we perturb a
linear map on (ker Jₓ)ᗮ × ℝ, whose last basis vector is sent to Jᵧ u.
Injectivity is open in finite dimensions. If Jᵧu ≠ 0, small nonzero
perturbations thus contradict maximality of rank.
-/
noncomputable section
open Module Submodule Metric
open scoped RealInnerProductSpace
namespace Gerzon.Flat

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {V : Submodule ℝ W}

omit [FiniteDimensional ℝ E] in
private theorem openInjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (F G : X →ₗ[ℝ] E) (hf : Function.Injective F) :
    ∃ t : ℝ, t ≠ 0 ∧ Function.Injective (F + t • G) := by
  let f := LinearMap.toContinuousLinearMap F
  let g := LinearMap.toContinuousLinearMap G
  have ho : IsOpen {t : ℝ | Function.Injective (f + t • g)} :=
    ContinuousLinearMap.isOpen_injective.preimage
      (show Continuous (fun t : ℝ => f+t • g) from continuous_const.add
        (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ {t : ℝ | Function.Injective (f+t • g)} := by
    change Function.Injective (f + (0 : ℝ) • g)
    rw [zero_smul,add_zero]
    exact hf
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hr2 : 0 < r/2 := by linarith
  have hmem : r/2 ∈ ball (0 : ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr2]
    linarith
  exact ⟨r/2,hr2.ne',hh hmem⟩

omit [FiniteDimensional ℝ W] in
theorem existsMaxRank (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (V : Submodule ℝ W) :
    ∃ x ∈ V, ∀ y ∈ V,
      finrank ℝ (LinearMap.range (β y)) ≤ finrank ℝ (LinearMap.range (β x)) := by
  let f := fun x => finrank ℝ (LinearMap.range (β x))
  have hf : (f '' (V : Set W)).Finite := by
    apply (Set.finite_Iic (finrank ℝ E)).subset
    rintro _ ⟨y,_,rfl⟩
    exact (LinearMap.range (β y)).finrank_le
  obtain ⟨x,hx,hm⟩ := Set.Finite.exists_maximal_wrt' f V hf ⟨0,V.zero_mem⟩
  refine ⟨x,hx,?_⟩
  intro y hy
  change f y ≤ f x
  exact le_of_not_gt (fun h => h.ne (hm y hy h.le))

theorem regularKernel (hf : IsFlat β) {x : W} (hx : x ∈ V)
    (hm : ∀ y ∈ V, finrank ℝ (LinearMap.range (β y)) ≤
      finrank ℝ (LinearMap.range (β x))) {y : W} (hy : y ∈ V)
    {u : W} (hu : β x u = 0) : β y u = 0 := by
  by_contra hne
  let K := LinearMap.ker (β x)
  let M := Kᗮ
  let F : M × ℝ →ₗ[ℝ] E := ((β x).comp M.subtype).coprod
    (LinearMap.toSpanSingleton ℝ E (β y u))
  let G : M × ℝ →ₗ[ℝ] E := ((β y).comp M.subtype).coprod 0
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v,c⟩ hv
    change β x v.val + c • β y u = 0 at hv
    have ho : ⟪β x v.val, β y u⟫ = 0 := by
      rw [hf x v.val y u, hu, inner_zero_right]
    have hc : c = 0 := by
      have hzero : ⟪β x v.val + c • β y u, β y u⟫ = 0 := by rw [hv,inner_zero_left]
      rw [inner_add_left,ho,zero_add,real_inner_smul_left] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right (fun hh => hne (inner_self_eq_zero.mp hh))
    rw [hc,zero_smul,add_zero] at hv
    have hm' : v.val ∈ K ⊓ Kᗮ := ⟨hv,v.property⟩
    rw [K.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm'
    have hv0 : v = 0 := Subtype.ext hm'
    simp [hv0,hc]
  obtain ⟨t,ht,hi⟩ := openInjection F G hinj
  have hsub : LinearMap.range (F+t • G) ≤ LinearMap.range (β (x+t • y)) := by
    rintro _ ⟨⟨v,c⟩,rfl⟩
    refine ⟨v.val+(c/t) • u,?_⟩
    change β (x+t • y) (v.val+(c/t) • u) =
      β x v.val + c • β y u + t • (β y v.val + (0 : E))
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hu,smul_zero,
      add_zero,zero_add,smul_add,smul_smul,mul_div_cancel₀ _ ht,div_mul_cancel₀ _ ht]
    rw [add_right_comm]
  have hle := (Submodule.finrank_mono hsub).trans (hm _ (V.add_mem hx (V.smul_mem t hy)))
  rw [LinearMap.finrank_range_of_inj hi,finrank_prod,finrank_self] at hle
  have hdim : finrank ℝ K + finrank ℝ M = finrank ℝ W := K.finrank_add_finrank_orthogonal
  have hdim' : finrank ℝ (LinearMap.range (β x)) + finrank ℝ K = finrank ℝ W :=
    (β x).finrank_range_add_finrank_ker
  omega

/-- The regular element realizes the full common annihilator. -/
theorem regularElement (hs : Symmetric β) (hf : IsFlat β) (V : Submodule ℝ W) :
    ∃ x ∈ V, LinearMap.ker (β x) = annihilator β V := by
  obtain ⟨x,hx,hm⟩ := existsMaxRank β V
  refine ⟨x,hx,?_⟩
  apply le_antisymm
  · intro u hu v hv
    rw [hs u v]
    exact regularKernel hf hx hm hv hu
  · intro u hu
    change β x u = 0
    rw [hs x u]
    exact hu x hx

/-- Equation ref-regular. -/
theorem regularRank (hs : Symmetric β) (hf : IsFlat β) (V : Submodule ℝ W) :
    finrank ℝ (annihilator β V)ᗮ ≤ finrank ℝ (supportSpan β V) := by
  obtain ⟨x,hx,hker⟩ := regularElement hs hf V
  have hsub : LinearMap.range (β x) ≤ supportSpan β V := by
    rintro _ ⟨w,rfl⟩
    exact mem_support hx w
  have hr := (β x).finrank_range_add_finrank_ker
  rw [hker] at hr
  have := (annihilator β V).finrank_add_finrank_orthogonal
  have := Submodule.finrank_mono hsub
  omega

end Gerzon.Flat
end


/-! Maximal and minimal elements in the finite-height lattice of
subspaces closed under double annihilation. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {A B T : Submodule ℝ W}

def ClosedFor (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (A : Submodule ℝ W) : Prop :=
  annihilator β (annihilator β A) = A

theorem ann_anti (h : A ≤ B) : annihilator β B ≤ annihilator β A :=
  fun _ hv x hx => hv x (h hx)

theorem le_double (hs : Symmetric β) (A : Submodule ℝ W) :
    A ≤ annihilator β (annihilator β A) := by
  intro a ha w hw
  rw [hs]
  exact hw a ha

theorem closedAnn (hs : Symmetric β) (A : Submodule ℝ W) :
    ClosedFor β (annihilator β A) :=
  le_antisymm (ann_anti (le_double hs A)) (le_double hs _)

theorem closedBot (hk : ∀ x, (∀ y, β x y = 0) → x = 0) :
    ClosedFor β ⊥ := by
  change annihilator β (annihilator β ⊥) = ⊥
  apply le_bot_iff.mp
  intro x hx
  rw [Submodule.mem_bot]
  apply hk
  intro y
  apply hx y
  intro z hz
  rw [Submodule.mem_bot] at hz
  simp [hz]

theorem closedTop (hs : Symmetric β) : ClosedFor β ⊤ := top_unique (le_double hs ⊤)

theorem ann_strict (hs : Symmetric β) (ha : ClosedFor β A) (hab : A < B) :
    annihilator β B < annihilator β A := by
  apply lt_of_le_of_ne (ann_anti hab.le)
  intro he
  apply not_le_of_gt hab
  have h := le_double hs B
  rw [he,show annihilator β (annihilator β A) = A from ha] at h
  exact h

structure Cover (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (A B : Submodule ℝ W) : Prop where
  lower : ClosedFor β A
  upper : ClosedFor β B
  lt : A < B
  step : ∀ C, ClosedFor β C → A < C → C ≤ B → C = B

theorem coverNoZeros (hs : Symmetric β) (h : Cover β A B)
    {L H : Submodule ℝ W} (hl : L ≤ B) (hdl : Disjoint A L)
    (hh : H ≤ annihilator β A) (hdh : Disjoint (annihilator β B) H) :
    NoZeros β L H := by
  intro x hx y hy hx0 hy0 hxy
  let S := A ⊔ span ℝ {x}
  let C := annihilator β (annihilator β S)
  have hS : S ≤ B := sup_le h.lt.le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hl hx))
  have hSC : S ≤ C := le_double hs S
  have hac : A < C := by
    refine lt_of_le_of_ne (le_sup_left.trans hSC) ?_
    intro he
    have hxc : x ∈ C := hSC (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩))
    rw [← he] at hxc
    exact hx0 (Submodule.disjoint_def.mp hdl x hxc hx)
  have hcb : C ≤ B := (ann_anti (ann_anti hS)).trans (show annihilator β (annihilator β B) = B from h.upper).le
  have hce : C = B := h.step _ (closedAnn hs _) hac hcb
  have hys : y ∈ annihilator β S := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add, hh hy a ha, map_smul, hs y x, hxy, smul_zero, zero_add]
  have hyb : y ∈ annihilator β B := by
    rw [← hce]
    exact le_double hs _ hys
  exact hy0 (Submodule.disjoint_def.mp hdh y hyb hy)

variable [FiniteDimensional ℝ W]

private theorem dimImageFinite (s : Set (Submodule ℝ W)) :
    ((fun A : Submodule ℝ W => finrank ℝ A) '' s).Finite := by
  apply (Set.finite_Iic (finrank ℝ W)).subset
  rintro _ ⟨A,_,rfl⟩
  exact A.finrank_le

/-- Locate the adjacent closed subspaces on opposite sides of dimension v.
Maximize the lower dimension, then minimize the upper dimension. -/
theorem findCover (hk : ∀ x, (∀ y, β x y = 0) → x = 0)
    (ht : ClosedFor β T) {v : ℕ} (hv : 1 ≤ v) (hvt : v ≤ finrank ℝ T) :
    ∃ A B, Cover β A B ∧ B ≤ T ∧ finrank ℝ A < v ∧ v ≤ finrank ℝ B := by
  let low := {A : Submodule ℝ W | ClosedFor β A ∧ A ≤ T ∧ finrank ℝ A < v}
  have hbot : (⊥ : Submodule ℝ W) ∈ low :=
    ⟨closedBot hk,bot_le,by rw [finrank_bot]; omega⟩
  obtain ⟨A,hA,maxA⟩ := Set.Finite.exists_maximal_wrt' _ _ (dimImageFinite low) ⟨⊥,hbot⟩
  have ha : ClosedFor β A ∧ A ≤ T ∧ finrank ℝ A < v := hA
  have hat : A < T := lt_of_le_of_ne ha.2.1 (fun he => by
    have hd := ha.2.2
    rw [he] at hd
    omega)
  let high := {B : Submodule ℝ W | ClosedFor β B ∧ A < B ∧ B ≤ T}
  have htop : T ∈ high := ⟨ht,hat,le_refl _⟩
  obtain ⟨B,hB,minB⟩ := Set.Finite.exists_minimal_wrt' _ _ (dimImageFinite high) ⟨T,htop⟩
  have hb : ClosedFor β B ∧ A < B ∧ B ≤ T := hB
  have hvb : v ≤ finrank ℝ B := by
    by_contra! hn
    have hl := Submodule.finrank_lt_finrank_of_lt hb.2.1
    exact hl.ne (maxA B ⟨hb.1,hb.2.2,hn⟩ hl.le)
  refine ⟨A,B,⟨ha.1,hb.1,hb.2.1,?_⟩,hb.2.2,ha.2.2,hvb⟩
  intro C hc hac hcb
  exact Submodule.eq_of_le_of_finrank_le hcb
    (minB C ⟨hc,hac,hcb.trans hb.2.2⟩ (Submodule.finrank_mono hcb)).le

/-- A v-dimensional subspace can be chosen inside every T of dimension ≥v. -/
theorem chooseDim {v : ℕ} (hv : v ≤ finrank ℝ T) :
    ∃ A : Submodule ℝ W, A ≤ T ∧ finrank ℝ A = v := by
  let low := {A : Submodule ℝ W | A ≤ T ∧ finrank ℝ A ≤ v}
  have hbot : (⊥ : Submodule ℝ W) ∈ low := ⟨bot_le,by rw [finrank_bot]; omega⟩
  obtain ⟨A,hA,maxA⟩ := Set.Finite.exists_maximal_wrt' _ _ (dimImageFinite low) ⟨⊥,hbot⟩
  have ha : A ≤ T ∧ finrank ℝ A ≤ v := hA
  refine ⟨A,ha.1,?_⟩
  by_contra hn
  have hat : A < T := lt_of_le_of_ne ha.1 (fun he => by
    have hd := ha.2
    rw [he] at hd hn
    omega)
  obtain ⟨x,hx,hxa⟩ := SetLike.exists_of_lt hat
  let B := A ⊔ span ℝ {x}
  have hb : B ≤ T := sup_le ha.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  have hbig : A < B := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    exact hxa (he.symm ▸ (show x ∈ B from Submodule.mem_sup_right
      (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩)) : x ∈ A)
  have hx0 : x ≠ 0 := fun h => hxa (h.symm ▸ A.zero_mem)
  have hh := A.finrank_sup_add_finrank_inf_eq (span ℝ {x})
  rw [finrank_span_singleton hx0] at hh
  have hle : finrank ℝ B ≤ v := by
    have := ha.2
    unfold B
    omega
  have hl := Submodule.finrank_lt_finrank_of_lt hbig
  exact hl.ne (maxA B ⟨hb,hle⟩ hl.le)

end Gerzon.Flat
end


/-!
§4, the annihilator-chain lemma, with real finite-dimensional subspaces.
The parameter rho is 4r = 4 dim E − 6 dim W.
-/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {A B T : Submodule ℝ W}

theorem annOrthogonal (hs : Symmetric β) (hf : IsFlat β) (A : Submodule ℝ W) :
    supportSpan β A ≤ (supportSpan β (annihilator β A))ᗮ := by
  apply support_orthogonal hf hs
  intro a ha y hy
  rw [hs a y]
  exact hy a ha

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]

private theorem orthDim {X Y : Submodule ℝ E} (h : X ≤ Yᗮ) :
    finrank ℝ (X ⊔ Y : Submodule ℝ E) = finrank ℝ X + finrank ℝ Y := by
  have he : X ⊓ Y = ⊥ := by
    rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf (le_refl Y) h).trans Y.inf_orthogonal_eq_bot.le)
  have hd := X.finrank_sup_add_finrank_inf_eq Y
  rw [he,finrank_bot,add_zero] at hd
  exact hd

private theorem supportPair (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hb : ClosedFor β B) :
    3*(finrank ℝ (annihilator β B) + (finrank ℝ W - finrank ℝ B)) ≤
      4*finrank ℝ (supportSpan β (annihilator β B)) := by
  obtain ⟨Z,_,hd,he,hdim⟩ := complementInside (show B ≤ ⊤ from le_top)
  have hn : Nondeg β (annihilator β B) Z := by
    constructor
    · intro x hx h
      apply hk
      intro w
      have hm : w ∈ B ⊔ Z := by rw [he]; trivial
      obtain ⟨b,hb',z,hz,rfl⟩ := mem_sup.mp hm
      rw [map_add,hx b hb',h z hz,zero_add]
    · intro z hz h
      have hm : z ∈ annihilator β (annihilator β B) := by
        intro v hv
        rw [hs z v]
        exact h v hv
      rw [show annihilator β (annihilator β B) = B from hb] at hm
      exact Submodule.disjoint_def.mp hd _ hm hz
  have hp := pairingRank hs hf hr _ _ hn
  have hq := pairRank_add (supportSpan β (annihilator β B)) (supportSpan β Z)
  rw [finrank_top] at hdim
  omega

theorem coverDimensions (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0) (hc : Cover β A B)
    {rho : ℕ} (hρ : 4*finrank ℝ E = 6*finrank ℝ W + rho) :
    finrank ℝ (annihilator β B)ᗮ + finrank ℝ B ≤ 4*finrank ℝ A + rho + 4 := by
  obtain ⟨L,hl,hdl,_,hld⟩ := complementInside hc.lt.le
  have hlt := ann_strict hs hc.lower hc.lt
  obtain ⟨H,hh,hdh,_,hhd⟩ := complementInside hlt.le
  have hn := coverNoZeros hs hc hl hdl hh hdh
  have hla := Submodule.finrank_lt_finrank_of_lt hc.lt
  have hhb := Submodule.finrank_lt_finrank_of_lt hlt
  haveI : Nontrivial L := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ L)
  haveI : Nontrivial H := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ H)
  let f := β.compl₁₂ L.subtype H.subtype
  have ff : IsFlat f := fun x y v u => hf x y v u
  have fn : Nonsingular f := fun v u hv hu => hn v v.property u u.property
    (fun h => hv (Subtype.ext h)) (fun h => hu (Subtype.ext h))
  have hm := nonsingularDimension f ff fn
  have h1 : valueSpan f ≤ supportSpan β B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,u,rfl⟩
    exact mem_support (hl v.property) u.val
  have h2 : valueSpan f ≤ supportSpan β (annihilator β A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,u,rfl⟩
    change β v.val u.val ∈ supportSpan β (annihilator β A)
    rw [hs]
    exact mem_support (hh u.property) v.val
  have ho := orthDim ((annOrthogonal hs hf A).trans (Submodule.orthogonal_le h2))
  have hoo := orthDim ((sup_le (support_mono hc.lt.le) h1).trans (annOrthogonal hs hf B))
  have htotal := (supportSpan β A ⊔ valueSpan f ⊔
    supportSpan β (annihilator β B) : Submodule ℝ E).finrank_le
  rw [hoo,ho] at htotal
  have hreg := regularRank hs hf A
  have hlast := supportPair hs hf hr hk hc.upper
  have := (annihilator β A).finrank_add_finrank_orthogonal
  have := (annihilator β B).finrank_add_finrank_orthogonal
  have := B.finrank_le
  omega

private theorem chooseSide (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0) (ht : ClosedFor β T)
    {rho v : ℕ} (hρ : 4*finrank ℝ E = 6*finrank ℝ W + rho)
    (hv : 1 ≤ v) (hvt : v ≤ finrank ℝ T) :
    ∃ V : Submodule ℝ W, V ≤ T ∧ finrank ℝ V = v ∧
      finrank ℝ (annihilator β V)ᗮ ≤ 3*v+rho := by
  obtain ⟨A,B,hc,hbt,hav,hvb⟩ := findCover hk ht hv hvt
  obtain ⟨V,hvb',hd⟩ := chooseDim hvb
  have hstep := coverDimensions hs hf hr hk hc hρ
  have hle := Submodule.finrank_mono (Submodule.orthogonal_le
    (ann_anti (β := β) hvb'))
  exact ⟨V,hvb'.trans hbt,hd,by omega⟩

/-- Lemma 4.2, with both members of the annihilating pair explicit. -/
theorem chain (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0)
    {rho v : ℕ} (hρ : 4*finrank ℝ E = 6*finrank ℝ W + rho)
    (hv : 1 ≤ v) (hsize : 4*v+rho ≤ finrank ℝ W) :
    ∃ V U : Submodule ℝ W, finrank ℝ V = v ∧ finrank ℝ U = v ∧
      (∀ x ∈ V, ∀ y ∈ U, β x y = 0) ∧
      finrank ℝ (annihilator β V)ᗮ ≤ 3*v+rho ∧
      finrank ℝ (annihilator β U)ᗮ ≤ 3*v+rho := by
  have htop : v ≤ finrank ℝ (⊤ : Submodule ℝ W) := by rw [finrank_top]; omega
  obtain ⟨V,_,hV,hV'⟩ := chooseSide hs hf hr hk (closedTop hs) hρ hv htop
  have hroom : v ≤ finrank ℝ (annihilator β V) := by
    have := (annihilator β V).finrank_add_finrank_orthogonal
    omega
  obtain ⟨U,hUV,hU,hU'⟩ := chooseSide hs hf hr hk (closedAnn hs V) hρ hv hroom
  refine ⟨V,U,hV,hU,?_,hV',hU'⟩
  intro x hx y hy
  rw [hs x y]
  exact hUV hy x hx

end Gerzon.Flat
end


/-! Successive extraction in §2. We work throughout on the original
source, tracking the increase in the common kernel after each extraction.
This avoids identifying a quotient with its orthogonal complement. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
universe u v
variable {W : Type u} {E : Type v} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E}

abbrev common (β : W →ₗ[ℝ] W →ₗ[ℝ] E) := annihilator β ⊤

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem unitRankOne (hr : ¬ NoRankOne β) :
    ∃ h : E, ‖h‖ = 1 ∧ finrank ℝ (LinearMap.range (coeff β h)) = 1 := by
  unfold NoRankOne at hr
  push_neg at hr
  obtain ⟨e,he⟩ := hr
  have he0 : e ≠ 0 := by
    intro hz
    have hc : coeff β e = 0 := by
      ext x y
      simp only [coeff_apply,hz,inner_zero_left,LinearMap.zero_apply]
    rw [hc,LinearMap.range_zero,finrank_bot] at he
    contradiction
  have hp := norm_pos_iff.mpr he0
  have hce : coeff β (‖e‖⁻¹ • e) = ‖e‖⁻¹ • coeff β e := by
    ext x y
    simp only [coeff_apply, real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨‖e‖⁻¹ • e,?_,?_⟩
  · rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · rw [hce,LinearMap.range_smul _ _ (by positivity),he]

omit [FiniteDimensional ℝ E] in
theorem rankOneFlat {h : E} (hr : finrank ℝ (LinearMap.range (coeff β h)) = 1)
    (x y a b : W) :
    ⟪h, β x y⟫ * ⟪h, β a b⟫ = ⟪h, β a y⟫ * ⟪h, β x b⟫ := by
  let B := coeff β h
  change B x y * B a b = B a y * B x b
  by_cases hx : B x = 0
  · simp [hx]
  have hspan : span ℝ {B x} = LinearMap.range B := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩
    · rw [finrank_span_singleton hx]
      exact hr.le
  have hm : B a ∈ span ℝ {B x} := by rw [hspan]; exact ⟨a,rfl⟩
  obtain ⟨r,he⟩ := Submodule.mem_span_singleton.mp hm
  rw [← he,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

abbrev remaining (h : E) := (span ℝ {h})ᗮ

def remove (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (h : E) :
    W →ₗ[ℝ] W →ₗ[ℝ] remaining h :=
  β.compr₂ (remaining h).orthogonalProjection.toLinearMap

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem remove_apply {h : E} (hh : ‖h‖ = 1) (x y : W) :
    (remove β h x y : E) = β x y - ⟪h,β x y⟫ • h := by
  change ((span ℝ {h})ᗮ.orthogonalProjection (β x y) : E) = _
  rw [Submodule.orthogonalProjection_orthogonal_val,
    Submodule.orthogonalProjection_unit_singleton ℝ hh]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem remove_coeff {h : E} (e : remaining h) :
    coeff (remove β h) e = coeff β e.val := by
  ext x y
  change ⟪e,(remaining h).orthogonalProjection (β x y)⟫ = ⟪e.val,β x y⟫
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem remove_inner {h : E} (hh : ‖h‖ = 1) (x y a b : W) :
    ⟪remove β h x y,remove β h a b⟫ =
      ⟪β x y,β a b⟫ - ⟪h,β x y⟫*⟪h,β a b⟫ := by
  change ⟪remove β h x y,(remaining h).orthogonalProjection (β a b)⟫ = _
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,remove_apply hh,
    inner_sub_left,real_inner_smul_left]

omit [FiniteDimensional ℝ E] in
theorem remove_flat (hf : IsFlat β) {h : E} (hh : ‖h‖ = 1)
    (hr : finrank ℝ (LinearMap.range (coeff β h)) = 1) :
    IsFlat (remove β h) := by
  intro x y a b
  rw [remove_inner hh,remove_inner hh,hf x y a b,rankOneFlat hr]

theorem kernelGrowth {h : E} (hh : ‖h‖ = 1)
    (hr : finrank ℝ (LinearMap.range (coeff β h)) = 1) :
    finrank ℝ (common (remove β h)) ≤ finrank ℝ (common β) + 1 := by
  let K := common (remove β h)
  let G := coeff β h
  have hk : K ⊓ LinearMap.ker G ≤ common β := by
    intro x hx y _
    have hproj : remove β h x y = 0 := hx.1 y Submodule.mem_top
    have hz : ⟪h,β x y⟫ = 0 := LinearMap.congr_fun (show G x = 0 from hx.2) y
    have he := remove_apply (β := β) hh x y
    rw [hproj,hz,zero_smul,sub_zero] at he
    exact he.symm
  have hsum := K.finrank_sup_add_finrank_inf_eq (LinearMap.ker G)
  have hu := (K ⊔ LinearMap.ker G : Submodule ℝ W).finrank_le
  have hl := Submodule.finrank_mono hk
  have he := G.finrank_range_add_finrank_ker
  change finrank ℝ (LinearMap.range G) = 1 at hr
  change finrank ℝ K ≤ _
  omega

theorem rankWithKernel (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β) :
    3*finrank ℝ W ≤ 2*finrank ℝ E + 3*finrank ℝ (common β) := by
  let K := common β
  have left : ∀ x ∈ Kᗮ, (∀ y ∈ Kᗮ, β x y = 0) → x = 0 := by
    intro x hx h
    have hxk : x ∈ K := by
      intro y _
      have hm : y ∈ K ⊔ Kᗮ := by rw [Submodule.sup_orthogonal_of_completeSpace]; trivial
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
      rw [map_add,hs x a,ha x Submodule.mem_top,h b hb,zero_add]
    have ht : x ∈ K ⊓ Kᗮ := ⟨hxk,hx⟩
    rw [K.inf_orthogonal_eq_bot,Submodule.mem_bot] at ht
    exact ht
  have hn : Nondeg β Kᗮ Kᗮ := by
    refine ⟨left,?_⟩
    intro y hy h
    apply left y hy
    intro x hx
    rw [hs]
    exact h x hx
  have hp := pairingRank hs hf hr _ _ hn
  rw [pairRank_same] at hp
  have := (supportSpan β Kᗮ).finrank_le
  have := K.finrank_add_finrank_orthogonal
  change 3*finrank ℝ W ≤ 2*finrank ℝ E+3*finrank ℝ K
  omega

omit [FiniteDimensional ℝ E] in
theorem consOrthonormal {j : ℕ} {h : E} (hh : ‖h‖ = 1)
    {e : Fin j → remaining h} (ho : Orthonormal ℝ e) :
    Orthonormal ℝ (Fin.cons h (fun i => (e i).val) : Fin (j+1) → E) := by
  have he : ∀ i, ⟪h,(e i).val⟫ = 0 :=
    fun i => ((span ℝ {h}).mem_orthogonal _).mp (e i).property h
      (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩)
  apply orthonormal_iff_ite.mpr
  intro i j'
  cases i using Fin.cases <;> cases j' using Fin.cases
  · simp [real_inner_self_eq_norm_sq,hh]
  · rename_i i
    simp [he,Ne.symm (Fin.succ_ne_zero i)]
  · simp [real_inner_comm h _,he]
  · rename_i i j'
    simpa only [Fin.cons_succ,Fin.succ_inj] using orthonormal_iff_ite.mp ho i j'

private theorem extractAux (n : ℕ) :
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (β : W →ₗ[ℝ] W →ₗ[ℝ] E), Symmetric β → IsFlat β → finrank ℝ E = n →
      ∃ j : ℕ, ∃ e : Fin j → E, Orthonormal ℝ e ∧
        (∀ i, finrank ℝ (LinearMap.range (coeff β (e i))) = 1) ∧
        3*finrank ℝ W ≤ 2*finrank ℝ E + 3*finrank ℝ (common β) + j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ β hs hf hdim
    by_cases hr : NoRankOne β
    · refine ⟨0,fun _ => 0,?_,fun i => Fin.elim0 i,?_⟩
      · exact orthonormal_iff_ite.mpr (fun i => Fin.elim0 i)
      · simpa using rankWithKernel hs hf hr
    obtain ⟨h,hh,h1⟩ := unitRankOne hr
    have h0 : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
    have hdim' : 1 + finrank ℝ (remaining h) = finrank ℝ E := by
      have he := (span ℝ {h}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton h0] at he
      exact he
    have hs' : Symmetric (remove β h) := by
      intro x y
      change (remaining h).orthogonalProjection (β x y) =
        (remaining h).orthogonalProjection (β y x)
      rw [hs x y]
    obtain ⟨j,e,ho,he,hbound⟩ := ih (finrank ℝ (remaining h)) (by omega)
      (remove β h) hs' (remove_flat hf hh h1) rfl
    refine ⟨j+1,Fin.cons h (fun i => (e i).val),consOrthonormal hh ho,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact h1
      | succ i =>
        have hi := he i
        rw [remove_coeff] at hi
        exact hi
    · have := kernelGrowth hh h1
      omega

/-- Corollary 2.3. The Fin j family consists of members of the displayed
orthonormal basis. Its size is at least 3s−2k. -/
theorem extraction (hs : Symmetric β) (hf : IsFlat β)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0) :
    ∃ (b : Finset E) (B : OrthonormalBasis b ℝ E) (j : ℕ) (e : Fin j → E),
      Orthonormal ℝ e ∧ 3*finrank ℝ W ≤ 2*finrank ℝ E+j ∧
      ∀ i, e i ∈ Set.range B ∧ finrank ℝ (LinearMap.range (coeff β (e i))) = 1 := by
  obtain ⟨j,e,ho,he,hbound⟩ := extractAux (finrank ℝ E) β hs hf rfl
  have hk0 : common β = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    exact hk x (fun y => hx y Submodule.mem_top)
  rw [hk0,finrank_bot] at hbound
  obtain ⟨b,B,hb,hB⟩ := ho.toSubtypeRange.exists_orthonormalBasis_extension
  refine ⟨b,B,j,e,ho,by omega,?_⟩
  intro i
  refine ⟨?_,he i⟩
  rw [hB]
  exact ⟨⟨e i,hb ⟨i,rfl⟩⟩,rfl⟩

end Gerzon.Flat
end


/-!
§4. Projectors and residual matrices are represented by vectors in F,
scaled by 1/q. Their inner products are therefore traces divided by Q=q².
A contraction into G represents A ↦ P A U, which need not stay symmetric.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace Gerzon.Threshold
set_option maxHeartbeats 1200000
variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ F] [InnerProductSpace ℝ G]

/-- Numerical parameters from dimension/rank estimates, before any compression. -/
structure Parameters (Q k c σ u x d : ℝ) : Prop where
  big : 10000 ≤ Q
  kmin : Q+2 ≤ 2*k
  kmax : k ≤ 503/1000*Q
  ratio : c*(Q-1) = k
  ranks : k ≤ σ*(Q-1+k)
  excess : u*Q = k-3/2*σ*Q
  nonneg : 0 ≤ u
  ceilLo : 8/1000 ≤ x
  ceilHi : x*Q ≤ 8/1000*Q+1
  dim : d = 3*x+4*u

structure TensorData (Φ : F →ₗ[ℝ] F) (I R : F) (c σ : ℝ) : Prop where
  image : Φ I = R
  gram : ∀ A B, ⟪Φ A,Φ B⟫ = ⟪A,Φ B⟫ + ⟪R,A⟫*⟪R,B⟫
  trace : ⟪I,R⟫ = c
  size : ⟪I,I⟫ = σ

structure SideData (Φ : F →ₗ[ℝ] F) (I R P T : F) (x d : ℝ) : Prop where
  size : ⟪P,P⟫ = x
  trace : ⟪I,P⟫ = x
  support : ⟪I,T⟫ = ⟪T,T⟫
  bound : ⟪T,T⟫ ≤ d
  nonneg : 0 ≤ ⟪R,P⟫
  overlap : ⟪P,T⟫ ≤ x
  supported : ⟪T,T⟫ ≤ ⟪T,Φ T⟫
  outside : 0 ≤ ⟪I-T,Φ T⟫
  agree : ⟪P,Φ T⟫ = ⟪P,R⟫

structure JointData (Φ : F →ₗ[ℝ] F) (I R P U : F) (C : F →ₗ[ℝ] G) : Prop where
  orth : ⟪P,Φ U⟫ = 0
  contract : ∀ A, ⟪C A,C A⟫ ≤ ⟪A,A⟫
  residual : C R = 0
  first : C (Φ P) = 0
  second : C (Φ U) = 0
  left : C P = C I
  right : C U = C I
  overlap : ⟪C I,C I⟫ = ⟪P,U⟫

variable {Φ : F →ₗ[ℝ] F} {I R P U T V : F} {C : F →ₗ[ℝ] G}
    {Q k c σ u x d : ℝ}

theorem TensorData.adjoint (D : TensorData Φ I R c σ) (A B : F) :
    ⟪A,Φ B⟫ = ⟪Φ A,B⟫ := by
  have h := D.gram B A
  rw [real_inner_comm (Φ A) (Φ B), real_inner_comm (Φ A) B] at h
  linarith only [h,D.gram A B]

theorem TensorData.traceImage (D : TensorData Φ I R c σ) (A : F) :
    ⟪I,Φ A⟫ = ⟪R,A⟫ := by rw [D.adjoint, D.image]

theorem TensorData.pairResidual (D : TensorData Φ I R c σ) (A : F) :
    ⟪R,Φ A⟫ = (1+c)*⟪R,A⟫ := by
  have h := D.gram I A
  rw [D.image,D.traceImage,real_inner_comm I R,D.trace] at h
  linarith only [h]

def centered (I R : F) : F := R-(3/2 : ℝ) • I

def energy (I R : F) : ℝ := ⟪centered I R,centered I R⟫

theorem tensorTraces (H : Parameters Q k c σ u x d) (D : TensorData Φ I R c σ) :
    Traces Q k c σ u (energy I R) x d := by
  refine ⟨H.big,H.kmin,H.kmax,H.ratio,H.ranks,H.excess,H.nonneg,?_,?_,
    H.ceilLo,H.ceilHi,H.dim⟩
  · rw [energy,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · have he := D.gram I I
    rw [D.image, real_inner_comm I R, D.trace] at he
    simp only [energy,centered,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm I R,D.trace,D.size,he]
    ring

def meanTrace (R P : F) (x : ℝ) : ℝ := ⟪R,P⟫/x

private theorem meanTrace_mul (R P : F) (hx : 0 < x) : meanTrace R P x * x = ⟪R,P⟫ :=
  div_mul_cancel₀ _ hx.ne'

private theorem meanTrace_eq (R P : F) (hx : 0 < x) : ⟪R,P⟫ = meanTrace R P x * x :=
  (meanTrace_mul R P hx).symm

theorem tensorSingle (H : Range σ u (energy I R) x d)
    (D : TensorData Φ I R c σ) (A : SideData Φ I R P T x d) :
    Single σ (energy I R) x d (meanTrace R P x) := by
  have hx : 0 < x := by linarith [H.x0]
  let p := ⟪T,T⟫
  let X := ⟪R,T⟫
  let a := ⟪T,Φ T⟫-p
  let h := (X-p)/(σ-p)
  let z := x-⟪P,T⟫
  let M := I-T
  let N := Φ T-T
  let L := N-h • M
  have hp : 0 ≤ p := by rw [show p = ‖T‖^2 from real_inner_self_eq_norm_sq T]; exact sq_nonneg _
  have hp1 : p ≤ d := A.bound
  have hs : 0 < σ-p := by linarith [H.lower,(room H).2.2]
  have hh : h*(σ-p)=X-p := div_mul_cancel₀ _ hs.ne'
  have ha : 0 ≤ a := sub_nonneg.mpr A.supported
  have hX : p ≤ X := by
    have ho := A.outside
    rw [inner_sub_left,D.traceImage] at ho
    exact A.supported.trans (sub_nonneg.mp ho)
  have hN : ⟪N,N⟫ = X^2-a := by
    simp only [N,X,a,p,inner_sub_left,inner_sub_right,D.gram,real_inner_comm T (Φ T)]
    ring
  have hM : ⟪M,M⟫ = σ-p := by
    simp only [M,p,inner_sub_left,inner_sub_right,real_inner_comm I T,A.support,D.size]
    ring
  have hMN : ⟪M,N⟫ = X-p-a := by
    simp only [M,N,X,a,p,inner_sub_left,inner_sub_right,A.support,D.traceImage]
    ring
  have hTL : ⟪T,L⟫ = a := by
    simp only [L,N,M,a,p,inner_sub_right,real_inner_smul_right,real_inner_comm I T,A.support]
    ring
  refine ⟨div_nonneg A.nonneg hx.le, p,X,a,h,z,⟪P,L⟫,⟪L,L⟫,
    hp,hp1,ha,hX,?_,hh,sub_nonneg.mpr A.overlap,?_,?_,?_,?_⟩
  · have he := real_inner_mul_inner_self_le T (centered I R)
    have ht : ⟪T,centered I R⟫ = X-3/2*p := by
      rw [centered,inner_sub_right,real_inner_smul_right,
        real_inner_comm R T,real_inner_comm I T,A.support]
    rw [ht] at he
    rw [sq]
    exact he
  · rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · have he : ⟪L,L⟫+(1-2*h)*a = X^2-h*(X-p) := by
      simp only [L,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm M N,hN,hM,hMN]
      linarith only [congrArg (fun r : ℝ => h*r) hh]
    rw [he]
    linarith only [congrArg (fun r : ℝ => r*(X-p)) hh]
  · simp only [z,L,N,M,inner_sub_right,real_inner_smul_right,A.agree,
      real_inner_comm I P,A.trace,real_inner_comm R P]
    linarith only [meanTrace_mul R P hx]
  · intro r
    have he := real_inner_mul_inner_self_le (P-r • T) L
    have hrow : ⟪P-r • T,L⟫ = ⟪P,L⟫-r*a := by
      rw [inner_sub_left,real_inner_smul_left,hTL]
    have hsize : ⟪P-r • T,P-r • T⟫ = x-2*r*(x-z)+r^2*p := by
      simp only [z,p,inner_sub_left,inner_sub_right,real_inner_smul_left,
        real_inner_smul_right,real_inner_comm P T,A.size]
      ring
    rw [hrow,hsize] at he
    rw [sq (⟪P,L⟫-r*a)]
    exact he

private theorem oneNorm {γ : ℝ} (H : Range σ u (energy I R) x d)
    (D : TensorData Φ I R c σ) (A : SideData Φ I R P T x d)
    (hg : (γ+3*x)*d = x) :
    ⟪P-Φ P,P-Φ P⟫ ≤ x-(γ+x)*x*(meanTrace R P x)^2 := by
  have hx : 0 < x := by linarith [H.x0]
  have hd : 0 < d := by linarith [(room H).2.1]
  have hcs := real_inner_mul_inner_self_le T (Φ P)
  have hrow : ⟪T,Φ P⟫ = ⟪R,P⟫ := by
    rw [D.adjoint,real_inner_comm P (Φ T), A.agree,real_inner_comm R P]
  rw [hrow,meanTrace_eq R P hx] at hcs
  have hΦ : 0 ≤ ⟪Φ P,Φ P⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hlow : (γ+3*x)*x*(meanTrace R P x)^2 ≤ ⟪Φ P,Φ P⟫ := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hcs,mul_le_mul_of_nonneg_right A.bound hΦ,
      congrArg (fun r : ℝ => r*x*(meanTrace R P x)^2) hg]
  have he := D.gram P P
  rw [meanTrace_eq R P hx] at he
  simp only [inner_sub_left,inner_sub_right,real_inner_comm P (Φ P),A.size]
  linarith only [he,hlow]

private theorem onePair (H : Range σ u (energy I R) x d) (hc : 1/2 ≤ c)
    (D : TensorData Φ I R c σ) (A : SideData Φ I R P T x d) :
    ⟪P-Φ P,centered I R⟫ ≤ meanTrace R P x*x-3/2*x := by
  have hx : 0 < x := by linarith [H.x0]
  simp only [centered,inner_sub_left,inner_sub_right,real_inner_smul_right,
    real_inner_comm I P,real_inner_comm R P,real_inner_comm R (Φ P),
    real_inner_comm I (Φ P),D.pairResidual,D.traceImage,A.trace]
  linarith only [meanTrace_mul R P hx,mul_nonneg (sub_nonneg.mpr hc) A.nonneg]

private theorem contractionBound (J : JointData Φ I R P U C) :
    49/100*⟪P,U⟫ ≤ energy I R+
      4/5*⟪P-Φ P+(U-Φ U),centered I R⟫+
      4/25*⟪P-Φ P+(U-Φ U),P-Φ P+(U-Φ U)⟫ := by
  let Y := P-Φ P+(U-Φ U)
  let Z := centered I R
  have he : C (Z+(2/5 : ℝ) • Y) = (-7/10 : ℝ) • C I := by
    simp only [Z,Y,centered,map_add,map_sub,map_smul,J.residual,J.first,J.second,
      J.left,J.right]
    module
  have hb := J.contract (Z+(2/5 : ℝ) • Y)
  rw [he] at hb
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm Y Z,J.overlap] at hb
  change 49/100*⟪P,U⟫ ≤ ⟪Z,Z⟫+4/5*⟪Y,Z⟫+4/25*⟪Y,Y⟫
  linarith only [hb]

theorem tensorCombination (H : Range σ u (energy I R) x d) (hc : 1/2 ≤ c)
    (D : TensorData Φ I R c σ) (A : SideData Φ I R P T x d)
    (B : SideData Φ I R U V x d) (J : JointData Φ I R P U C) :
    Combination (energy I R) x d (meanTrace R P x) (meanTrace R U x) (x/d-3*x) := by
  let γ := x/d-3*x
  let Y := P-Φ P+(U-Φ U)
  have hx : 0 < x := by linarith [H.x0]
  have hd : 0 < d := by linarith [(room H).2.1]
  have hg : (γ+3*x)*d=x := by
    dsimp [γ]
    rw [sub_add_cancel,div_mul_cancel₀ _ hd.ne']
  refine ⟨hg,⟪P,U⟫,⟪Y,Y⟫,⟪Y,centered I R⟫,?_,?_,?_,contractionBound J⟩
  · rw [← J.overlap,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · rw [show Y=P-Φ P+(U-Φ U) from rfl, inner_add_left]
    linarith only [onePair H hc D A,onePair H hc D B]
  · have hcross : ⟪P-Φ P,U-Φ U⟫ =
        ⟪P,U⟫+meanTrace R P x*x*(meanTrace R U x*x) := by
      rw [inner_sub_left,inner_sub_right,inner_sub_right, ← D.adjoint P U,
        D.gram, J.orth, meanTrace_mul R P hx, meanTrace_mul R U hx]
      ring
    have he : ⟪Y,Y⟫ = ⟪P-Φ P,P-Φ P⟫+2*⟪P-Φ P,U-Φ U⟫+⟪U-Φ U,U-Φ U⟫ := by
      rw [show Y=P-Φ P+(U-Φ U) from rfl,inner_add_left,inner_add_right,inner_add_right,
        real_inner_comm (P-Φ P) (U-Φ U)]
      ring
    change ⟪Y,Y⟫ ≤ 2*x+2*⟪P,U⟫-γ*x*((meanTrace R P x)^2+(meanTrace R U x)^2)
    linarith only [he,hcross,oneNorm H D A hg, oneNorm H D B hg,
      sq_nonneg (x*(meanTrace R P x-meanTrace R U x))]

/-- Compression contradiction from the normalized projection data. -/
theorem compressionContradiction (H : Parameters Q k c σ u x d)
    (D : TensorData Φ I R c σ) (A : SideData Φ I R P T x d)
    (B : SideData Φ I R U V x d) (J : JointData Φ I R P U C) : False := by
  have hc : 1/2 ≤ c := by
    apply le_of_mul_le_mul_right _ (show 0 < Q-1 by linarith [H.big])
    linarith only [H.ratio,H.kmin]
  have hd := tensorTraces H D
  have hR := traceRange hd
  exact refinedNoTerminal hd (tensorSingle hR D A) (tensorSingle hR D B)
    (tensorCombination hR hc D A B J)

end Gerzon.Threshold
end

/-! Restriction to the perpendicular complement of the common kernel. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ W] {β : W →ₗ[ℝ] W →ₗ[ℝ] E}

abbrev source (β : W →ₗ[ℝ] W →ₗ[ℝ] E) := (LinearMap.ker β)ᗮ

def effective (β : W →ₗ[ℝ] W →ₗ[ℝ] E) :
    source β →ₗ[ℝ] source β →ₗ[ℝ] E :=
  β.compl₁₂ (source β).subtype (source β).subtype

omit [FiniteDimensional ℝ W] in
theorem effectiveSymmetric (hs : Symmetric β) : Symmetric (effective β) :=
  fun x y => hs x.val y.val

omit [FiniteDimensional ℝ W] in
theorem effectiveFlat (hf : IsFlat β) : IsFlat (effective β) :=
  fun x y v u => hf x.val y.val v.val u.val

theorem effectiveDim (β : W →ₗ[ℝ] W →ₗ[ℝ] E) :
    finrank ℝ (source β) = finrank ℝ (LinearMap.range β) := by
  have h₁ := β.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.ker β).finrank_add_finrank_orthogonal
  unfold source
  omega

theorem effectiveKernel (hs : Symmetric β) :
    ∀ x, (∀ y, effective β x y = 0) → x = 0 := by
  intro x hx
  have hmem : x.val ∈ LinearMap.ker β := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨a,ha,b,hb,rfl⟩ := (LinearMap.ker β).exists_add_mem_mem_orthogonal y
    have hz : β x.val b = 0 := hx ⟨b,hb⟩
    rw [map_add,hz,add_zero,hs x.val a,LinearMap.mem_ker.mp ha]
    rfl
  have h : x.val ∈ LinearMap.ker β ⊓ (LinearMap.ker β)ᗮ := ⟨hmem,x.property⟩
  rw [(LinearMap.ker β).inf_orthogonal_eq_bot,Submodule.mem_bot] at h
  exact Subtype.ext h

theorem effectiveNoRankOne (hs : Symmetric β) (hr : NoRankOne β) :
    NoRankOne (effective β) := by
  intro e he
  let A := coeff β e
  let B := coeff (effective β) e
  have hne : LinearMap.range B ≠ ⊥ := by
    intro hz
    change finrank ℝ (LinearMap.range B) = 1 at he
    rw [hz,finrank_bot] at he
    contradiction
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (LinearMap.range B).ne_bot_iff.mp hne
  have hx' : A x.val ≠ 0 := by
    intro hz
    apply hx
    apply LinearMap.ext
    intro y
    exact LinearMap.congr_fun hz y.val
  have hspan : span ℝ {B x} = LinearMap.range B := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩
    · rw [finrank_span_singleton hx]
      exact he.le
  have hrow : ∀ w : W, ∃ u : source β, A w = A u.val := by
    intro w
    obtain ⟨a,ha,b,hb,rfl⟩ := (LinearMap.ker β).exists_add_mem_mem_orthogonal w
    refine ⟨⟨b,hb⟩,?_⟩
    apply LinearMap.ext
    intro z
    change ⟪e,β (a+b) z⟫ = ⟪e,β b z⟫
    rw [map_add,LinearMap.mem_ker.mp ha,zero_add]
  have hspan' : span ℝ {A x.val} = LinearMap.range A := by
    apply le_antisymm ((Submodule.span_singleton_le_iff_mem (A x.val) (LinearMap.range A)).mpr ⟨x.val,rfl⟩)
    rintro _ ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := hrow w
    have hm : B u ∈ span ℝ {B x} := by rw [hspan]; exact ⟨u,rfl⟩
    obtain ⟨r,heq⟩ := Submodule.mem_span_singleton.mp hm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r,?_⟩
    rw [hu]
    apply LinearMap.ext
    intro z
    obtain ⟨t,ht⟩ := hrow z
    have hzt (y : W) : A y z = A y t.val :=
      (coeff_symm hs e y z).trans ((LinearMap.congr_fun ht y).trans
        (coeff_symm hs e t.val y))
    rw [LinearMap.smul_apply,hzt,hzt]
    exact LinearMap.congr_fun heq t
  apply hr e
  change finrank ℝ (LinearMap.range A) = 1
  rw [← hspan',finrank_span_singleton hx']

end Gerzon.Flat
end

/-! Exact conversion of the natural rank estimates to scaled real parameters. -/
noncomputable section
namespace Gerzon.Threshold

def vdim (Q : ℕ) : ℕ := (Q+124)/125
def rho (k s : ℕ) : ℕ := 4*k-6*s

theorem naturalRoom {Q k s : ℕ} (hQ : 10000 ≤ Q) (hk : 0 < k)
    (hkmax : 1000*k ≤ 503*Q) (h : RankBounds Q k s) :
    0 < vdim Q ∧ 4*k = 6*s+rho k s ∧ 4*vdim Q+rho k s ≤ s := by
  have hm := lowerDeficiency (by omega) hk h
  have hle : Q*(Q-1+k) ≤ 3*s*(Q-1+k) := by
    have a := Nat.mul_le_mul_left Q (show Q-1+k ≤ 3*k by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm Q 3, Nat.mul_assoc] at a
    rw [Nat.mul_assoc 3 s]
    exact a.trans (Nat.mul_le_mul_left _ h.lower)
  have hs := Nat.le_of_mul_le_mul_right hle (by omega)
  have := h.upper
  unfold vdim rho
  omega

theorem naturalParameters {Q k s : ℕ} (hQ : 10000 ≤ Q) (hk : 0 < k)
    (hkmax : 1000*k ≤ 503*Q) (h : RankBounds Q k s) :
    Parameters (Q:ℝ) k ((k:ℝ)/(Q-1)) ((s:ℝ)/Q) (((k:ℝ)-3/2*s)/Q)
      ((vdim Q : ℝ)/Q) (((3*vdim Q+rho k s : ℕ) : ℝ)/Q) := by
  have hm := lowerDeficiency (by omega) hk h
  have hrho := (naturalRoom hQ hk hkmax h).2.1
  have hQ' : (10000:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : 0 < (Q:ℝ) := by linarith
  have hQ1 : (1:ℕ) ≤ Q := by omega
  have hv0 : (Q:ℝ) ≤ 125 * (vdim Q:ℝ) := by
    exact_mod_cast (show Q ≤ 125*vdim Q by unfold vdim; omega)
  have hv1 : 125 * (vdim Q:ℝ) ≤ (Q:ℝ)+124 := by
    exact_mod_cast (show 125*vdim Q ≤ Q+124 by unfold vdim; omega)
  have hcast : 4*(k:ℝ) = 6*s+(rho k s:ℝ) := by exact_mod_cast hrho
  refine ⟨hQ',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hm
  · have hm' : 1000*(k:ℝ) ≤ 503*Q := by exact_mod_cast hkmax
    linarith
  · exact div_mul_cancel₀ _ (by linarith)
  · have hl : (Q:ℝ)*k ≤ s*(((Q-1:ℕ):ℝ)+k) := by exact_mod_cast h.lower
    rw [Nat.cast_sub hQ1,Nat.cast_one] at hl
    apply le_of_mul_le_mul_right _ hQ0
    rw [mul_right_comm ((s:ℝ)/Q),div_mul_cancel₀ _ hQ0.ne']
    linarith only [hl]
  · rw [div_mul_cancel₀ _ hQ0.ne',mul_assoc,div_mul_cancel₀ _ hQ0.ne']
  · apply div_nonneg _ hQ0.le
    linarith [Nat.cast_nonneg (α := ℝ) (rho k s)]
  · apply (le_div_iff₀ hQ0).mpr
    linarith
  · rw [div_mul_cancel₀ _ hQ0.ne']
    linarith
  · push_cast
    field_simp
    linarith only [congrArg (fun t : ℝ => t*(Q:ℝ)^2) hcast]

end Gerzon.Threshold
end

/-! The support inequality for a single compression in §4. -/
noncomputable section
open Module Submodule Finset
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {V : Submodule ℝ W}

theorem supportedCoefficient (hs : Symmetric β) (hf : IsFlat β)
    {h : E} (hh : h ∈ supportSpan β V) {z : W} (hz : z ∈ annihilator β V) (w : W) :
    ⟪h,β z w⟫ = 0 :=
  ((supportSpan β (annihilator β V)).mem_orthogonal' h).mp
    (annOrthogonal hs hf V hh) (β z w) (mem_support hz w)

theorem supportedReplace (hs : Symmetric β) (hf : IsFlat β)
    {h : E} (hh : h ∈ supportSpan β V) {x x' y y' : W}
    (hx : x-x' ∈ annihilator β V) (hy : y-y' ∈ annihilator β V) :
    ⟪h,β x y⟫ = ⟪h,β x' y'⟫ := by
  have he := supportedCoefficient hs hf hh hx y
  have he' := supportedCoefficient hs hf hh hy x'
  rw [map_sub,LinearMap.sub_apply,inner_sub_right] at he he'
  rw [sub_eq_zero.mp he, hs x' y, sub_eq_zero.mp he', hs y' x']

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]

/-- A Bessel estimate on the support span. The family t may be any frame
with the indicated lower estimate on unit coefficient matrices. -/
theorem supportTrace {ι : Type*} [Fintype ι] (hs : Symmetric β) (hf : IsFlat β)
    (t : ι → W)
    (hframe : ∀ h ∈ supportSpan β V, ‖h‖ = 1 →
      1 ≤ ∑ i, ∑ j, ⟪h,β (t i) (t j)⟫^2) :
    (finrank ℝ (annihilator β V)ᗮ : ℝ) ≤
      ∑ i, ∑ j, ⟪β (t i) (t j),β (t i) (t j)⟫ := by
  let S := supportSpan β V
  let b := stdOrthonormalBasis ℝ S
  let f := fun a => (b a).val
  have hon : Orthonormal ℝ f := b.orthonormal
  have hrow (a : Fin (finrank ℝ S)) :
      1 ≤ ∑ i, ∑ j, ⟪f a,β (t i) (t j)⟫^2 := by
    exact hframe (f a) (b a).property (hon.norm_eq_one a)
  have hsum := Finset.sum_le_sum (s := univ) (fun a _ => hrow a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hdim : (finrank ℝ (annihilator β V)ᗮ : ℝ) ≤ (finrank ℝ S : ℝ) := by
    exact_mod_cast regularRank hs hf V
  apply (hdim.trans hsum).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [real_inner_self_eq_norm_sq]
  simpa only [Real.norm_eq_abs,sq_abs] using
    hon.sum_inner_products_le (s := univ) (β (t i) (t j))

theorem supportFrame {ι : Type*} [Fintype ι] (hs : Symmetric β) (hf : IsFlat β)
    (z t : ι → W) (ht : ∀ i, z i-t i ∈ annihilator β V)
    (hframe : ∀ h : E, ‖h‖ = 1 →
      1 ≤ ∑ i, ∑ j, ⟪h,β (z i) (z j)⟫^2) :
    (finrank ℝ (annihilator β V)ᗮ : ℝ) ≤
      ∑ i, ∑ j, ⟪β (t i) (t j),β (t i) (t j)⟫ := by
  apply supportTrace hs hf
  intro h hh h1
  have he (i j : ι) : ⟪h,β (z i) (z j)⟫ = ⟪h,β (t i) (t j)⟫ :=
    supportedReplace hs hf hh (ht i) (ht j)
  simpa only [he] using hframe h h1

end Gerzon.Flat
end
