import Flat

/-! Rank of the pairing in §2, with its monotonicity, symmetry, and
superadditivity across the orthogonal split in the inductive proof. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]

def pairRank (A B : Submodule ℝ E) : ℕ :=
  finrank ℝ A - finrank ℝ (A ⊓ Bᗮ : Submodule ℝ E)

def supportSpan (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (V : Submodule ℝ W) : Submodule ℝ E :=
  span ℝ {e | ∃ v ∈ V, ∃ w, β v w = e}

def coeff (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (e : E) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  β.compr₂ (innerₗ E e)

def Symmetric (β : W →ₗ[ℝ] W →ₗ[ℝ] E) : Prop := ∀ x y, β x y = β y x

def Nondeg (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (V U : Submodule ℝ W) : Prop :=
  (∀ x ∈ V, (∀ y ∈ U, β x y = 0) → x = 0) ∧
  (∀ y ∈ U, (∀ x ∈ V, β x y = 0) → y = 0)

def NoZeros (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (V U : Submodule ℝ W) : Prop :=
  ∀ x ∈ V, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → β x y ≠ 0

def NoRankOne (β : W →ₗ[ℝ] W →ₗ[ℝ] E) : Prop :=
  ∀ e, finrank ℝ (LinearMap.range (coeff β e)) ≠ 1

variable {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {V U : Submodule ℝ W}

theorem coeff_apply (e : E) (v w : W) : coeff β e v w = ⟪e, β v w⟫ := rfl

theorem mem_support {v : W} (hv : v ∈ V) (w : W) : β v w ∈ supportSpan β V :=
  Submodule.subset_span (s := {e | ∃ v ∈ V, ∃ w, β v w = e}) ⟨v,hv,w,rfl⟩

theorem support_mono (h : V ≤ U) : supportSpan β V ≤ supportSpan β U := by
  apply Submodule.span_le.mpr
  rintro e ⟨v,hv,w,rfl⟩
  exact mem_support (h hv) w

theorem support_orthogonal (hf : IsFlat β) (hs : Symmetric β)
    (hz : ∀ v ∈ V, ∀ u ∈ U, β v u = 0) :
    supportSpan β V ≤ (supportSpan β U)ᗮ := by
  apply Submodule.span_le.mpr
  rintro e ⟨v,hv,w,rfl⟩
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro f h
  have hsub : supportSpan β U ≤ LinearMap.ker (innerₗ E (β v w)) := by
    apply Submodule.span_le.mpr
    rintro t ⟨u,hu,z,rfl⟩
    change ⟪β v w, β u z⟫ = 0
    rw [hs v w, hf w v u z, hs u v, hz v hv u hu, inner_zero_left]
  exact hsub h

variable [FiniteDimensional ℝ E]

theorem pairRank_add (A B : Submodule ℝ E) :
    pairRank A B + finrank ℝ (A ⊓ Bᗮ : Submodule ℝ E) = finrank ℝ A :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem pairRank_add_orthogonal (A B : Submodule ℝ E) :
    pairRank A B + finrank ℝ Bᗮ = finrank ℝ (A ⊔ Bᗮ : Submodule ℝ E) := by
  have := pairRank_add A B
  have := A.finrank_sup_add_finrank_inf_eq Bᗮ
  omega

theorem pairRank_symm (A B : Submodule ℝ E) : pairRank A B = pairRank B A := by
  have he : (A ⊔ Bᗮ : Submodule ℝ E)ᗮ = B ⊓ Aᗮ := by
    apply le_antisymm
    · refine le_inf ?_ (Submodule.orthogonal_le le_sup_left)
      have h : (A ⊔ Bᗮ : Submodule ℝ E)ᗮ ≤ Bᗮᗮ := Submodule.orthogonal_le le_sup_right
      simpa only [Submodule.orthogonal_orthogonal] using h
    · intro z hz
      apply (Submodule.mem_orthogonal _ _).mpr
      intro t ht
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
      rw [inner_add_left, (A.mem_orthogonal z).mp hz.2 a ha,
        (B.mem_orthogonal' b).mp hb z hz.1, zero_add]
  have h := (A ⊔ Bᗮ : Submodule ℝ E).finrank_add_finrank_orthogonal
  rw [he] at h
  have := B.finrank_add_finrank_orthogonal
  have := pairRank_add_orthogonal A B
  have := pairRank_add B A
  omega

theorem pairRank_mono {A B A' B' : Submodule ℝ E}
    (ha : A ≤ A') (hb : B ≤ B') : pairRank A B ≤ pairRank A' B' := by
  have h₁ := Submodule.finrank_mono (sup_le_sup ha (le_refl Bᗮ))
  have h₂ := Submodule.finrank_mono (inf_le_inf (le_refl A') (Submodule.orthogonal_le hb))
  have := pairRank_add_orthogonal A B
  have := pairRank_add_orthogonal A' B
  have := pairRank_add A' B
  have := pairRank_add A' B'
  omega

omit [FiniteDimensional ℝ E] in
theorem pairRank_same (A : Submodule ℝ E) : pairRank A A = finrank ℝ A := by
  unfold pairRank
  rw [A.inf_orthogonal_eq_bot, finrank_bot, Nat.sub_zero]

theorem pairRank_split {A B A₀ A₁ C D : Submodule ℝ E}
    (ha₀ : A₀ ≤ A) (ha₁ : A₁ ≤ A) (hc : C ≤ B) (hd : D ≤ B)
    (ho : A₀ ≤ Cᗮ) : pairRank A₀ D + pairRank A₁ C ≤ pairRank A B := by
  have h₀ := pairRank_mono (le_inf ha₀ ho) hd
  have h₁ := pairRank_mono ha₁ (le_refl C)
  have he : (A ⊓ Cᗮ) ⊓ Bᗮ = A ⊓ Bᗮ := by
    rw [inf_assoc, inf_eq_right.mpr (Submodule.orthogonal_le hc)]
  have hm := pairRank_add (A ⊓ Cᗮ) B
  rw [he] at hm
  have := pairRank_add A C
  have := pairRank_add A B
  omega

variable [FiniteDimensional ℝ W]

theorem noZeros_lower (hs : Symmetric β) (hf : IsFlat β)
    (hV : V ≠ ⊥) (hU : U ≠ ⊥) (hn : NoZeros β V U) :
    finrank ℝ V + finrank ℝ U ≤ pairRank (supportSpan β V) (supportSpan β U) + 1 := by
  let f := β.compl₁₂ V.subtype U.subtype
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hV
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hU
  have ff : IsFlat f := fun x y v u => hf x y v u
  have fn : Nonsingular f := fun v u hv hu => hn v v.property u u.property
    (fun h => hv (Subtype.ext h)) (fun h => hu (Subtype.ext h))
  have h1 : valueSpan f ≤ supportSpan β V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,u,rfl⟩
    exact mem_support v.property u.val
  have h2 : valueSpan f ≤ supportSpan β U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,u,rfl⟩
    change β v.val u.val ∈ supportSpan β U
    rw [hs]
    exact mem_support u.property v.val
  have h3 := pairRank_mono h1 h2
  rw [pairRank_same] at h3
  exact (nonsingularDimension f ff fn).trans (Nat.add_le_add_right h3 1)

theorem complementInside {S T : Submodule ℝ W} (h : S ≤ T) :
    ∃ Z : Submodule ℝ W, Z ≤ T ∧ Disjoint S Z ∧ S ⊔ Z = T ∧
      finrank ℝ S + finrank ℝ Z = finrank ℝ T := by
  let Z := T ⊓ Sᗮ
  have hZ : Z ≤ T := inf_le_left
  have hdis : Disjoint S Z := by
    apply disjoint_iff.mpr
    exact le_bot_iff.mp ((inf_le_inf (le_refl S) (show Z ≤ Sᗮ from inf_le_right)).trans
      S.inf_orthogonal_eq_bot.le)
  have hsup : S ⊔ Z = T := by
    apply le_antisymm (sup_le h hZ)
    intro t ht
    have hm : t ∈ S ⊔ Sᗮ := by rw [Submodule.sup_orthogonal_of_completeSpace]; trivial
    obtain ⟨s,hs,z,hz,rfl⟩ := Submodule.mem_sup.mp hm
    have hzt : z ∈ T := by simpa using T.sub_mem ht (h hs)
    exact Submodule.mem_sup.mpr ⟨s,hs,z,⟨hzt,hz⟩,rfl⟩
  refine ⟨Z,hZ,hdis,hsup,?_⟩
  have hm := S.finrank_sup_add_finrank_inf_eq Z
  rw [hsup,hdis.eq_bot,finrank_bot,add_zero] at hm
  exact hm.symm

end Gerzon.Flat
