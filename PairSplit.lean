import PairRank
/-! The zero-pair split of Lemma 2.1. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {V U : Submodule ℝ W}

def annihilator (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (Y : Submodule ℝ W) : Submodule ℝ W where
  carrier := {v | ∀ y ∈ Y, β v y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw y hy
    simp [hv y hy, hw y hy]
  smul_mem' := by
    intro c v hv y hy
    simp [hv y hy]

theorem splitAtZero (hs : Symmetric β) (hf : IsFlat β) (hn : Nondeg β V U)
    (hz : ¬ NoZeros β V U) :
    ∃ V₀ V₁ Y U₁ : Submodule ℝ W,
      Nondeg β V₀ U₁ ∧ Nondeg β V₁ Y ∧
      finrank ℝ V₀ + finrank ℝ V₁ = finrank ℝ V ∧
      finrank ℝ Y + finrank ℝ U₁ = finrank ℝ U ∧
      0 < finrank ℝ V₀ ∧ 0 < finrank ℝ Y ∧
      pairRank (supportSpan β V₀) (supportSpan β U₁) +
      pairRank (supportSpan β V₁) (supportSpan β Y) ≤
      pairRank (supportSpan β V) (supportSpan β U) := by
  unfold NoZeros at hz
  push_neg at hz
  obtain ⟨x,hx,y,hy,hx0,hy0,hxy⟩ := hz
  let Y := U ⊓ LinearMap.ker (β x)
  let V₀ := V ⊓ annihilator β Y
  have hY : Y ≤ U := inf_le_left
  have hV₀ : V₀ ≤ V := inf_le_left
  have hyY : y ∈ Y := ⟨hy,hxy⟩
  have hxV : x ∈ V₀ := ⟨hx,fun _ h => h.2⟩
  have hzero : ∀ v ∈ V₀, ∀ u ∈ Y, β v u = 0 := fun _ h => h.2
  obtain ⟨V₁,hV₁,hdV,heV,hrV⟩ := complementInside hV₀
  obtain ⟨U₁,hU₁,hdU,heU,hrU⟩ := complementInside hY
  have hn₀ : Nondeg β V₀ U₁ := by
    constructor
    · intro v hv h
      apply hn.1 v (hV₀ hv)
      intro u hu
      rw [← heU] at hu
      obtain ⟨y',hy',u',hu',rfl⟩ := mem_sup.mp hu
      rw [map_add, hzero v hv y' hy',h u' hu',zero_add]
    · intro u hu h
      exact Submodule.disjoint_def.mp hdU u ⟨hU₁ hu, h x hxV⟩ hu
  have hn₁ : Nondeg β V₁ Y := by
    constructor
    · intro v hv h
      exact Submodule.disjoint_def.mp hdV v ⟨hV₁ hv,h⟩ hv
    · intro u hu h
      apply hn.2 u (hY hu)
      intro v hv
      rw [← heV] at hv
      obtain ⟨v',hv',v'',hv'',rfl⟩ := mem_sup.mp hv
      rw [map_add, LinearMap.add_apply, hzero v' hv' u hu, h v'' hv'', zero_add]
  have hposV : 0 < finrank ℝ V₀ :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (V₀.ne_bot_iff.mpr ⟨x,hxV,hx0⟩))
  have hposY : 0 < finrank ℝ Y :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (Y.ne_bot_iff.mpr ⟨y,hyY,hy0⟩))
  exact ⟨V₀,V₁,Y,U₁,hn₀,hn₁,hrV,hrU,hposV,hposY,
    pairRank_split (support_mono hV₀) (support_mono hV₁) (support_mono hY)
      (support_mono hU₁) (support_orthogonal hf hs hzero)⟩

end Gerzon.Flat
