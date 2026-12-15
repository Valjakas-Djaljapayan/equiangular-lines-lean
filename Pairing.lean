import PairSmall
import PairSplit

/-! Complete geometric proof of the pairing-rank inequality in §2 and
its common-kernel corollary. The target is not required to be spanned. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E}

private theorem rankAux (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (n : ℕ) (V U : Submodule ℝ W) (hn : Nondeg β V U)
    (hsize : finrank ℝ V + finrank ℝ U ≤ n) :
    3*(finrank ℝ V+finrank ℝ U) ≤ 4*pairRank (supportSpan β V) (supportSpan β U) := by
  induction n generalizing V U with
  | zero => omega
  | succ n ih =>
    by_cases hV : V = ⊥
    · have hU : U = ⊥ := by
        apply le_bot_iff.mp
        intro y hy
        rw [Submodule.mem_bot]
        apply hn.2 y hy
        intro x hx
        rw [hV,Submodule.mem_bot] at hx
        simp [hx]
      rw [hV,hU,finrank_bot]
      omega
    by_cases hU : U = ⊥
    · exfalso
      apply hV
      apply le_bot_iff.mp
      intro x hx
      rw [Submodule.mem_bot]
      apply hn.1 x hx
      intro y hy
      rw [hU,Submodule.mem_bot] at hy
      simp [hy]
    by_cases hz : NoZeros β V U
    · have hlow := noZeros_lower hs hf hV hU hz
      by_cases hbig : 4 ≤ finrank ℝ V + finrank ℝ U
      · omega
      have hv : 0 < finrank ℝ V :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV)
      have hu : 0 < finrank ℝ U :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU)
      have hz' : NoZeros β U V := by
        intro y hy x hx hy0 hx0
        rw [hs y x]
        exact hz x hx y hy hx0 hy0
      have hu' := smallPair hs hf hr hV hU hz (by omega)
      have hv' := smallPair hs hf hr hU hV hz' (by omega)
      rw [pairRank_symm] at hv'
      omega
    · obtain ⟨V₀,V₁,Y,U₁,hn₀,hn₁,haddV,haddU,hposV,hposY,hp⟩ := splitAtZero hs hf hn hz
      have h₀ := ih V₀ U₁ hn₀ (by omega)
      have h₁ := ih V₁ Y hn₁ (by omega)
      omega

/-- Lemma 2.1. Pairing rank is measured by dimension minus the dimension
of the left kernel of the induced inner-product pairing. -/
theorem pairingRank (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (V U : Submodule ℝ W) (hn : Nondeg β V U) :
    3*(finrank ℝ V+finrank ℝ U) ≤ 4*pairRank (supportSpan β V) (supportSpan β U) :=
  rankAux hs hf hr _ V U hn (le_refl _)

/-- Corollary 2.2, with the trivial common kernel stated explicitly. -/
theorem flatRank (hs : Symmetric β) (hf : IsFlat β) (hr : NoRankOne β)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0) :
    3 * finrank ℝ W ≤ 2 * finrank ℝ E := by
  have hn : Nondeg β ⊤ ⊤ := by
    constructor
    · exact fun x _ h => hk x (fun y => h y Submodule.mem_top)
    · intro y _ h
      apply hk
      intro x
      rw [hs y x]
      exact h x Submodule.mem_top
  have h := pairingRank hs hf hr ⊤ ⊤ hn
  rw [pairRank_same,finrank_top] at h
  have hle := (supportSpan β ⊤).finrank_le
  omega

end Gerzon.Flat
