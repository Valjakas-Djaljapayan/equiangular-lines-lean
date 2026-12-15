import Full
import Coordinates

/-! The two-distance corollary. The distinguished pole orients every
other line uniquely. Its affine section is a set of ordinary real vectors. -/
noncomputable section
open Finset Gerzon.Threshold
open scoped Classical
namespace Gerzon.Geometry.Two
set_option maxHeartbeats 550000
variable {r p k : ℕ} {q : ℝ} {S T : Finset (Vec r)}

/-- Corollary 6.3, as uniqueness of a set of vectors with the two prescribed
inner products. -/
theorem twoDistance (hp : 3 ≤ p) (ho : p%2 = 1) (hd : p*p = r+3)
    (hc : S.card + k = r*(r+3)/2) (hs : k ≤ limit p) (h : Good (p:ℝ) S) :
    ∃! T, S ⊆ T ∧ Good (p:ℝ) T ∧ T.card = r*(r+3)/2 := by
  have hq : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have he : (p:ℝ)^2 = (↑(r+1 : ℕ) : ℝ)+2 := realDimension (by omega)
  have hn : (r+1+1).choose 2 = r*(r+3)/2+1 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    have hh : (r+1+1)*(r+1) = r*(r+3)+2 := by ring
    omega
  obtain ⟨U,⟨hsu,hU,hu⟩,hun⟩ := completion hp ho (lifting hq he h)
    (k := k) (by rw [encode_card hq]; omega) hs
  obtain ⟨T,rfl⟩ := decode hU (hsu (mem_insert_self _ _))
  refine ⟨T,⟨(enc_le hq).mp hsu,encoded_good hU,?_⟩,?_⟩
  · rw [encode_card hq] at hu; omega
  · rintro V ⟨hsv,hV,hv⟩
    have e := hun (encode p V) ⟨(enc_le hq).mpr hsv,lifting hq he hV,
      by rw [encode_card hq]; omega⟩
    exact Subset.antisymm ((enc_le hq).mp (le_of_eq e)) ((enc_le hq).mp (le_of_eq e.symm))

end Gerzon.Geometry.Two
end
