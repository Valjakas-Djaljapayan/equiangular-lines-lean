import DenseProjection
import DenseScalar
import Plateau

/-! Enough of the fixed-angle upper bound for all the applications in this
paper. The proof uses a projection onto the span of the line projectors
and a rank estimate on the complementary spectrum. -/
noncomputable section
namespace Gerzon.Dense
open Finset Gerzon.Geometry Gerzon.Bounds Gerzon.Maximal
theorem bound {m n p : ℕ} {x : Fin n → Vec m} (hp : 3 ≤ p) (ho : p%2=1)
    (h : System x (1/(p:ℝ))) (h4 : 29 ≤ n → 4*(m-1) ≤ n) (h5 : m*m ≤ 5*n) :
    n ≤ D p := by
  by_contra! hn
  have h29 : 29 ≤ n := by
    have hl := D_mono hp
    have hh : D 3 = 28 := by decide
    omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpr : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpr' : 0 < (p:ℝ) := by linarith
  have hb : 0 < (p:ℝ)^2-1 := by nlinarith
  let v := fun i => Real.sqrt p • x i
  obtain ⟨hy,he⟩ := scaledSystem (by linarith) h
  have hf : Frame p ((p:ℝ)^2-1) n (p*((p:ℝ)^2-1)/2) (n+((p:ℝ)^2-1)) v :=
    ⟨rfl,rfl,rfl,hb,by positivity,hn0,by positivity,by rw [Fintype.card_fin],hy,he⟩
  have hN : ((p:ℝ)^2-2)*((p:ℝ)^2-1)/2+1 ≤ n := by
    have hs : (D p:ℝ)+1 ≤ n := by exact_mod_cast (by omega : D p+1 ≤ n)
    rw [count_real hp,show (d p:ℝ)=(p:ℝ)^2-2 by linarith only [realDimension (dim_eq hp)]] at hs
    exact hs
  have hq : (p:ℝ)=3 ∨ 5≤(p:ℝ) := by exact_mod_cast (by omega : p=3 ∨ 5≤p)
  have h4' : 4*(((m-1 : ℕ)):ℝ) ≤ (n:ℝ) := by exact_mod_cast h4 h29
  have h5' : (((m-1 : ℕ)):ℝ)^2 ≤ 5*(n:ℝ) := by
    rw [sq]
    exact_mod_cast (sq_mono (Nat.sub_le m 1)).trans h5
  have hc := hf.card_bound fun j => by
    by_cases hz : Hole.eig v j=0
    · rw [hz]; exact hf.hpos.le
    obtain ⟨hs,hu⟩ := hf.coarse j hz
    exact scalar hq hN (Nat.cast_nonneg _) h4' h5'
      ((Hole.gpsd v).eigenvalues_nonneg j) hs hu (hf.spectral_upper j)
  linarith only [hc,hN]
end Gerzon.Dense
end
