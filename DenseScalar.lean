import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimate for the high-density range used in the angle
localization arguments. Only q=3 and real q≥5 are needed. -/
namespace Gerzon.Dense

private lemma leading {N b μ : ℝ} (hN : 0 < N) (hb : 0 ≤ b) (h0 : 0 ≤ μ)
    (hs : μ^2 ≤ N*(N+b)) : μ ≤ N+b/2 := by
  apply (sq_le_sq₀ h0 (by positivity)).mp
  linarith only [hs,sq_nonneg b]

private lemma gap_three {N m μ : ℝ}
    (hN : 29 ≤ N) (hm : 0 ≤ m) (h4 : 4*m ≤ N) (h0 : 0 ≤ μ)
    (hs : μ^2 ≤ N*(N+8)) :
    m*μ*12 < (3*N-μ)^2 := by
  have hN0 : 0 < N := by linarith
  have hu : μ ≤ N+4 := by
    linarith only [leading hN0 (by norm_num : (0:ℝ) ≤ 8) h0 hs]
  have hμ : μ ≤ 33*N/29 := by linarith only [hu,hN]
  have hl : 54*N/29 ≤ 3*N-μ := by linarith only [hμ]
  have hz : 0 ≤ 54*N/29 := by positivity
  have h1 := (sq_le_sq₀ hz (hz.trans hl)).mpr hl
  have h2 := mul_le_mul h4 hμ h0 hN0.le
  linarith only [h1,h2,sq_pos_of_pos hN0]

private lemma gap_large {q N m μ : ℝ} (hq : 5 ≤ q)
    (hN : (q^2-2)*(q^2-1)/2+1 ≤ N)
    (hm : 0 ≤ m) (h5 : m^2 ≤ 5*N) (h0 : 0 ≤ μ)
    (hs : μ^2 ≤ N*(N+(q^2-1))) :
    m*μ*(q*(q^2-1)/2) < (q*N-μ)^2 := by
  have hq0 : 0 < q := by linarith
  have hq2 : 25 ≤ q^2 := by nlinarith only [hq]
  have hq4 : 25*q^2 ≤ q^4 := by
    linarith only [mul_le_mul_of_nonneg_right hq2 (sq_nonneg q)]
  have hN1 : q^4 ≤ 3*N := by linarith only [hq2,hq4,hN]
  have hN0 : 0 < N := by linarith only [hN1,hq4,hq2]
  have hμ : μ ≤ 11*N/10 := by
    have hh := leading hN0 (by linarith only [hq2] : 0 ≤ q^2-1) h0 hs
    linarith only [hh,hN1,hq4,hq2]
  have hl : 3*q*N/4 ≤ q*N-μ := by
    linarith only [hμ,mul_le_mul_of_nonneg_right hq hN0.le,hN0]
  have hz : 0 ≤ 3*q*N/4 := by positivity
  have ht := (sq_le_sq₀ hz (hz.trans hl)).mpr hl
  have hm' : m*q^2 ≤ 4*N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul h5 hN1 (by positivity) (by positivity),sq_nonneg N]
  have hb : m*μ*(q*(q^2-1)/2) ≤ 22*q*N^2/10 := by
    have hh := mul_le_mul hm' hμ h0 (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh hq0.le,show 0 ≤ m*μ*q by positivity]
  linarith only [hb,ht,mul_le_mul_of_nonneg_right hq
    (show 0 ≤ q*N^2 by positivity),show 0 < q*N^2 by positivity]

theorem scalar {q N m μ : ℝ} (hq : q=3 ∨ 5≤q)
    (hN : (q^2-2)*(q^2-1)/2+1 ≤ N) (hm : 0≤m)
    (h4 : 4*m ≤ N) (h5 : m^2 ≤ 5*N)
    (h0 : 0 ≤ μ) (hs : μ^2 ≤ N*(N+(q^2-1)))
    (hc : (q*N-μ)^2 ≤ m*(N*(N+(q^2-1))-μ^2))
    (hp : (N+(q^2-1)/2)*(N+(q^2-1))*μ ≤
      N*(N+(q^2-1))*(q*(q^2-1)/2)+μ^3) :
    μ ≤ q*(q^2-1)/2 := by
  let b := q^2-1
  let T := N+b
  let a := q*b/2
  have hgap : m*μ*a < (q*N-μ)^2 := by
    rcases hq with he | hu
    · have hN' : 29 ≤ N := by rw [he] at hN; linarith only [hN]
      have hs' : μ^2 ≤ N*(N+8) := by rw [he] at hs; linarith only [hs]
      have ha : a=12 := by unfold a b; rw [he]; norm_num
      rw [he,ha]
      exact gap_three hN' hm h4 h0 hs'
    exact gap_large hu hN hm h5 h0 hs
  have hpos : 0 < N*T-μ*(μ+a) := by
    by_contra! hd
    have he := mul_le_mul_of_nonneg_left hd hm
    change (q*N-μ)^2 ≤ m*(N*T-μ^2) at hc
    linarith only [hgap,he,hc]
  have hq' : 3 ≤ q := by rcases hq with he | he <;> linarith
  have hb : 0 ≤ b := by unfold b; nlinarith only [hq']
  have hT : q*a ≤ T := by
    unfold T a b
    linarith only [hN]
  have ha : a^2=q*a*b/2 := by unfold a; ring
  have he : (μ-a)*(N*T-μ*(μ+a)) ≤ (q*a-T)*b*μ/2 := by
    change (N+b/2)*T*μ ≤ N*T*a+μ^3 at hp
    linarith only [hp,congrArg (fun x : ℝ => x*μ) ha]
  have hnon : (q*a-T)*b*μ/2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hT) hb) h0)
    (by norm_num)
  change μ ≤ a
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (he.trans hnon) hpos)

end Gerzon.Dense
