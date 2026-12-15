import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Section 4, scalar part of the improved 503/1000 threshold.
Q denotes q². Dimension and trace variables p, σ, A, z and X are
normalized by Q. L and b are normalized by √Q. Every constant is exact.
The geometric input is specified explicitly, in terms of scalar equalities
and inequalities. This file does not construct the required subspaces.
-/
namespace Gerzon.Threshold

set_option maxHeartbeats 1200000

/-- Data from the residual trace identities and integer obstruction.
Here σ=s/Q, u=(k−3s/2)/Q, x=v/Q and d=3x+4u. -/
structure Traces (Q k c σ u e x d : ℝ) : Prop where
  big : 10000 ≤ Q
  kmin : Q+2 ≤ 2*k
  kmax : k ≤ 503/1000*Q
  ratio : c*(Q-1) = k
  ranks : k ≤ σ*(Q-1+k)
  excess : u*Q = k-3/2*σ*Q
  nonneg : 0 ≤ u
  norm : 0 ≤ e
  trace : e = c*(1+c)-3*c+9/4*σ
  ceilLo : 8/1000 ≤ x
  ceilHi : x*Q ≤ 8/1000*Q+1
  dim : d = 3*x+4*u

structure Range (σ u e x d : ℝ) : Prop where
  lower : 1/3 ≤ σ
  upper : σ ≤ 336/1000
  u0 : 0 ≤ u
  u1 : u ≤ 101/100000
  e0 : 0 ≤ e
  e1 : e ≤ 151/100000-3/2*u
  x0 : 8/1000 ≤ x
  x1 : x ≤ 81/10000
  dim : d = 3*x+4*u

theorem traceRange {Q k c σ u e x d : ℝ} (H : Traces Q k c σ u e x d) :
    Range σ u e x d := by
  rcases H with ⟨hQ, hk0, hk1, hc, hs, hu, hu0, he0, he, hx0, hx, hd⟩
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  have hk : 0 < Q-1+k := by linarith
  have hσ0 : 1/3 ≤ σ := by
    apply le_of_mul_le_mul_right _ hk
    linarith
  have hσ1 : σ ≤ 336/1000 := by
    apply le_of_mul_le_mul_right _ hQ0
    linarith [mul_nonneg hu0 hQ0.le]
  have hc0 : 0 ≤ c := by
    apply le_of_mul_le_mul_right _ hQ1
    linarith
  have hc1 : c ≤ 5031/10000 := by
    apply le_of_mul_le_mul_right _ hQ1
    linarith
  have he1 : e ≤ 151/100000-3/2*u := by
    apply le_of_mul_le_mul_right _ hQ0
    have hz : c*Q - 1/2*Q - 3/2 ≤ 3/1000*Q := by linarith
    have hprod := mul_le_mul_of_nonneg_left hz hc0
    have hup := mul_le_mul_of_nonneg_right hc1 hQ0.le
    have heQ := congrArg (fun y : ℝ => y*Q) he
    dsimp at heQ
    linarith only [hc, hu, hprod, hup, heQ, hQ0]
  have hu1 : u ≤ 101/100000 := by linarith
  have hx1 : x ≤ 81/10000 := by
    apply le_of_mul_le_mul_right _ hQ0
    linarith
  exact ⟨hσ0, hσ1, hu0, hu1, he0, he1, hx0, hx1, hd⟩

theorem room {σ u e x d : ℝ} (H : Range σ u e x d) :
    4*x+4*u < σ ∧ 24/1000 ≤ d ∧ d ≤ 284/10000 := by
  rcases H with ⟨lo, hi, u0, u1, e0, e1, x0, x1, hd⟩
  constructor
  · linarith
  · constructor <;> linarith

/-- The square-root bound for one compression implies the linear
estimate. Comparing coefficients after squaring avoids rounding a root. -/
theorem compressionLinear {σ u e x d w : ℝ} (H : Range σ u e x d)
    (h : 1 ≤ w → (w-1)^2*(664/1000)*x ≤ d*(d-x)) :
    w ≤ 1271/1000 + 57*u := by
  rcases H with ⟨_, _, u0, _, _, _, x0, x1, hd⟩
  have hx : 0 < x := by linarith
  by_contra! hn
  have hw : 1 ≤ w := by linarith
  have ha : (271/1000 + 57*u)^2 < (w-1)^2 := by
    nlinarith only [hn, u0]
  have hb := mul_lt_mul_of_pos_right ha (show 0 < 664/1000*x by positivity)
  have hc := h hw
  rw [hd] at hc
  have hx2 := mul_le_mul_of_nonneg_right x1 hx.le
  have hu2 := mul_le_mul_of_nonneg_right x0 (sq_nonneg u)
  linarith only [hb, hc, hx2, hu2, mul_nonneg hx.le u0, sq_nonneg u, hx]

theorem gammaBounds {σ u e x d γ : ℝ} (H : Range σ u e x d)
    (hg : (γ+3*x)*d=x) :
    309/1000-56*u ≤ γ ∧ γ ≤ 1/3 ∧ 0 < γ := by
  have hd0 := (room H).2.1
  rcases H with ⟨_, _, u0, u1, _, _, x0, x1, hd⟩
  have hdp : 0 < d := by linarith
  have hxp : 0 < x := by linarith
  have lo : 309/1000-56*u ≤ γ := by
    apply le_of_mul_le_mul_right _ hdp
    linarith only [hg, hd, u0, hdp, mul_le_mul_of_nonneg_right x1 hdp.le,
      mul_le_mul_of_nonneg_right hd0 u0]
  have hi : γ ≤ 1/3 := by
    apply le_of_mul_le_mul_right _ hdp
    linarith [mul_pos hxp hdp]
  exact ⟨lo, hi, by linarith⟩

/-- Scalar consequences of combining the two compressions.
Y2=‖Y‖²/Q, YZ=⟨Y,Z⟩/Q, θ=tr(PᵥPᵤ)/Q. The traces a,b are
the means w_V/v and w_U/v. -/
structure Combination (e x d a b γ : ℝ) : Prop where
  gamma : (γ+3*x)*d=x
  data : ∃ θ Y2 YZ : ℝ,
    0 ≤ θ ∧
    YZ ≤ -2*x*(3/2-(a+b)/2) ∧
    Y2 ≤ 2*x+2*θ-γ*x*(a^2+b^2) ∧
    (49/100)*θ ≤ e+4/5*YZ+4/25*Y2

theorem combineLower {σ u e x d a b γ : ℝ}
    (H : Range σ u e x d) (C : Combination e x d a b γ) :
    4/5*x*(13/5-2*((a+b)/2)+2/5*γ*((a+b)/2)^2) ≤ e := by
  have γp := (gammaBounds H C.gamma).2.2
  have xp : 0 < x := by linarith [H.x0]
  obtain ⟨θ, Y2, YZ, θ0, hYZ, hY2, hθ⟩ := C.data
  have hs := mul_nonneg (mul_pos γp xp).le (sq_nonneg (a-b))
  linarith only [θ0, hYZ, hY2, hθ, hs]

theorem endpoint {u w γ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 101/100000)
    (hw1 : w ≤ 1271/1000+57*u)
    (hg : 309/1000-56*u ≤ γ) (hg1 : γ ≤ 1/3) (hg0 : 0 < γ) :
    58/1000-114*u+2/5*(309/1000-56*u)*(1271/1000)^2 ≤
    13/5-2*w+2/5*γ*w^2 := by
  let m := 1271/1000+57*u
  have hm : w ≤ m := hw1
  have hsum : m+w ≤ 3 := by dsimp [m]; linarith
  have hg2 : γ*(m+w) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hsum hg0.le]
  have hmono := mul_le_mul_of_nonneg_right hg2 (sub_nonneg.mpr hm)
  have hm2 : (1271/1000)^2 ≤ m^2 := by
    dsimp [m]
    nlinarith [sq_nonneg u]
  have hprod := mul_le_mul_of_nonneg_left hm2 hg0.le
  dsimp [m] at hmono hprod hm
  linarith only [hm, hmono, hprod, hg]

theorem refinedContradiction {σ u e x d a b γ : ℝ}
    (H : Range σ u e x d) (C : Combination e x d a b γ)
    (a1 : a ≤ 1271/1000+57*u) (b1 : b ≤ 1271/1000+57*u) : False := by
  have low := combineLower H C
  obtain ⟨hg, hg1, hg0⟩ := gammaBounds H C.gamma
  have h := endpoint (w := (a+b)/2) H.u0 H.u1 (by linarith) hg hg1 hg0
  have hp : 0 ≤ 58/1000-114*u+2/5*(309/1000-56*u)*(1271/1000)^2 := by
    linarith [H.u1]
  have hx : 0 ≤ x := by linarith [H.x0]
  have hpx := mul_le_mul H.x0 h hp hx
  have hfinal : 164/100000-97/100*u < e := by linarith only [hpx, low, H.u0]
  linarith only [hfinal, H.e1, H.u0]


/-! ## Single compression -/

/-- X, A, z and f stand for tr N/Q, (tr(P_T N)-t)/Q,
(v-tr(P_V P_T))/Q and tr(P_V D)/Q. D2=‖D‖²/Q.
The last bound is Cauchy–Schwarz against P_V-aP_T for every real a. -/
structure Single (σ e x d w : ℝ) : Prop where
  nonneg : 0 ≤ w
  data : ∃ p X A h z f D2 : ℝ,
    0 ≤ p ∧ p ≤ d ∧ 0 ≤ A ∧ p ≤ X ∧ (X-3/2*p)^2 ≤ p*e ∧
    h*(σ-p)=X-p ∧ 0 ≤ z ∧ 0 ≤ D2 ∧
    (D2+(1-2*h)*A)*(σ-p) = X^2*(σ-p)-(X-p)^2 ∧
    x*(w-1) = f-(1-h)*z ∧
    ∀ a : ℝ, (f-a*A)^2 ≤ (x-2*a*(x-z)+a^2*p)*D2

private theorem weightedAM {g T R : ℝ} (b L : ℝ) (hT : 0 < T) (h : g^2 ≤ T*R) :
    2*b*L*g ≤ L^2*T+b^2*R := by
  apply le_of_mul_le_mul_right _ hT
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b), sq_nonneg (L*T-b*g)]

private theorem positiveRoot {y : ℝ} (hy : 0 < y) :
    ∃ b : ℝ, 0 < b ∧ b^2 = y :=
  ⟨Real.sqrt y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩

private theorem largeCompression {x p h A z L f D2 w : ℝ}
    (hx0 : 8/1000 ≤ x) (hp : 2*x ≤ p)
    (hL : 0 < L) (hL1 : L ≤ 35/1000) (hh : h ≤ 7/100)
    (hA : 0 ≤ A) (hz : 0 ≤ z)
    (hD : D2+(1-2*h)*A ≤ L^2)
    (hw : x*(w-1) = f-(1-h)*z)
    (cs : ∀ a : ℝ, (f-a*A)^2 ≤ (x-2*a*(x-z)+a^2*p)*D2) :
    ∃ b : ℝ, 0 < b ∧ x*(w-1) ≤ b*L ∧ b^2*p^2=x*(p*(p-x)) := by
  have hx : 0 < x := by linarith
  have hp0 : 0 < p := by linarith
  let a := x/p
  have hap : a*p=x := div_mul_cancel₀ _ hp0.ne'
  have ha : 0 < a := div_pos hx hp0
  have ha1 : a ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hp0
    linarith
  have hb0 : 4/1000 ≤ x*(1-a) := by
    linarith [mul_le_mul_of_nonneg_left ha1 hx.le]
  obtain ⟨b,hb,hbe⟩ := positiveRoot (show 0 < x*(1-a) by linarith)
  have hb1 : 6/100 ≤ b := by nlinarith only [hb0, hb, hbe]
  have hcs : (f-a*A)^2 ≤ (b^2+2*a*z)*D2 := by
    have he : x-2*a*(x-z)+a^2*p = b^2+2*a*z := by
      linarith only [hbe, congrArg (fun t : ℝ => a*t) hap]
    rw [← he]
    exact cs a
  have ht : 0 < b^2+2*a*z := by positivity
  have ham := weightedAM b L ht hcs
  have hAcoeff : 2*b*L*a ≤ b^2*(1-2*h) := by
    have hlo := mul_le_mul_of_nonneg_left ha1 hL.le
    have hi := mul_le_mul_of_nonneg_left hh hb.le
    have htmp : 2*L*a ≤ b*(1-2*h) := by linarith only [hlo, hi, hL1, hb1]
    linarith only [mul_le_mul_of_nonneg_left htmp hb.le]
  have hzcoeff : 2*a*L^2 ≤ 2*b*L*(1-h) := by
    have hlo := mul_le_mul_of_nonneg_right ha1 hL.le
    have hi := mul_le_mul_of_nonneg_left hh hb.le
    have htmp : a*L ≤ b*(1-h) := by linarith only [hlo, hi, hL1, hb1]
    linarith only [mul_le_mul_of_nonneg_left htmp hL.le]
  refine ⟨b, hb, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*b*L by positivity)
    rw [hw]
    linarith only [ham, mul_le_mul_of_nonneg_left hD (sq_nonneg b),
      mul_le_mul_of_nonneg_right hAcoeff hA, mul_le_mul_of_nonneg_right hzcoeff hz]
  · rw [hbe]
    linarith only [congrArg (fun t : ℝ => x*p*t) hap]

theorem singleBound {σ u e x d w : ℝ} (H : Range σ u e x d)
    (S : Single σ e x d w) : w ≤ 1271/1000+57*u := by
  apply compressionLinear H
  intro hw0
  obtain ⟨p,X,A,h,z,f,D2,p0,pd,A0,X0,Xcs,hh,z0,D20,D2eq,hw,cs⟩ := S.data
  have hx : 0 < x := by linarith [H.x0]
  have hp1 : p ≤ 284/10000 := pd.trans (room H).2.2
  have hlo : 0 < σ-p := by linarith [H.lower]
  have hhi : 664/1000 ≤ 1-σ+p := by linarith [H.upper]
  have hhi0 : 0 < 1-σ+p := by linarith
  have he : e ≤ 151/100000 := by linarith [H.e1,H.u0]
  have X1 : X-3/2*p ≤ 66/10000 := by
    have hq := Xcs.trans (mul_le_mul hp1 he H.e0 (by norm_num))
    by_contra! hneg
    nlinarith only [hneg,hq]
  have h1 : h ≤ 7/100 := by
    apply le_of_mul_le_mul_right _ hlo
    linarith only [hh, hp1, X1, H.lower]
  let L := Real.sqrt (p^2/(1-σ+p))
  have L0 : 0 ≤ L := Real.sqrt_nonneg _
  have Leq : L^2*(1-σ+p)=p^2 := by
    dsimp [L]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hhi0.ne']
  have Lp : L^2*(664/1000) ≤ p^2 := by
    linarith only [Leq, mul_le_mul_of_nonneg_left hhi (sq_nonneg L)]
  have hD : D2+(1-2*h)*A ≤ L^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hlo hhi0)
    linarith only [congrArg (fun t : ℝ => t*(1-σ+p)) D2eq,
      congrArg (fun t : ℝ => t*(σ-p)) Leq, sq_nonneg ((1-σ+p)*X-p)]
  have hw1 : 0 ≤ x*(w-1) := mul_nonneg hx.le (sub_nonneg.mpr hw0)
  apply le_of_mul_le_mul_left _ hx
  rcases le_or_gt (2*x) p with hp|hp
  · have hL : 0 < L := by
      dsimp [L]
      have hp0 : 0 < p := by linarith
      positivity
    have hL1 : L ≤ 35/1000 := by
      nlinarith only [Lp, p0, hp1, L0]
    obtain ⟨b,hb,hwb,hbe⟩ := largeCompression H.x0 hp hL hL1 h1 A0 z0 hD hw cs
    have hsq : (x*(w-1))^2 ≤ (b*L)^2 := by nlinarith only [hw1, hwb]
    have hbd := mul_le_mul pd (sub_le_sub_right pd x)
      (show 0 ≤ p-x by linarith) (show 0 ≤ d by linarith)
    linarith only [hsq, mul_le_mul_of_nonneg_left Lp (sq_nonneg b), hbe,
      mul_le_mul_of_nonneg_left hbd hx.le]
  · have hf : x*(w-1) ≤ f := by
      linarith [mul_nonneg (show 0 ≤ 1-h by linarith) z0]
    have hsq : (x*(w-1))^2 ≤ f^2 := by nlinarith only [hw1, hf]
    have hD2 : D2 ≤ L^2 := by
      linarith only [hD, mul_nonneg (show 0 ≤ 1-2*h by linarith) A0]
    have hcs : f^2 ≤ x*D2 := by simpa using cs 0
    have hpx : p^2 ≤ 4*x^2 := by nlinarith only [hp, hx, p0]
    have hdx : 4*x^2 ≤ d*(d-x) := by
      have hd0 : 3*x ≤ d := by linarith [H.dim, H.u0]
      nlinarith only [hd0, hx, mul_nonneg (sub_nonneg.mpr hd0) hx.le,
        sq_nonneg (d-3*x)]
    have hpxd := (hpx.trans hdx)
    linarith only [hsq,hcs,mul_le_mul_of_nonneg_left hD2 hx.le,
      mul_le_mul_of_nonneg_left (Lp.trans hpxd) hx.le]

/-- The scalar consequences of both single compressions and their joint
compression are incompatible with the original trace bounds. -/
theorem refinedNoTerminal {Q k c σ u e x d a b γ : ℝ}
    (H : Traces Q k c σ u e x d) (A : Single σ e x d a)
    (B : Single σ e x d b) (C : Combination e x d a b γ) : False := by
  have hr := traceRange H
  exact refinedContradiction hr C (singleBound hr A) (singleBound hr B)

end Gerzon.Threshold
