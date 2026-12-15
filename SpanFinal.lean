import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §8. The final estimate, with exact uniform constants for both cases. -/
noncomputable section
namespace Gerzon.SpanBounds
set_option maxHeartbeats 1200000

theorem finish_span {q R β n z D p T K H Q J : ℝ}
    (hq : 100≤q) (hr : (10:ℝ)^30*q≤R) (hrq : R≤q^2)
    (hb : q^2/2≤β) (hb' : β≤q^2) (hn : R-3≤n) (hn' : n≤q^2)
    (hz : 0<z) (hD : 0≤D) (hpos : 0≤p ∧ 0≤T ∧ 0≤K ∧ 0≤H ∧ 0≤Q ∧ 0≤J)
    (hp : p*q^4≤16*z) (ht : T≤D+2) (hK : K≤1000000*q^2*z)
    (hH : H≤100000*z/q) (hQ : Q≤q*z) (hJ : J≤4*(D+1)*q^4*z)
    (hcase : (z≤q ∧ D≤8*q) ∨ (q<z ∧ D*Real.sqrt R≤1000000*q^2 ∧
      K≤1000000*Real.sqrt n*q*z ∧ Q≤10*Real.sqrt n*z ∧
      J≤40*(D+1)*q^3*Real.sqrt n*z))
    (hmain : n*q*z/(2*β) ≤ T*(4*q*K/β^2+n*q*p/2+q/β*Real.sqrt n*H)+D*Q/β+2*J/(q*β^2)) : False := by
  obtain ⟨hp0,ht0,hk0,hh0,hQ0,hJ0⟩ := hpos
  have hq0 : 0 < q := by linarith
  have hb0 : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hr0 : 0 < R := by linarith
  have hn0 : 0 < n := by linarith
  have has : Real.sqrt n ≤ q := (Real.sqrt_le_iff).mpr ⟨hq0.le,hn'⟩
  have hscale : ∃ V : ℝ, Real.sqrt n ≤ V ∧
      10^10*(D+2)*V ≤ n*q ∧
      K ≤ 1000000*V*q*z ∧ Q ≤ 10*V*z ∧ J ≤ 40*(D+2)*q^3*V*z := by
    rcases hcase with ⟨_,h⟩|⟨_,h,hK',hQ',hJ'⟩
    · refine ⟨q,has,?_,?_,?_,?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
      · linarith only [hK]
      · nlinarith only [hQ,mul_pos hq0 hz]
      · have ht' : 4*(D+1) ≤ 40*(D+2) := by linarith
        linarith only [hJ,mul_le_mul_of_nonneg_right ht' (show 0 ≤ q^4*z by positivity)]
    · refine ⟨Real.sqrt n,le_rfl,?_,hK',hQ',hJ'.trans ?_⟩
      · have hs : Real.sqrt R ≤ q := (Real.sqrt_le_iff).mpr ⟨hq0.le,hrq⟩
        have hsr : R ≤ 2*Real.sqrt n*Real.sqrt R := by
          have hh : Real.sqrt R ≤ 2*Real.sqrt n := by
            apply (Real.sqrt_le_iff).mpr
            refine ⟨by positivity,?_⟩
            rw [mul_pow,Real.sq_sqrt hn0.le]
            linarith
          have := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg R)
          rwa [Real.mul_self_sqrt hr0.le] at this
        have h1 : (D+2)*Real.sqrt R ≤ 1000001*q^2 := by
          nlinarith only [hs,h,hq,sq_nonneg (q-2)]
        have h2 : 10^10*((D+2)*Real.sqrt R) ≤ Real.sqrt n*Real.sqrt R*q := by
          have h3 := mul_le_mul_of_nonneg_right hr hq0.le
          have h4 := mul_le_mul_of_nonneg_right hsr hq0.le
          linarith only [h1,h3,h4,sq_nonneg q]
        apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hr0)
        have he := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg n)
        calc
          _ ≤ Real.sqrt n*Real.sqrt R*q*Real.sqrt n := by linarith only [he]
          _ = _ := by rw [show Real.sqrt n*Real.sqrt R*q*Real.sqrt n =
              (Real.sqrt n)^2*q*Real.sqrt R by ring,Real.sq_sqrt hn0.le]
      · gcongr; linarith
  obtain ⟨V,hV,hsmall,hk,hQ',hj⟩ := hscale
  have hV0 : 0 ≤ V := le_trans (Real.sqrt_nonneg _) hV
  have hnV : n ≤ V*q := by
    calc
      _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0.le).symm
      _ ≤ _ := by gcongr
  have hpb : p*β^2 ≤ 16*z := le_trans (by rw [show q^4=(q^2)^2 by ring]; gcongr) hp
  have hhq : q*H ≤ 100000*z := by rw [mul_comm]; exact (le_div_iff₀ hq0).mp hH
  have ha : 0 < D+2 := by linarith
  have hu : 8*q^2*K+n*q^2*(p*β^2)+2*q*β*Real.sqrt n*(q*H) ≤
      8200016*V*q^3*z := by
    calc
      _ ≤ 8*q^2*(1000000*V*q*z)+(V*q)*q^2*(16*z)+2*q*q^2*V*(100000*z) := by gcongr
      _ = _ := by ring
  have hquad : 0 ≤ 8*q^2*K+n*q^2*(p*β^2)+2*q*β*Real.sqrt n*(q*H) := by positivity
  have hu' := mul_le_mul ht hu hquad ha.le
  have hq' : 2*q*β*D*Q ≤ 2*q*q^2*(D+2)*(10*V*z) := by gcongr; linarith
  have hbig := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ q^3*z by positivity)
  have hlow := mul_le_mul_of_nonneg_left hb (show 0 ≤ n*q^2*z by positivity)
  have hnz : 0 < n*q^4*z := by positivity
  have hcleared : n*q^2*z*β ≤ T*(8*q^2*K+n*q^2*(p*β^2)+2*q*β*Real.sqrt n*(q*H)) +
      2*q*β*D*Q+4*J := by
    convert mul_le_mul_of_nonneg_left hmain (show 0 ≤ 2*q*β^2 by positivity) using 1 <;>
      field_simp <;> ring
  linarith only [hlow,hcleared,hu',hq',hj,hbig,hnz]

end Gerzon.SpanBounds
end
