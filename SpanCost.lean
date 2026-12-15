import Packet
noncomputable section
namespace Gerzon.SpanBounds
set_option maxHeartbeats 1000000

variable {q k M β N α T ℓ z s t : ℝ}

theorem Parameters.radius_data (h : Parameters q k M β N α T)
    (hr : (10:ℝ)^30*q≤M-k) (z : ℝ) :
    let D := radius q (M-k) z
    0 ≤ D ∧ 0 ≤ D-1-k/β ∧ D-1-k/β ≤ D+2 ∧ (z ≤ q → D ≤ 8*q) ∧
    (q < z → D*Real.sqrt (M-k) ≤ 1000000*q^2) := by
  intro D
  obtain ⟨hq,_,hb,_⟩ := h.sizes
  have hq' := h.lower
  have hk := h.k0
  have hR : 0 < M-k := by linarith
  have hs := Real.sqrt_pos_of_pos hR
  have hs' : Real.sqrt (M-k) ≤ q := (Real.sqrt_le_iff).mpr
    ⟨hq.le,by linarith only [hk,h.hm]⟩
  have hr' : 8*q ≤ D := by
    unfold D radius
    split
    · exact le_rfl
    exact (le_div_iff₀ hs).mpr (by nlinarith [mul_le_mul_of_nonneg_left hs' hq.le])
  have hu : k/β ≤ 2 := (div_le_iff₀ hb).mpr (by nlinarith [h.k1,h.hb])
  have hl := div_nonneg hk hb.le
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  · intro hcase; simp [D,radius,hcase]
  intro hcase
  rw [show D = 1000000*q^2/Real.sqrt (M-k) by simp [D,radius,not_le_of_gt hcase],
      div_mul_cancel₀ _ hs.ne']

theorem Parameters.cost_upper (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T)) (hr : (10:ℝ)^30*q≤M-k) (hz : 0<z)
    (hs : 0≤s) (hsr : (M-k)*s^2 ≤ 50000^2) (ht : t ≤ ℓ)
    (ht' : deficit ℓ t ≤ s) (hf : (α-t)^2 ≤ β*k+k^2+2*α*z) :
    |q*(α-t)/β| ≤ radius q (M-k) z := by
  obtain ⟨hq,_,hb,ha,_,_,_,_,_,_,_,hau,_⟩ := h.sizes
  have hq' := h.lower
  have hk := h.k0
  have hk' := h.k1
  have hb' : q^2 ≤ 2*β := by nlinarith [h.hb]
  rw [abs_div,abs_of_pos hb,abs_mul,abs_of_pos hq,div_le_iff₀ hb]
  unfold radius
  split
  · rename_i hcase
    have h₁ : β*k ≤ q^2*q^2 := mul_le_mul (by linarith [h.hb]) hk' hk (sq_nonneg _)
    have h₂ : k^2 ≤ q^2*q^2 := by rw [← sq]; gcongr
    have h₃ := mul_le_mul hau hcase hz.le (by positivity)
    have h₄ : (α-t)^2 ≤ (2*q^2)^2 := by
      linarith only [hf,h₁,h₂,h₃,show 0 ≤ q^4 by positivity]
    have h₅ : |α-t| ≤ 2*q^2 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity,h₄⟩
    nlinarith only [mul_le_mul_of_nonneg_left h₅ hq.le,
      mul_le_mul_of_nonneg_left hb' hq.le,mul_pos hq hb]
  have hR : 0 < M-k := by linarith
  have hs0 := Real.sqrt_pos_of_pos hR
  have hsm : Real.sqrt (M-k) ≤ q := (Real.sqrt_le_iff).mpr ⟨hq.le,by linarith [h.hm]⟩
  have hsr' : s*Real.sqrt (M-k) ≤ 50000 := by
    have h₀ : (s*Real.sqrt (M-k))^2 ≤ 50000^2 := by
      rw [mul_pow,Real.sq_sqrt hR.le,mul_comm]; exact hsr
    nlinarith
  obtain ⟨h₁,h₂,_⟩ := h.ceiling hl
  have hℓ : 0 < ℓ := ha.trans_le h₁
  have hu : 8/q ≤ q := (div_le_iff₀ hq).mpr (by nlinarith)
  have hℓ' : ℓ ≤ q^3 := by
    have hh : 2*q ≤ q^3 := by
      have hqq : 2 ≤ q^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hqq hq.le]
    linarith
  have hdiff : |α-t| * Real.sqrt (M-k) ≤ 50000*q^3 := by
    rcases le_total t α with he | he
    · rw [abs_of_nonneg (sub_nonneg.mpr he)]
      have hneg : α-t ≤ s*ℓ := by
        unfold deficit at ht'
        have hm := (le_div_iff₀ hℓ).mp (show 1-s ≤ t/ℓ by linarith)
        linarith
      calc
        _ ≤ s*ℓ*Real.sqrt (M-k) := mul_le_mul_of_nonneg_right hneg hs0.le
        _ = (s*Real.sqrt (M-k))*ℓ := by ring
        _ ≤ _ := mul_le_mul hsr' hℓ' hℓ.le (by norm_num)
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    have hh : -(α-t) ≤ q := by linarith
    have hhh : 1 ≤ 50000*q := by linarith
    calc
      _ ≤ q*q := mul_le_mul hh hsm hs0.le hq.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hhh (sq_nonneg q)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hs0]
  linarith only [mul_le_mul_of_nonneg_left hdiff hq.le,
    mul_le_mul_of_nonneg_left hb' (sq_nonneg q),show 0 ≤ q^4 by positivity]
end Gerzon.SpanBounds
end
