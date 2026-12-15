import Applications
/-! Integral dual lengths when q=24j+21 and m(m+1) has squarefree odd part. -/
noncomputable section
namespace Gerzon.Even
open Finset Gerzon.Geometry Gerzon.Bounds
set_option maxHeartbeats 500000

lemma frobPlus {d : ℕ} (A B C : Symm d) : frob (A+B) C = frob A C + frob B C := by
  simp only [frob,Pi.add_apply,add_mul,sum_add_distrib]

lemma moments {n d : ℕ} {q : ℝ} {v : Fin n → Vec d}
    (h : Residual q v (fun _ : Fin 0 => 0)) (w : Vec d) :
    2*(∑ i, ip (v i) w ^ 2) = q * (q^2-1)*ip w w ∧
    2*(∑ i, ip (v i) w ^ 4) = 3 * (q^2-1)*(ip w w)^2 := by
  have hf := h.frame
  have ht := h.tensor (P w)
  simp only [Geometry.R,Phi,univ_eq_empty,sum_empty] at hf ht
  have h₂ := congrArg (fun B => frob B (P w)) (sub_eq_zero.mp hf.symm)
  have h₄ := congrArg (fun B => frob B (P w)) (sub_eq_zero.mp ht.symm)
  simp only [frob_smul,frob_eye,trP,frob_sum,frob_P,← mul_sum] at h₂
  have hh (i : Fin n) :
      frob (P w) (P (v i))/(q^2-1) * frob (P (v i)) (P w) = ip (v i) w ^ 4 / (q^2-1) := by
    rw [frob_comm (P w),frob_P,div_mul_eq_mul_div]; ring
  simp only [frobPlus,frob_smul,frob_eye,trP,frob_sum,hh,← sum_div] at h₄
  rw [frob_P] at h₄
  have hq := h.toCritical.qne
  have hb := h.toCritical.bne
  constructor
  · field_simp at h₂
    apply mul_left_cancel₀ hq
    linarith only [h₂]
  · field_simp at h₄
    linarith only [h₄]

lemma denOne {a b c : ℕ} {t : ℝ} (hb : 0 < b) (ha : (a:ℝ) = b*t)
    (hc : ∃ y : ℕ, (y:ℝ) = c*t^2)
    (hf : ∀ p : ℕ, p.Prime → ¬ p*p ∣ c) : ∃ s : ℕ, t = (s:ℝ) := by
  obtain ⟨u,v,huv,ha',hb'⟩ := Nat.exists_coprime a b
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_right _ hb
  have h₁ : (u:ℝ) = v*t := by
    apply mul_right_cancel₀ (show (a.gcd b:ℝ) ≠ 0 by positivity)
    rw [← Nat.cast_mul,← ha',ha,mul_right_comm (v:ℝ),← Nat.cast_mul,← hb']
  suffices hv : v=1 by
    subst v; rw [Nat.cast_one,one_mul] at h₁; exact ⟨u,h₁.symm⟩
  obtain ⟨y,hy⟩ := hc
  have he : v^2*y = c*u^2 := by
    have he' : (v:ℝ)^2*y = (c:ℝ)*u^2 := by rw [h₁,hy]; ring
    exact_mod_cast he'
  have hd : v^2 ∣ c := (huv.symm.pow 2 2).dvd_of_dvd_mul_right ⟨y,he.symm⟩
  by_contra hn
  obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd hn
  exact hf p hp (dvd_trans (by rw [sq]; exact mul_dvd_mul hpv hpv) hd)

def oddPart (j : ℕ) := (6*j+5)*(12*j+11)

lemma sf {j : ℕ} (hs : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p*p ∣ (12*j+10)*(12*j+10+1))
    (p : ℕ) (hp : p.Prime) : ¬p*p ∣ 3*oddPart j := by
  have h2 : oddPart j % 2 = 1 := by
    unfold oddPart
    rw [Nat.mul_mod,show (6*j+5)%2=1 by omega,show (12*j+11)%2=1 by omega]
  have h3 : oddPart j % 3 = 1 := by
    unfold oddPart
    rw [Nat.mul_mod,show (6*j+5)%3=2 by omega,show (12*j+11)%3=2 by omega]
  have hlo := hp.two_le
  by_cases he : p=2
  · subst p; omega
  by_cases ht : p=3
  · subst p; omega
  intro hd
  have hne : ¬p ∣ 3 := fun hh => by have := Nat.le_of_dvd (by decide : 0<3) hh; omega
  have hu := Sieve.square_divisor hp hne hd
  apply hs p hp (by omega)
  rw [show (12*j+10)*(12*j+10+1)=2*oddPart j by unfold oddPart; ring]
  exact dvd_mul_of_dvd_right hu _

lemma paritySq (z : ℤ) : z^4 ≡ z^2 [ZMOD 2] := by
  rcases (show z%2=0 ∨ z%2=1 by omega) with hz | hz
  · have hh : z ≡ 0 [ZMOD 2] := hz
    exact (hh.pow 4).trans (by simpa using (hh.pow 2).symm)
  have hh : z ≡ 1 [ZMOD 2] := hz
  exact (hh.pow 4).trans (by simpa using (hh.pow 2).symm)

theorem dualLength {n d j q : ℕ} {v : Fin n → Vec d}
    (h : Residual (q:ℝ) v (fun _ : Fin 0 => 0))
    (hq : q = 24*j+21)
    (hs : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p*p ∣ (12*j+10)*(12*j+10+1))
    (w : Vec d) (hw : ∀ i, ∃ z : ℤ, ip (v i) w = (z:ℝ)) :
    ∃ z : ℤ, ip w w = (z:ℝ) := by
  choose z hz using hw
  let a := ∑ i, z i ^ 2
  let b := ∑ i, z i ^ 4
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := sum_nonneg fun _ _ => by positivity
  let c := oddPart j
  have hc : 0 < c := by unfold c oddPart; positivity
  have hq0 : 0 < q := by omega
  have hrel : (q:ℝ)^2-1=8*c := by rw [hq]; unfold c oddPart; push_cast; ring
  obtain ⟨h1,h2⟩ := moments h w
  have ea : (a:ℝ) = ∑ i, ip (v i) w^2 := by simp only [a,Int.cast_sum,Int.cast_pow,hz]
  have eb : (b:ℝ) = ∑ i, ip (v i) w^4 := by simp only [b,Int.cast_sum,Int.cast_pow,hz]
  rw [← ea,hrel] at h1
  rw [← eb,hrel] at h2
  have ha' : (a.toNat:ℝ) = ((2*q*c:ℕ):ℝ)*(2*ip w w) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ha]; push_cast; linarith only [h1]
  have hb' : (b.toNat:ℝ) = ((3*c:ℕ):ℝ)*(2*ip w w)^2 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hb]; push_cast; linarith only [h2]
  obtain ⟨s,h₀⟩ := denOne (by positivity) ha' ⟨_,hb'⟩ (sf hs)
  rw [h₀] at ha' hb'
  have he₁ : a.toNat=2*q*c*s := by exact_mod_cast ha'
  have he₂ : b.toNat=3*c*s^2 := by exact_mod_cast hb'
  have hm : b ≡ a [ZMOD 2] := by
    unfold a b
    rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
    exact dvd_sum fun i _ => Int.modEq_iff_dvd.mp (paritySq (z i))
  have hc2 : c%2=1 := by
    unfold c oddPart
    rw [Nat.mul_mod,show (6*j+5)%2=1 by omega,show (12*j+11)%2=1 by omega]
  have hev : b.toNat%2=0 := by
    have h₁ : a.toNat%2 = 0 := by
      rw [he₁, mul_assoc, mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    unfold Int.ModEq at hm
    omega
  have hss : s%2=0 := by
    rw [he₂,Nat.mul_mod,Nat.mul_mod 3 c,hc2,sq,Nat.mul_mod s s] at hev
    by_contra ht
    rw [show s%2=1 by omega] at hev
    norm_num at hev
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hss
  rw [hu,Nat.cast_mul,Nat.cast_ofNat] at h₀
  refine ⟨u,?_⟩
  rw [Int.cast_natCast]
  linarith only [h₀]

end Gerzon.Even
end
