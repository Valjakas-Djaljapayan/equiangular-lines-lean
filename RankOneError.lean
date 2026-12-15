import CongruenceNorm
import Congruences

namespace Gerzon.Congruences.RealFrame
open Matrix
variable {d n : ℕ} {v : Fin n → V d} {q : ℝ}

noncomputable def switched (v : Fin n → V d) (s : Fin n → ℤ) : Fin n → V d :=
  fun i => (s i : ℝ) • v i

lemma switch_dot (v : Fin n → V d) (s : Fin n → ℤ) (i j : Fin n) :
    switched v s i ⬝ᵥ switched v s j =
      ((s i : ℝ) * (s j : ℝ)) * (v i ⬝ᵥ v j) := by
  simp only [switched, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc, mul_left_comm]

lemma switch_frame (h : Frame v q) {s : Fin n → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Frame (switched v s) q := by
  refine ⟨h.hq, h.dim, fun i => ?_, fun i j hij => ?_⟩
  · rw [switch_dot, h.diag]
    rcases hs i with hh | hh <;> simp [hh]
  · rw [switch_dot, mul_pow, h.off i j hij]
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> norm_num [hi, hj]

lemma switch_shift (v : Fin n → V d) (a : ℝ) {s : Fin n → ℤ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (i j : Fin n) :
    switched v s i ⬝ᵥ (shiftF (switched v s) a *ᵥ switched v s j) =
      ((s i : ℝ) * (s j : ℝ)) * (v i ⬝ᵥ (shiftF v a *ᵥ v j)) := by
  rw [shift_eval, shift_eval, switch_dot v s i j, mul_sub, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [switch_dot, switch_dot]
    rcases hs k with h | h <;> rw [h] <;> push_cast <;> ring
  · ring

lemma lifted_residue (h : Frame v q) {a : ℝ} {p : ℤ} {e : ℕ}
    (hp : primeDivisor p) (hodd : 2 < p) (E : Fin n → Fin n → ℤ)
    (hr : ∀ i j k l, E i j * E k l = E i l * E k j)
    (herr : ∀ i j, ∃ t : ℤ, v i ⬝ᵥ (shiftF v a *ᵥ v j) =
      (E i j : ℝ) + ((p ^ e : ℤ) : ℝ) * (t : ℝ)) :
    ∃ (s : Fin n → ℤ) (c₀ : ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, ∃ z : ℤ, switched v s i ⬝ᵥ (shiftF (switched v s) a *ᵥ switched v s j) =
        c₀ + ((p ^ e : ℤ) : ℝ) * (z : ℝ) := by
  have hcon (i j k l : Fin n)
      (he : v i ⬝ᵥ (shiftF v a *ᵥ v j) = v k ⬝ᵥ (shiftF v a *ᵥ v l)) :
      p ^ e ∣ E i j - E k l := by
    obtain ⟨x, hx⟩ := herr i j
    obtain ⟨y, hy⟩ := herr k l
    refine ⟨y - x, ?_⟩
    have hcast : (E i j : ℝ) - E k l = ((p ^ e : ℤ) : ℝ) * ((y : ℝ) - x) := by
      linarith only [he, hx, hy]
    exact_mod_cast hcast
  obtain ⟨c, s, hs, hE⟩ := switch_rank_one hp hodd e E hr
    (fun i j => hcon i j j i (dot_swap _ _ _ (shift_symm v a)))
    (fun i j => hcon i i j j ((diagonal_eval h a i).trans (diagonal_eval h a j).symm))
  refine ⟨s, c, hs, fun i j => ?_⟩
  obtain ⟨z, hz⟩ := hE i j
  obtain ⟨t, ht⟩ := herr i j
  refine ⟨s i * s j * (z + t), ?_⟩
  rw [switch_shift v a hs i j, ht, show E i j = s i * s j * c + p ^ e * z by omega]
  rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> rw [hi, hj] <;> push_cast <;> ring

/-- Sufficient form of the completion statement in §10.3. Under the scaled
Gram conditions the new vector is automatically a different line because q ≥ 3. -/
def oneMore (v : Fin n → V d) (q : ℝ) : Prop :=
  ∃ w : V d, w ⬝ᵥ w = q ∧ ∀ i, (v i ⬝ᵥ w) ^ 2 = 1

lemma switch_back {s : Fin n → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : oneMore (switched v s) q) : oneMore v q := by
  obtain ⟨w, hw, he⟩ := h
  refine ⟨w, hw, fun i => ?_⟩
  have hh := he i
  rcases hs i with hi | hi <;> simpa [switched, hi, smul_dotProduct] using hh

lemma nonzero_error (h : Frame v q) {Q p : ℤ} {e : ℕ}
    (hQ : q = (Q : ℝ)) (hq : 11 ≤ Q) (hodd : Q % 2 = 1)
    (hp : primeDivisor p) (hpodd : 2 < p) (hcop : ¬ p ∣ Q * Q - 1)
    {a D μ lam c : ℝ} (hD : D = d * (q ^ 2 - 1) / 2) (ha : a = q * (q ^ 2 - 1) / 2)
    (hμ : d * μ = n * q) (hn : 63 * D ≤ 64 * n)
    (hL : ∀ i j, v i ⬝ᵥ (shiftF v lam *ᵥ v j) = c)
    (hints : ∃ L C : ℤ, lam = L ∧ c = C) (hc : c ≠ 0)
    (hsmall : 2 * |c| < ((p ^ e : ℤ) : ℝ))
    (hnear : |lam - μ| < 3 * ((p ^ e : ℤ) : ℝ) / 10)
    (ht : ∃ t : ℤ, 2 * (a - lam) = ((p ^ e : ℤ) : ℝ) * (t : ℝ)) :
    (n : ℝ) + 1 = D ∧ oneMore v q := by
  let r : ℤ := Q / 2
  have hQr : Q = 1 + 2 * r := by unfold r; omega
  let b₂ := 2 * r * (r + 1)
  have hb₂ : Q * Q - 1 = 2 * b₂ := by unfold b₂; rw [hQr]; ring
  let A := Q * b₂
  let K := (d : ℤ) * b₂ - n
  have hA : 2 * A = Q * (Q * Q - 1) := by unfold A; rw [hb₂]; ring
  have hK : 2 * (d : ℤ) * b₂ = d * (Q * Q - 1) := by rw [hb₂]; ring
  have hdQ : (d : ℤ) = Q * Q - 2 := by
    have hdim := h.dim
    rw [hQ, sq] at hdim
    exact_mod_cast hdim
  have hD' : D = ((d : ℤ) * b₂ : ℤ) := by
    rw [hD, hQ, sq]
    have he : 2 * (d : ℝ) * b₂ = d * ((Q : ℝ) * Q - 1) := by exact_mod_cast hK
    push_cast; linarith only [he]
  have ha' : a = (A : ℝ) := by
    rw [ha, hQ, sq]
    have he : 2 * (A : ℝ) = Q * ((Q : ℝ) * Q - 1) := by exact_mod_cast hA
    linarith only [he]
  obtain ⟨L, C, hlam, hC⟩ := hints
  let T := A - L
  let β := (n : ℤ) * Q - (d - 1 : ℤ) * L
  have hβ : (β : ℝ) = n * q - ((d : ℝ) - 1) * lam := by
    unfold β; rw [hQ, hlam]; push_cast; ring
  have hq' : 11 ≤ q := by rw [hQ]; exact_mod_cast hq
  have hn0 : 0 < (n : ℝ) := by linarith [(large_parameters h hq' hD ha hn).1]
  obtain ⟨hprod, w, hw, hnorm⟩ := constant_lift h hD (by linarith) hn0 hc hL hβ
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn0)
  have hdiag := diagonal_eval h lam i
  rw [hL, hC, hlam, hQ, sq] at hdiag
  have hcint : C = n + (Q * Q - 1) - Q * L := by exact_mod_cast hdiag
  have hc' : C = Q * T - K := by
    unfold T K A
    rw [hcint, hdQ]
    linarith only [hb₂]
  have hb' : β - (A - T) = Q * C - 2 * T := by
    rw [hc']; unfold T K β A
    rw [hdQ]
    ring
  have hprod' : β * (β - (A - T)) = C * n := by
    rw [show A - T = L by unfold T; omega]
    rw [hlam, hC] at hprod
    exact_mod_cast hprod
  have ht' : p ^ e ∣ T := by
    have h2 : ¬p ∣ 2 := fun hh => (not_le_of_gt hpodd) (Int.le_of_dvd (by decide) hh)
    apply cancel_prime_power hp h2
    obtain ⟨z, hz⟩ := ht
    rw [ha', hlam] at hz
    exact ⟨z, by unfold T; exact_mod_cast hz⟩
  have hnear' : 64 * T ≤ A + 32 * p ^ e := by
    have hd0 : 0 < (d : ℝ) := by nlinarith [h.dim]
    have hbound : 63 * a ≤ 64 * μ := by
      apply le_of_mul_le_mul_left _ hd0
      have hqa : d * a = D * q := by rw [hD, ha]; ring
      linarith only [hqa, hμ, mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ q)]
    have he : 64 * ((A : ℝ) - L) ≤ (A : ℝ) + 32 * ((p ^ e : ℤ) : ℝ) := by
      rw [← ha', ← hlam]
      linarith only [hbound, (abs_lt.mp hnear).1, hsmall, abs_nonneg c]
    unfold T; exact_mod_cast he
  have hc0 : C ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hC; exact hc hC
  have hc1 : -(p ^ e) < 2 * C := by
    have hx : -((p ^ e : ℤ) : ℝ) < 2 * C := by rw [← hC]; linarith [neg_le_abs c]
    exact_mod_cast hx
  have hc2 : 2 * C < p ^ e := by
    have hx : 2 * (C : ℝ) < ((p ^ e : ℤ) : ℝ) := by rw [← hC]; linarith [le_abs_self c]
    exact_mod_cast hx
  have hnin : 2 * (n : ℤ) = (Q * Q - 2) * (Q * Q - 1) - 2 * K := by
    unfold K; rw [← hdQ, hb₂]; ring
  obtain ⟨hcneg, ht0, hk1, hb1⟩ := rank_one_deficiency (m := p ^ e) (e := e) hq hp rfl
    hcop rfl hA hnin hc' hb' hprod' ht' hnear' hc0 hc1 hc2
  have hcneg' : c = -1 := by rw [hC, hcneg]; norm_num
  have hβ' : (β : ℝ) - lam = -q := by
    rw [hlam, hQ, hb1, show L = A by unfold T at ht0; omega]
    push_cast; ring
  refine ⟨?_, w, ?_, fun j => ?_⟩
  · rw [hD']
    have : (n : ℤ) + 1 = (d : ℤ) * b₂ := by unfold K at hk1; omega
    exact_mod_cast this
  · rw [hnorm, hcneg', hβ']; ring
  · rw [hw, hcneg']; norm_num


/-- Theorem 10.2. The prime power is p^e. Rank at most one over ℚ is
expressed by vanishing of every 2×2 integer minor of E. As in the manuscript,
oneMore is a missing representative of squared norm q. -/
theorem rank_one_error (h : Frame v q) {Q p : ℤ} {e : ℕ}
    (hQ : q = (Q : ℝ)) (hq : 11 ≤ Q) (hodd : Q % 2 = 1)
    (hp : primeDivisor p) (hpodd : 2 < p) (hcop : ¬ p ∣ Q * Q - 1)
    {D a : ℝ} (hD : D = (d : ℝ) * (q ^ 2 - 1) / 2) (ha : a = q * (q ^ 2 - 1) / 2)
    (hm : (q ^ 2 - 1) / 2 ≤ ((p ^ e : ℤ) : ℝ)) (E : Fin n → Fin n → ℤ)
    (hr : ∀ i j k l, E i j * E k l = E i l * E k j)
    (herr : ∀ i j, ∃ t : ℤ, v i ⬝ᵥ (shiftF v a *ᵥ v j) =
      (E i j : ℝ) + ((p ^ e : ℤ) : ℝ) * (t : ℝ)) :
    ((n : ℝ) = D ∨ (n : ℝ) + 1 = D ∨ (n : ℝ) < 63 / 64 * D) ∧
    ((n : ℝ) + 1 = D → oneMore v q) := by
  have hq' : 11 ≤ q := by rw [hQ]; exact_mod_cast hq
  have hd : 119 ≤ (d : ℝ) := by nlinarith [h.dim]
  have hb : 120 ≤ q ^ 2 - 1 := by nlinarith
  have hD' : 7140 ≤ D := by nlinarith [mul_le_mul hd hb (by norm_num) (by positivity)]
  by_cases hn : 63 * D ≤ 64 * (n : ℝ)
  · obtain ⟨s, c₀, hs, hcong⟩ := lifted_residue h hp hpodd E hr herr
    have hsw := switch_frame h hs
    let μ := (n : ℝ) * q / d
    have hμ : d * μ = n * q := by unfold μ; field_simp
    have hQr : ∃ z : ℤ, q = 1 + 2 * (z : ℝ) := by
      refine ⟨Q / 2, ?_⟩
      rw [hQ]
      exact_mod_cast (show Q = 1 + 2 * (Q / 2) by omega)
    obtain ⟨lam, c, ht, hsmall, hnear, hL, hints⟩ :=
      constant_residual hsw hq' hQr hD ha hn hμ hm hcong
    by_cases hc : c = 0
    · subst c
      have hh := zero_lift hsw hD (by linarith) (by linarith) hL
      exact ⟨Or.inl hh, fun hbad => by exfalso; linarith⟩
    obtain ⟨hk, he⟩ := nonzero_error hsw hQ hq hodd hp hpodd hcop hD ha hμ hn
      hL hints hc hsmall hnear ht
    exact ⟨Or.inr (Or.inl hk), fun _ => switch_back hs he⟩
  · exact ⟨Or.inr (Or.inr (by linarith)), fun hbad => by exfalso; linarith⟩

end Gerzon.Congruences.RealFrame
