import Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
§5. A quadratic majorant proves the support bound and the equality
conditions from the two scalar moments and the Perron inequality.
The variable t is (q²−1)c. All inequalities are over the reals.
-/
noncomputable section
open Finset
open Gerzon.Geometry
namespace Gerzon.Uniqueness

def Q (q t : ℝ) := (t+1)*((2*q+1)*t+q*(q^2-q-1))
def H (q : ℝ) := q*(q+1)
def weight (q t : ℝ) := max t 0 / (H q-t)
def scale (q : ℝ) := q^3*(q+1)^2

theorem factorization (q t : ℝ) :
    Q q t*(H q-t)-scale q*t =
      (t-q)^2*((q+1)*(q^2-q-1)-(2*q+1)*t) := by
  unfold Q H scale
  ring

theorem denominator {q t : ℝ} (hq : 11 ≤ q) (ht : 9*t ≤ 4*(q^2-1)) :
    0 < H q-t := by
  unfold H
  nlinarith [sq_nonneg q]

theorem strict_majorant {q t : ℝ} (hq : 11 ≤ q)
    (hl : -1 ≤ t) (ht : 9*t ≤ 4*(q^2-1)) :
    scale q * weight q t ≤ Q q t ∧
    (scale q * weight q t = Q q t → t = -1 ∨ t = q) := by
  have hq' : 0 < q := by linarith
  have hden := denominator hq ht
  have hp : 0 < (q+1)*(q^2-q-1)-(2*q+1)*t := by
    have h1 : 0 < q^2-5*q-5 := by nlinarith
    have h2 := mul_pos (by linarith : 0 < q+1) h1
    have h3 := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 2*q+1)
    linarith only [h2,h3]
  rcases le_total 0 t with h | h
  · unfold weight
    rw [max_eq_left h, ← mul_div_assoc, div_le_iff₀ hden, div_eq_iff hden.ne']
    have hf := factorization q t
    constructor
    · linarith only [hf,mul_nonneg (sq_nonneg (t-q)) hp.le]
    · intro he
      right
      by_contra hn
      have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      linarith only [hf,he,mul_pos hs hp]
  · have hm : 0 < (2*q+1)*t+q*(q^2-q-1) := by
      have h1 : 0 < q^2-q-4 := by nlinarith
      have h2 := mul_pos hq' h1
      have h3 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2*q+1)
      linarith only [h2,h3,hq]
    unfold weight Q
    rw [max_eq_right h, zero_div, mul_zero]
    refine ⟨mul_nonneg (by linarith) hm.le, ?_⟩
    intro he
    left
    rcases mul_eq_zero.mp he.symm with h0 | h0
    · linarith
    · exact (hm.ne' h0).elim

variable {ι : Type}
theorem moment_sum (s : Finset ι) (u : ι → ℝ) (q : ℝ)
    (h1 : ∑ i ∈ s, u i = q^2-1)
    (h2 : ∑ i ∈ s, (u i)^2 = (q^2-1)^2) :
    ∑ i ∈ s, Q q (u i) =
    scale q*(q-1)+q*(q^2-q-1)*((s.card : ℝ)-(q-1)*(q^2-1)) := by
  have h (t : ℝ) : Q q t =
      (2*q+1)*t^2+(2*q+1+q*(q^2-q-1))*t+q*(q^2-q-1) := by unfold Q; ring
  simp_rw [h, sum_add_distrib, ← mul_sum, h1, h2, sum_const, nsmul_eq_mul]
  unfold scale
  ring

theorem support (s : Finset ι) (u : ι → ℝ) {q : ℝ} (hq : 11 ≤ q)
    (hu : ∀ i ∈ s, -1 ≤ u i ∧ 9*u i ≤ 4*(q^2-1))
    (h1 : ∑ i ∈ s, u i = q^2-1)
    (h2 : ∑ i ∈ s, (u i)^2 = (q^2-1)^2)
    (hP : q-1 ≤ ∑ i ∈ s, weight q (u i)) :
    (q-1)*(q^2-1) ≤ (s.card : ℝ) ∧
    ((s.card : ℝ) = (q-1)*(q^2-1) →
      (∀ i ∈ s, u i = -1 ∨ u i = q) ∧
      ((s.filter (fun i => 0 < u i)).card : ℝ) = q*(q-1)) := by
  have hq' : 0 < q := by linarith
  have hscale : 0 < scale q := by unfold scale; positivity
  have hc := mul_pos hq' (by nlinarith : 0 < q^2-q-1)
  have hmajor (i : ι) (hi : i ∈ s) :=
    (strict_majorant hq (hu i hi).1 (hu i hi).2).1
  have hm := sum_le_sum hmajor
  have he := moment_sum s u q h1 h2
  have hw := mul_le_mul_of_nonneg_left hP hscale.le
  rw [mul_sum] at hw
  constructor
  · by_contra! ht
    have hn := mul_neg_of_pos_of_neg hc (sub_neg.mpr ht)
    linarith only [hm,he,hw,hn]
  · intro ht
    rw [ht, sub_self, mul_zero, add_zero] at he
    have he' : ∑ i ∈ s, scale q*weight q (u i) = ∑ i ∈ s, Q q (u i) :=
      le_antisymm hm (he ▸ hw)
    have heach := (sum_eq_sum_iff_of_le hmajor).mp he'
    have hval (i : ι) (hi : i ∈ s) :=
      (strict_majorant hq (hu i hi).1 (hu i hi).2).2 (heach i hi)
    refine ⟨hval, ?_⟩
    have hcount : ∑ i ∈ s, (u i+1) =
        ∑ i ∈ s, (if 0 < u i then (q+1) else 0) := by
      apply sum_congr rfl
      intro i hi
      rcases hval i hi with h | h
      · rw [h, if_neg (by norm_num : ¬ 0 < (-1 : ℝ))]
        ring
      · rw [h, if_pos hq']
    rw [sum_add_distrib, h1, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
        nsmul_eq_mul, ht] at hcount
    apply mul_right_cancel₀ (by linarith : q+1 ≠ 0)
    linarith only [hcount]

variable {d : ℕ} {q : ℝ} {x : ι → Vec d}

def coeff (q : ℝ) (x y : Vec d) := q^2 * ip x y ^2 - 1

def exceptional [Fintype ι] (q : ℝ) (x : ι → Vec d) (y : Vec d) :=
  univ.filter (fun i => |ip (x i) y| ≠ 1/q)

lemma ip_comm (x y : Vec d) : ip x y = ip y x := by
  simp only [ip, mul_comm]

lemma ip_sub (x y z : Vec d) : ip x (y-z) = ip x y - ip x z := by
  simp only [ip, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma ip_neg (x y : Vec d) : ip x (-y) = -ip x y := by
  simp only [ip, Pi.neg_apply, mul_neg, sum_neg_distrib]

lemma fs (s : Finset ι) (A : ι → Symm d) (B : Symm d) :
    frob (∑ i ∈ s, A i) B = ∑ i ∈ s, frob (A i) B := by
  unfold frob
  simp only [sum_apply, sum_mul]
  rw [sum_comm (s := s) (f := fun i a => ∑ b, A i s(a,b) * B s(a,b))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma ts (s : Finset ι) (A : ι → Symm d) :
    tr (∑ i ∈ s, A i) = ∑ i ∈ s, tr (A i) := by
  simp only [tr, sum_apply]
  exact sum_comm

theorem expand [Fintype ι] (hq : 11 ≤ q) (h : System x (1/q))
    {y : Vec d} (hy : ip y y = 1)
    (hspan : P y ∈ Submodule.span ℝ (Set.range (fun i => P (x i)))) :
    ∑ i ∈ exceptional q x y, coeff q (x i) y • P (x i) = (q^2-1) • P y := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hq' : q ≠ 0 := by linarith
  have ht := congrArg tr hc
  simp only [tr_sum, tr_smul, trP, h.unit, mul_one, hy] at ht
  have hcoef (i : ι) : coeff q (x i) y = (q^2-1)*c i := by
    have hf := h.coeff c i
    rw [hc, ht, frob_P, ip_comm] at hf
    field_simp at hf
    unfold coeff
    linarith only [hf]
  unfold exceptional
  rw [sum_filter_of_ne (by
    intro i _ hi he
    have ht : coeff q (x i) y = 0 := by
      unfold coeff
      rw [← sq_abs (ip (x i) y), he]
      field_simp
    exact hi (by rw [ht, zero_smul]))]
  simp_rw [hcoef, mul_smul, ← Finset.smul_sum, hc]

lemma first_moment (s : Finset ι) (h : System x (1/q))
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y) :
    ∑ i ∈ s, coeff q (x i) y = q^2-1 := by
  have ht := congrArg tr he
  simp only [ts, tr_smul, trP, h.unit, hy, mul_one] at ht
  exact ht

lemma evaluate (s : Finset ι) {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y) (z : Vec d) :
    ∑ i ∈ s, coeff q (x i) y * ip (x i) y * ip (x i) z = (q^2-1)*ip y z := by
  have ev (t : Vec d) : (∑ a, ∑ b, P t s(a,b)*y a*z b) = ip t y * ip t z := by
    unfold ip
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [entryP]
    ring
  have hf := congrArg (fun A : Symm d => ∑ a, ∑ b, A s(a,b)*y a*z b) he
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc] at hf
  have hswap (a : Fin d) :
      (∑ b, ∑ i ∈ s, coeff q (x i) y * (P (x i) s(a,b) * (y a * z b))) =
      ∑ i ∈ s, ∑ b, coeff q (x i) y * (P (x i) s(a,b) * (y a * z b)) := sum_comm
  simp_rw [hswap] at hf
  rw [sum_comm (t := s) (f := fun a i => ∑ b, coeff q (x i) y *
    (P (x i) s(a,b) * (y a * z b)))] at hf
  simp_rw [← mul_sum] at hf
  simp_rw [mul_assoc] at ev
  simp_rw [ev,hy,one_mul] at hf
  simp_rw [mul_assoc]
  exact hf

lemma second_moment (s : Finset ι) (h : System x (1/q))
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y) :
    ∑ i ∈ s, coeff q (x i) y ^2 = (q^2-1)^2 := by
  have hs := first_moment s h hy he
  have ht := evaluate s hy he y
  rw [hy, mul_one] at ht
  have hsq (i : ι) : coeff q (x i) y ^2 =
      q^2*(coeff q (x i) y * ip (x i) y * ip (x i) y) - coeff q (x i) y := by
    unfold coeff
    ring
  simp_rw [hsq, sum_sub_distrib, ← mul_sum, ht, hs]
  ring

/- Cauchy--Schwarz for the scaled metric q²g on symmetric matrices. -/
def gq (q : ℝ) (A B : Symm d) := q^2 * frob A B - tr A*tr B

lemma gpos (hd : (d : ℝ) ≤ q^2) (A : Symm d) : 0 ≤ gq q A A := by
  have hp : 0 ≤ frob A A := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _
  unfold gq
  nlinarith only [trace_sq_bound A, mul_le_mul_of_nonneg_right hd hp]

lemma gcs (hd : (d : ℝ) ≤ q^2) (A B : Symm d) (hb : 0 < gq q B B) :
    gq q A B ^ 2 ≤ gq q A A * gq q B B := by
  have h (a b : ℝ) : 0 ≤ a^2*gq q A A - 2*a*b*gq q A B + b^2*gq q B B := by
    have ht (X Y : Symm d) : tr (X-Y) = tr X - tr Y := by
      simp only [tr, Pi.sub_apply, sum_sub_distrib]
    have hf (X Y Z : Symm d) : frob (X-Y) Z = frob X Z - frob Y Z := by
      simp only [frob, Pi.sub_apply, sub_mul, sum_sub_distrib]
    have hv := gpos hd (a • A - b • B)
    unfold gq at hv ⊢
    rw [ht, hf, frob_comm (a • A), hf, frob_comm (b • B) (_-_), hf,
        frob_comm (b • B) (a • A), frob_smul, frob_comm A (a • A),
        frob_smul, frob_smul a A (b • B), frob_comm A (b • B),
        frob_smul, frob_comm B A, frob_smul, frob_comm B (b • B),
        frob_smul, tr_smul, tr_smul] at hv
    linarith only [hv]
  apply le_of_mul_le_mul_left _ hb
  linarith only [h (gq q B B) (gq q A B)]

lemma gsum (s : Finset ι) (A : ι → Symm d) (B : Symm d) :
    gq q (∑ i ∈ s, A i) B = ∑ i ∈ s, gq q (A i) B := by
  simp only [gq, fs, ts, sum_mul, mul_sum, sum_sub_distrib]

lemma gram_self (s : Finset ι) (hq : 11 ≤ q) (h : System x (1/q)) :
    gq q (∑ i ∈ s, P (x i)) (∑ i ∈ s, P (x i)) = (s.card : ℝ)*(q^2-1) := by
  classical
  have hq' : q ≠ 0 := by linarith
  have ht (i j : ι) : gq q (P (x i)) (P (x j)) = if i = j then q^2-1 else 0 := by
    rw [gq, trP, trP, h.unit, h.unit, h.entry]
    split <;> field_simp
  have hc (A B : Symm d) : gq q A B = gq q B A := by
    unfold gq
    rw [frob_comm, mul_comm (tr A)]
  rw [gsum]
  have hi (i : ι) (hi : i ∈ s) :
      gq q (P (x i)) (∑ j ∈ s, P (x j)) = q^2-1 := by
    rw [hc, gsum]
    simp_rw [ht]
    simp [hi]
  rw [sum_congr rfl hi, sum_const, nsmul_eq_mul]

lemma frame_bound (s : Finset ι) (hq : 11 ≤ q) (hd : (d : ℝ) ≤ q^2)
    (h : System x (1/q)) (z : Vec d) {w : ℝ} (hw : 0 < w) (hz : ip z z = 2*w) :
    (q^2*(∑ i ∈ s, ip (x i) z ^2) - (s.card : ℝ)*(2*w))^2 ≤
    ((s.card : ℝ)*(q^2-1))*((q^2-1)*(2*w)^2) := by
  have hb : 0 < q^2-1 := by nlinarith
  have he : gq q (P z) (P z) = (q^2-1)*(2*w)^2 := by
    rw [gq, frob_P, trP, hz]
    ring
  have hf := gcs hd (∑ i ∈ s, P (x i)) (P z) (by rw [he]; positivity)
  rw [gram_self s hq h, he, gsum] at hf
  simp only [gq, frob_P, trP, h.unit, hz, one_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, ← mul_sum] at hf
  exact hf

lemma fourth_identity (q a t : ℝ) :
    q^2*(q^2*(a-t)^4 - 4*(a-t)^2) =
    (q^2*a^2-1)*(q^2*a^2 - 4*q^2*a*t+3) +
    (q^2*t^2-1)*(6*q^2*a^2-4*q^2*a*t+q^2*t^2-3) := by ring

lemma fourth_sum (s : Finset ι) (hq : 11 ≤ q) (h : System x (1/q))
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (j : ι) (hj : j ∈ s) :
    q^2 * (∑ i ∈ s, ip (x i) (y-x j)^4) - 4 * (∑ i ∈ s, ip (x i) (y-x j)^2)
      = (q^2-1)*(6*(1-ip (x j) y)^2-4*(1-ip (x j) y)) := by
  classical
  have hq' : q ≠ 0 := by linarith
  have hh (i : ι) :
      q^2*(q^2*ip (x i) (y-x j)^4 - 4*ip (x i) (y-x j)^2) =
      (q^2*(coeff q (x i) y*ip (x i) y*ip (x i) y)
        -4*q^2*(coeff q (x i) y*ip (x i) y*ip (x i) (x j))
        +3*coeff q (x i) y) +
      (if i = j then (q^2-1)*(6*q^2*ip (x j) y^2-4*q^2*ip (x j) y+q^2-3)
       else 0) := by
    rw [ip_sub, fourth_identity, coeff]
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl, h.unit]
      ring
    · have hc : q^2*ip (x i) (x j)^2 = 1 := by
        rw [← sq_abs (ip (x i) (x j)), h.equi i j hij]
        field_simp
      rw [if_neg hij, hc, sub_self, zero_mul]
      ring
  have hsum := sum_congr (s₁ := s) rfl (fun i _ => hh i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', hj, if_true,
    evaluate s hy he, first_moment s h hy he, hy, ip_comm y (x j)] at hsum
  apply mul_left_cancel₀ (pow_ne_zero 2 hq')
  linarith only [hsum]

lemma coarse_window {k w T : ℝ} (hq : 11 ≤ q) (hw : 0 < w)
    (hk : k ≤ (q-1)*(q^2-1))
    (hf : (q^2*T - k*(2*w))^2 ≤ (k*(q^2-1))*((q^2-1)*(2*w)^2)) :
    4*T < 3*(q^2-1)*w := by
  have hq' : 0 < q := by linarith
  have hb : 0 < q^2-1 := by nlinarith
  have h1 : 33 ≤ 9*q^2-112*q+176 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ q-11) (by linarith : 0 ≤ 9*q-13)]
  have h2 : 0 < q*(9*q^2-112*q+176)-64 := by
    linarith only [mul_le_mul_of_nonneg_left h1 hq'.le,hq]
  have h3 : 64*k < (3*q^2-8*(q-1))^2 := by
    linarith only [mul_pos hq' h2,hk]
  have h4 : 0 < 3*q^2-8*(q-1) := by nlinarith
  by_contra! ht
  have he : (3*q^2-8*(q-1))*((q^2-1)*w) ≤ 4*(q^2*T-k*(2*w)) := by
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg q),
      mul_le_mul_of_nonneg_right hk hw.le]
  have h5 := (sq_le_sq₀ (mul_pos h4 (mul_pos hb hw)).le
    (le_trans (mul_pos h4 (mul_pos hb hw)).le he)).mpr he
  have h6 := mul_lt_mul_of_pos_right h3 (sq_pos_of_pos (mul_pos hb hw))
  linarith only [hf,h5,h6]

lemma fine_window (s : Finset ι) (t : ι → ℝ) {w : ℝ} (hq : 11 ≤ q)
    (hw : 0 < w) (hk : (s.card : ℝ) ≤ (q-1)*(q^2-1))
    (hc : 4*(∑ i ∈ s, t i ^2) < 3*(q^2-1)*w)
    (he : q^2*(∑ i ∈ s, t i ^4) - 4*(∑ i ∈ s, t i ^2) =
      (q^2-1)*(6*w^2-4*w)) : 1/3 < w := by
  have hb : 0 < q^2-1 := by nlinarith
  have hq' : 0 < q^2 := by nlinarith
  have hp : 0 ≤ ∑ i ∈ s, t i ^4 := sum_nonneg fun i _ => by positivity
  have hlow : 1/6 < w := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb hw).le
    linarith only [hc,he,mul_nonneg hq'.le hp]
  have hl (i : ι) : -4 ≤ q^2*(q^2*t i^4-4*t i^2) := by
    linarith only [sq_nonneg (q^2*t i^2-2)]
  have hu := sum_le_sum (s := s) (fun i _ => hl i)
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,he] at hu
  by_contra! h
  have hpoly : 6*w^2-4*w ≤ -1/2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 6*w-1) (by linarith : 0 ≤ 1-3*w)]
  have hsmall : 8*(q-1) < q^2 := by nlinarith
  linarith only [hk,hu,mul_lt_mul_of_pos_right hsmall hb,
    mul_le_mul_of_nonneg_left hpoly (mul_pos hq' hb).le]

lemma one_sided (s : Finset ι) (hq : 11 ≤ q) (hd : (d : ℝ) ≤ q^2)
    (h : System x (1/q)) {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (hk : (s.card : ℝ) ≤ (q-1)*(q^2-1)) (j : ι) (hj : j ∈ s)
    (hj' : ip (x j) y < 1) : ip (x j) y < 2/3 := by
  have hw := sub_pos.mpr hj'
  have hz : ip (y-x j) (y-x j) = 2*(1-ip (x j) y) := by
    rw [ip_sub,ip_comm _ y,ip_sub,ip_comm (y-x j) (x j),ip_sub,h.unit,hy,ip_comm y]
    ring
  have hc := coarse_window hq hw hk (frame_bound s hq hd h (y-x j) hw hz)
  have hfin := fine_window s (fun i => ip (x i) (y-x j)) hq hw hk hc
    (fourth_sum s hq h hy he j hj)
  linarith

theorem coeff_bound (s : Finset ι) (hq : 11 ≤ q) (hd : (d : ℝ) ≤ q^2)
    (h : System x (1/q)) {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (hk : (s.card : ℝ) ≤ (q-1)*(q^2-1)) (j : ι) (hj : j ∈ s)
    (hj' : |ip (x j) y| < 1) :
    -1 ≤ coeff q (x j) y ∧ 9*coeff q (x j) y ≤ 4*(q^2-1) := by
  have hn : ip (-y) (-y) = 1 := by rw [ip_neg, ip_comm, ip_neg, hy]; ring
  have hen : ∑ i ∈ s, coeff q (x i) (-y) • P (x i) = (q^2-1) • P (-y) := by
    have hnP : P (-y) = P y := by
      funext u
      induction u using Sym2.inductionOn with
      | _ a b => simp [entryP]
    have hnc (z : Vec d) : coeff q z (-y) = coeff q z y := by
      rw [coeff,coeff,ip_neg,neg_sq]
    simp_rw [hnc,hnP,he]
  have hu := one_sided s hq hd h hy he hk j hj ((abs_lt.mp hj').2)
  have hl := one_sided s hq hd h hn hen hk j hj
    (by rw [ip_neg]; linarith [(abs_lt.mp hj').1])
  rw [ip_neg] at hl
  have hh : ip (x j) y ^2 ≤ 4/9 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2/3-ip (x j) y)
                          (by linarith : 0 ≤ 2/3+ip (x j) y)]
  unfold coeff
  constructor
  · linarith only [mul_nonneg (sq_nonneg q) (sq_nonneg (ip (x j) y))]
  · linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg q)]

lemma gram_bound (s : Finset ι) (hq : 11 ≤ q) (h : System x (1/q))
    (z : ι → ℝ) {y : Vec d} (hy : ip y y = 1) :
    q*(∑ i ∈ s, z i*ip (x i) y)^2 ≤
      (∑ i ∈ s, |z i|)^2 + (q-1)*(∑ i ∈ s, z i^2) := by
  classical
  let v := ∑ i ∈ s, z i • x i
  have hq' : 0 < q := by linarith
  have hv (t : Vec d) : ip v t = ∑ i ∈ s, z i*ip (x i) t := by
    unfold v ip
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc, mul_sum]
    exact sum_comm
  have hcs : ip v y ^2 ≤ ip v v := by
    have ht := sum_mul_sq_le_sq_mul_sq univ v y
    simp only [ip, sq] at ht hy ⊢
    rw [hy,mul_one] at ht
    exact ht
  have hentry (i j : ι) :
      q*(z i*(z j*ip (x j) (x i))) ≤
      |z i| *|z j| + (if j=i then (q-1)*z i^2 else 0) := by
    by_cases hij : j=i
    · subst j
      rw [if_pos rfl, h.unit, ← sq, sq_abs]
      exact le_of_eq (by ring)
    rw [if_neg hij,add_zero]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos hq', abs_mul, abs_mul, h.equi j i hij]
    exact le_of_eq (by field_simp)
  have h2 (i : ι) (hi : i ∈ s) :
      q*(z i*ip (x i) v) ≤
        |z i| *(∑ j ∈ s, |z j|)+(q-1)*z i^2 := by
    have hsum := sum_le_sum (s := s) (fun j _ => hentry i j)
    rw [ip_comm, hv, mul_sum,mul_sum]
    simpa only [sum_add_distrib, ← mul_sum, sum_ite_eq',hi,if_true] using hsum
  rw [← hv]
  refine (mul_le_mul_of_nonneg_left hcs hq'.le).trans ?_
  rw [hv, mul_sum]
  have hsum := sum_le_sum h2
  rw [sum_add_distrib, ← sum_mul, ← mul_sum s _ (q-1), ← sq] at hsum
  exact hsum

lemma weighted_cs (s : Finset ι) (u a : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < H q-u i) :
    (∑ i ∈ s, |max (u i) 0 * a i|)^2 ≤
      (∑ i ∈ s, weight q (u i)) * (∑ i ∈ s, (max (u i) 0)*(H q-u i)*a i^2) := by
  let f (i : ι) := Real.sqrt (weight q (u i))
  let g (i : ι) := Real.sqrt ((max (u i) 0)*(H q-u i)) * |a i|
  have hf (i : ι) (hi : i ∈ s) : f i^2 = weight q (u i) :=
    Real.sq_sqrt (div_nonneg (le_max_right _ _) (hd i hi).le)
  have hg (i : ι) (hi : i ∈ s) : g i^2 = (max (u i) 0)*(H q-u i)*a i^2 := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_max_right _ _) (hd i hi).le), sq_abs]
  have hfg (i : ι) (hi : i ∈ s) : f i * g i = |max (u i) 0 * a i| := by
    have hp : 0 ≤ max (u i) 0 := le_max_right _ _
    have hv := hd i hi
    unfold f g weight
    rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hp hv.le),
      show max (u i) 0/(H q-u i)*(max (u i) 0*(H q-u i))=(max (u i) 0)^2 by
        field_simp; ring,
      Real.sqrt_sq hp, abs_mul, abs_of_nonneg hp]
  have hc := sum_mul_sq_le_sq_mul_sq s f g
  rw [sum_congr rfl hfg, sum_congr rfl hf, sum_congr rfl hg] at hc
  exact hc

theorem perron (s : Finset ι) (hq : 11 ≤ q) (h : System x (1/q))
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (hu : ∀ i ∈ s, 9*coeff q (x i) y ≤ 4*(q^2-1)) :
    q-1 ≤ ∑ i ∈ s, weight q (coeff q (x i) y) := by
  let u (i : ι) := coeff q (x i) y
  let a (i : ι) := ip (x i) y
  let z (i : ι) := max (u i) 0 * a i
  let S := ∑ i ∈ s, z i*a i
  let W := ∑ i ∈ s, max (u i) 0*(H q-u i)*a i^2
  have hq' : 0 < q := by linarith
  have hs : q^2-1 ≤ S := by
    have ht := evaluate s hy he y
    rw [hy,mul_one] at ht
    rw [← ht]
    apply sum_le_sum
    intro i _
    unfold z a u
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_self_nonneg _)
  have hs' : 0 < S := by nlinarith
  have hd (i : ι) (hi : i ∈ s) : 0 < H q-u i := denominator hq (hu i hi)
  have hw : 0 < W := by
    have hw' : (1:ℝ)*S ≤ W := by
      unfold S W
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hden : 1 ≤ H q-u i := by
        unfold H u
        nlinarith [hu i hi]
      have hn := mul_le_mul_of_nonneg_right hden
        (mul_nonneg (le_max_right (u i) 0) (sq_nonneg (a i)))
      unfold z
      linarith only [hn]
    linarith
  have hi (i : ι) : max (u i) 0*(H q-u i)*a i^2 = H q*(z i*a i)-z i^2 := by
    unfold z
    rcases le_total (u i) 0 with hp | hp
    · rw [max_eq_right hp]; ring
    · rw [max_eq_left hp]; ring
  have hwid : W = H q*S-∑ i ∈ s, z i^2 := by
    unfold W S
    simp_rw [hi,sum_sub_distrib,← mul_sum]
  have hg : q*S^2 ≤ (∑ i ∈ s, |z i|)^2+(q-1)*(∑ i ∈ s, z i^2) := gram_bound s hq h z hy
  have hlow : (q-1)*W ≤ (∑ i ∈ s, |z i|)^2 := by
    rw [hwid, H]
    linarith only [hg, mul_le_mul_of_nonneg_left hs (mul_pos hq' hs').le]
  apply le_of_mul_le_mul_right _ hw
  exact hlow.trans (weighted_cs s u a hd)

def toward (y t : Vec d) := if ip t y < 0 then -t else t

lemma toward_ip (t y : Vec d) : ip (toward y t) y = |ip t y| := by
  unfold toward
  split
  · rename_i h
    rw [ip_comm, ip_neg, ip_comm y, abs_of_neg h]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]

lemma toward_P (t y : Vec d) : P (toward y t) = P t := by
  unfold toward
  split
  · funext u
    induction u using Sym2.inductionOn with
    | _ a b => simp [entryP]
  · rfl

lemma forward_coeff (t y : Vec d) : coeff q (toward y t) y = coeff q t y := by
  rw [coeff, toward_ip, sq_abs, coeff]

lemma toward_system (y : Vec d) (h : System x (1/q)) :
    System (fun i => toward y (x i)) (1/q) := by
  refine ⟨h.angle, ?_, ?_⟩
  · intro i
    rw [← trP,toward_P,trP,h.unit]
  · intro i j hij
    rw [← h.equi i j hij]
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs,← frob_P,← frob_P,toward_P,toward_P]

def bright (s : Finset ι) (q : ℝ) (x : ι → Vec d) (y : Vec d) :=
  s.filter (fun i => 0 < coeff q (x i) y)

lemma bright_cases {s : Finset ι} (hq : 11 ≤ q) {y : Vec d}
    (hc : ∀ i ∈ s, coeff q (x i) y = -1 ∨ coeff q (x i) y = q) (i : ι)
    (hi : i ∈ s) :
    (i ∈ bright s q x y → coeff q (x i) y = q ∧ |ip (x i) y| = Real.sqrt (q+1)/q) ∧
    (i ∉ bright s q x y → ip (x i) y = 0) := by
  have hq' : 0 < q := by linarith
  constructor
  · intro hp
    have he : coeff q (x i) y = q := (hc i hi).resolve_left
      (by linarith [(mem_filter.mp hp).2])
    refine ⟨he, ?_⟩
    apply (sq_eq_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt (q+1)/q)).mp
    rw [sq_abs,div_pow,Real.sq_sqrt (by linarith : 0 ≤ q+1)]
    apply (eq_div_iff (pow_ne_zero 2 hq'.ne')).mpr
    unfold coeff at he
    linarith
  · intro hn
    have he : coeff q (x i) y = -1 :=
      (hc i hi).resolve_right (fun hh => hn (mem_filter.mpr ⟨hi,hh.symm ▸ hq'⟩))
    unfold coeff at he
    have hz : q^2*ip (x i) y^2=0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hq'.ne'))

lemma evaluated_sum (s : Finset ι) (hq : 11 ≤ q)
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (hc : ∀ i ∈ s, coeff q (x i) y = -1 ∨ coeff q (x i) y = q) (z : Vec d) :
    Real.sqrt (q+1)*(∑ i ∈ bright s q x y, ip (toward y (x i)) z) =
      (q^2-1)*ip y z := by
  have he' : ∑ i ∈ s, coeff q (toward y (x i)) y • P (toward y (x i)) =
      (q^2-1) • P y := by simp_rw [forward_coeff,toward_P,he]
  have hq' : 0 < q := by linarith
  rw [← evaluate s (x := fun i => toward y (x i)) hy he' z,mul_sum]
  unfold bright
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [forward_coeff,toward_ip]
  by_cases hpos : 0 < coeff q (x i) y
  · have hh := (bright_cases hq hc i hi).1 (mem_filter.mpr ⟨hi,hpos⟩)
    rw [if_pos hpos,hh.1,hh.2]
    field_simp
  · have hh := (bright_cases hq hc i hi).2 (fun hx => hpos (mem_filter.mp hx).2)
    rw [if_neg hpos,hh,abs_zero,mul_zero,zero_mul]

lemma oriented_sum (s : Finset ι) (hq : 11 ≤ q)
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (hc : ∀ i ∈ s, coeff q (x i) y = -1 ∨ coeff q (x i) y = q) :
    ∃ r : ℝ, 0 < r ∧ ∑ i ∈ bright s q x y, toward y (x i) = r • y := by
  have hp : 0 < Real.sqrt (q+1) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨(q^2-1)/Real.sqrt (q+1), div_pos (by nlinarith) hp, ?_⟩
  funext a
  let e : Vec d := fun b => if b=a then 1 else 0
  have heval (t : Vec d) : ip t e = t a := by simp [ip,e]
  have hs := evaluated_sum s hq hy he hc e
  simp_rw [heval] at hs
  rw [sum_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (eq_div_iff hp.ne').mpr (by linarith only [hs])

lemma oriented_pairs (s : Finset ι) (hq : 11 ≤ q) (h : System x (1/q))
    {y : Vec d} (hy : ip y y = 1)
    (he : ∑ i ∈ s, coeff q (x i) y • P (x i) = (q^2-1) • P y)
    (hc : ∀ i ∈ s, coeff q (x i) y = -1 ∨ coeff q (x i) y = q)
    (hp : ((bright s q x y).card : ℝ) = q*(q-1)) :
    ∀ i ∈ bright s q x y, ∀ j ∈ bright s q x y, i ≠ j →
      ip (toward y (x i)) (toward y (x j)) = 1/q := by
  classical
  intro i hi j hj hij
  have hq' : 0 < q := by linarith
  have hr : 0 < Real.sqrt (q+1) := Real.sqrt_pos.mpr (by linarith)
  have hh := (bright_cases hq hc j (mem_filter.mp hj).1).1 hj
  have hs := evaluated_sum s hq hy he hc (toward y (x j))
  rw [ip_comm y,toward_ip,hh.2] at hs
  have ha := toward_system y h
  have hl (k : ι) (_ : k ∈ bright s q x y) :
      ip (toward y (x k)) (toward y (x j)) ≤
      (if k=j then 1-1/q else 0)+1/q := by
    by_cases hkj : k=j
    · subst k
      rw [if_pos rfl,ha.unit]
      linarith
    · rw [if_neg hkj, zero_add, ← ha.equi k j hkj]
      exact le_abs_self _
  have heq :
      ∑ k ∈ bright s q x y, ip (toward y (x k)) (toward y (x j)) =
      ∑ k ∈ bright s q x y, ((if k=j then 1-1/q else 0)+1/q) := by
    rw [sum_add_distrib,sum_ite_eq',if_pos hj,sum_const,nsmul_eq_mul,hp]
    apply mul_left_cancel₀ hr.ne'
    rw [hs]
    field_simp
    ring
  have heach := (sum_eq_sum_iff_of_le hl).mp heq i hi
  rwa [if_neg hij,zero_add] at heach

def equality_case (s : Finset ι) (q : ℝ) (x : ι → Vec d) (y : Vec d) : Prop :=
  ∃ T : Finset ι, T ⊆ s ∧ (T.card : ℝ) = q*(q-1) ∧
    (∀ i ∈ T, |ip (x i) y| = Real.sqrt (q+1)/q) ∧
    (∀ i ∈ s, i ∉ T → ip (x i) y = 0) ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ip (toward y (x i)) (toward y (x j)) = 1/q) ∧
    (∃ r : ℝ, 0 < r ∧ ∑ i ∈ T, toward y (x i) = r • y)

theorem uniqueness [Fintype ι] (hq : 11 ≤ q) (hd : (d : ℝ) ≤ q^2)
    (h : System x (1/q)) {y : Vec d} (hy : ip y y = 1)
    (hnew : ∀ i, |ip (x i) y| < 1)
    (hspan : P y ∈ Submodule.span ℝ (Set.range (fun i => P (x i)))) :
    (q-1)*(q^2-1) ≤ ((exceptional q x y).card : ℝ) ∧
    (((exceptional q x y).card : ℝ) = (q-1)*(q^2-1) →
      equality_case (exceptional q x y) q x y) := by
  let s := exceptional q x y
  have he := expand hq h hy hspan
  rcases lt_or_ge ((q-1)*(q^2-1)) (s.card : ℝ) with hk | hk
  · exact ⟨hk.le, fun ht => (hk.ne ht.symm).elim⟩
  have hu := fun (i : ι) (hi : i ∈ s) =>
    coeff_bound s hq hd h hy he hk i hi (hnew i)
  have hP := perron s hq h hy he (fun i hi => (hu i hi).2)
  have hr := support s (fun i => coeff q (x i) y) hq hu
    (first_moment s h hy he) (second_moment s h hy he) hP
  refine ⟨hr.1, fun ht => ?_⟩
  obtain ⟨hc,hp⟩ := hr.2 ht
  refine ⟨bright s q x y, filter_subset _ _, hp, ?_, ?_,
    oriented_pairs s hq h hy he hc hp, oriented_sum s hq hy he hc⟩
  · exact fun i hi => ((bright_cases hq hc i (mem_filter.mp hi).1).1 hi).2
  · exact fun i hi => (bright_cases hq hc i hi).2

end Gerzon.Uniqueness
