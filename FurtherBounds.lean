import Bounds
import Geometry
import Mathlib.Tactic.Push
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Overlap
import Mathlib.Data.Rat.Lemmas
import HoleScalar


/-! Angle localization on the critical interval, from actual unit
representatives. The two external inputs are explicit parameters. -/
namespace Gerzon.Interval
open Gerzon.Bounds Gerzon.Geometry
variable {ι : Type} [Fintype ι] {m p q : ℕ} {α : ℝ} {x : ι → Vec m}

/-- Neumann's odd reciprocal lemma only for the given system. -/
def Neumann (x : ι → Vec m) : Prop :=
  ∀ t : ℝ, System x t → 2*m < Fintype.card ι →
    ∃ p : ℕ, 3 ≤ p ∧ p%2=1 ∧ t=1/(p:ℝ)

/-- The cited Balla bound only for the given system. -/
def Balla (x : ι → Vec m) : Prop :=
  ∀ p : ℕ, 3 ≤ p → p%2=1 → System x (1/(p:ℝ)) →
    Fintype.card ι ≤ max (D p) (2*m)

lemma relative_numeric (hp : 3 ≤ p) (h : System x (1/(p:ℝ))) :
    relative (Fintype.card ι) m p := by
  intro hm
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hl : (m:ℝ) < (p:ℝ)*(p:ℝ) := by exact_mod_cast hm
  have h₁ : (m:ℝ)*(1/(p:ℝ))^2 < 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (sq_pos_of_pos hp0)]
    nlinarith
  have ht := (le_div_iff₀ (sub_pos.mpr h₁)).mp (h.relative h₁)
  have hs : (Fintype.card ι : ℝ)*((p:ℝ)*(p:ℝ)-m) ≤
      (m:ℝ)*((p:ℝ)*(p:ℝ)-1) := by
    field_simp at ht
    have hr := (div_le_div_iff_of_pos_right (sq_pos_of_pos hp0)).mp ht
    linarith only [hr]
  apply (Nat.cast_le (α := ℝ)).mp
  have hp1 : 1 ≤ p*p := by omega
  simpa only [Nat.cast_mul,Nat.cast_sub hm.le,Nat.cast_sub hp1,Nat.cast_one] using hs

theorem localize {b N : ℕ}
    (hN : Neumann x) (hB : Balla x) (h : System x α)
    (hdata : interval_data q b N) (hm : m ≤ b)
    (hn : N ≤ Fintype.card ι) (hq : q%2=1) :
    α=1/(q:ℝ) ∧ Fintype.card ι ≤ D q := by
  have hn2 : 2*m<Fintype.card ι := by
    have := hdata.1
    omega
  obtain ⟨p,hp,ho,rfl⟩ := hN _ h hn2
  have hb : balla (Fintype.card ι) m p := le_max_iff.mp (hB p hp ho h)
  obtain ⟨he,hu⟩ := interval_localization hdata hm hn ho hq hb (relative_numeric hp h)
  exact ⟨by rw [he],hu⟩

theorem large (hN : Neumann x) (hB : Balla x) (h : System x α)
    (hq : 19 ≤ q) (ho : q%2=1) (hm : m ≤ Gerzon.Bounds.R q)
    (hn : D q-Gerzon.Bounds.L q ≤ Fintype.card ι) :
    α=1/(q:ℝ) ∧ Fintype.card ι ≤ D q :=
  localize hN hB h (interval_data_large hq) hm hn ho

theorem small (hN : Neumann x) (hB : Balla x) (h : System x α)
    (hm : (q=7 ∧ m ≤ 75) ∨ (q=9 ∧ m ≤ 116) ∨ (q=13 ∧ m ≤ 221))
    (hn : D q-1 ≤ Fintype.card ι) :
    α=1/(q:ℝ) ∧ Fintype.card ι ≤ D q := by
  rcases hm with ⟨rfl,hm⟩ | ⟨rfl,hm⟩ | ⟨rfl,hm⟩
  · exact localize hN hB h interval_data_small.1 hm hn (by decide)
  · exact localize hN hB h interval_data_small.2.1 hm hn (by decide)
  · exact localize hN hB h interval_data_small.2.2 hm hn (by decide)
end Gerzon.Interval


/-! §8. Quantitative scalar estimates for the first part of the proof
of span rigidity. All constants below are explicit. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset

structure Parameters (q k m b n a B : ℝ) : Prop where
  lower : 100 ≤ q
  k0 : 0 ≤ k
  k1 : k ≤ q^2
  hm : m=q^2-2
  hb : b=q^2-1
  hn : n=m*b/2-k
  ha : a=q*b/2
  hB : B=n+b

variable {q k m b n a B μ ℓ : ℝ}

lemma Parameters.sizes (h : Parameters q k m b n a B) :
    0 < q ∧ 0 < m ∧ 0 < b ∧ 0 < a ∧ 0 < n ∧ 0 < B ∧
    q^4/4 ≤ n ∧ n ≤ q^4/2 ∧ n ≤ B ∧ B ≤ 2*n ∧
    q^3/4 ≤ a ∧ a ≤ q^3/2 ∧ B=q*a-k := by
  have hq := h.lower
  have hs : 10000 ≤ q^2 := by nlinarith
  have hq' : 0 < q := by linarith
  have hm := h.hm
  have hb := h.hb
  have hb' : 0 < b := by linarith
  have ha' : 0 < a := by rw [h.ha]; positivity
  have hn : n = (q^4-3*q^2+2)/2-k := by rw [h.hn,h.hm,h.hb]; ring
  have hl : 10000*q^2 ≤ q^4 := by linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg q)]
  have hn' : 0 < n := by linarith only [h.k1,hl,hs,hn]
  have hB' : 0 < B := by rw [h.hB]; positivity
  have ha : a=(q^3-q)/2 := by rw [h.ha,h.hb]; ring
  have hq3 : 10000*q ≤ q^3 := by linarith only [mul_le_mul_of_nonneg_right hs hq'.le]
  refine ⟨hq',by linarith,hb',ha',hn',hB',?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hs,hl,hn,h.k1]
  · linarith only [hs,hn,h.k0]
  · linarith only [h.hB,hb']
  · linarith only [h.hB,hb,hn,h.k1,hs,hl]
  · linarith only [ha,hq3,hq']
  · linarith only [ha,hq']
  · rw [h.hB,h.hn,h.hm,h.ha]
    ring

lemma Parameters.scale (h : Parameters q k m b n a B) :
    q^8/16 ≤ n*B ∧ 546*a^2 ≤ n*B := by
  obtain ⟨hq,_,_,ha,hn,_,hl,_,hnB,_,_,ha₁,_⟩ := h.sizes
  have hm : q^8/16 ≤ n*B := by
    linarith only [mul_le_mul hl (hl.trans hnB) (by positivity) hn.le]
  have h1 : a^2 ≤ q^6/4 := by
    linarith only [(sq_le_sq₀ ha.le (by positivity : 0 ≤ q^3/2)).mpr ha₁]
  have hs : 10000 ≤ q^2 := by nlinarith [h.lower]
  have h2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ q^6 by positivity)
  exact ⟨hm,by linarith only [h1,h2,hm,show 0 ≤ q^6 by positivity]⟩

lemma Parameters.coarse (h : Parameters q k m b n a B) (hμ : 0 ≤ μ)
    (hs : μ^2 ≤ n*B) (hc : (n*q-μ)^2 ≤ 2*q^2*(n*B-μ^2))
    (hp : (n+b/2)*B*μ ≤ n*B*a+μ^3) : μ ≤ 16*a := by
  obtain ⟨hq,_,hb,ha,hn,hB,_,_,hnB,hB₂,_,_,_⟩ := h.sizes
  have hu : μ ≤ B :=
    (sq_le_sq₀ hμ hB.le).mp (by linarith only [hs,mul_le_mul_of_nonneg_right hnB hB.le])
  have hhalf : n*q/2 ≤ n*q-μ := by
    linarith only [hu,hB₂,mul_le_mul_of_nonneg_left h.lower hn.le,hn]
  have hnon : 0 ≤ n*q/2 := by positivity
  have hh := ((sq_le_sq₀ hnon (hnon.trans hhalf)).mpr hhalf).trans hc
  have hg : n*B ≤ 16*(n*B-μ^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [hh,mul_le_mul_of_nonneg_left hB₂
      (show 0 ≤ q^2*n by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos hn hB)
  linarith only [mul_le_mul_of_nonneg_right hg hμ,hp,show 0 ≤ b*B*μ by positivity]

theorem Parameters.eigen_upper (h : Parameters q k m b n a B) (hμ : 0 ≤ μ)
    (hs : μ^2 ≤ n*B) (hc : (n*q-μ)^2 ≤ 2*q^2*(n*B-μ^2))
    (hp : (n+b/2)*B*μ ≤ n*B*a+μ^3) :
    μ ≤ a + a*b*k/(n*B) := by
  obtain ⟨hq,_,hb,ha,hn,hB,_,_,_,_,_,_,hrel⟩ := h.sizes
  have hk := h.k0
  have hnB := mul_pos hn hB
  rcases le_or_gt μ a with hsmall | hlarge
  · exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  have hu := h.coarse hμ hs hc hp
  have hs2 := (sq_le_sq₀ hμ (show 0 ≤ 16*a by positivity)).mpr hu
  have ht : n*B/2 ≤ n*B+b*B/2-(μ^2+μ*a+a^2) := by
    linarith only [hs2,mul_le_mul_of_nonneg_right hu ha.le,h.scale.2,mul_pos hb hB]
  have he : 2*a^2=b*B+b*k := by
    rw [hrel,h.ha]
    ring
  rw [← sub_le_iff_le_add',le_div_iff₀ hnB]
  linarith only [mul_le_mul_of_nonneg_right ht (sub_pos.mpr hlarge).le,
    hp,congrArg (fun z : ℝ => z*a) he]

theorem Parameters.ceiling (h : Parameters q k m b n a B)
    (hl : ℓ = a+a*b*k/(n*B)) :
    a ≤ ℓ ∧ ℓ ≤ a+8/q ∧ 0 ≤ q*ℓ-B ∧ q*ℓ-B ≤ q^2+8 := by
  obtain ⟨hq,_,hb,ha,hn,hB,_,_,_,_,_,hau,hrel⟩ := h.sizes
  have hk := h.k0
  have hlo : a ≤ ℓ := by rw [hl]; exact le_add_of_nonneg_right (by positivity)
  have hup : ℓ ≤ a+8/q := by
    rw [hl, add_le_add_iff_left,div_le_div_iff₀ (mul_pos hn hB) hq]
    have hbk := mul_le_mul (by linarith [h.hb] : b ≤ q^2) h.k1 hk (sq_nonneg q)
    have hmul := mul_le_mul hau hbk (mul_nonneg hb.le hk) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hmul hq.le,h.scale.1]
  have h8 : (8/q)*q=8 := div_mul_cancel₀ _ hq.ne'
  exact ⟨hlo,hup,by linarith only [hrel,hk,mul_le_mul_of_nonneg_left hlo hq.le],
    by linarith only [hrel,h.k1,h8,mul_le_mul_of_nonneg_left hup hq.le]⟩

lemma Parameters.mix_bound (h : Parameters q k m b n a B)
    (hl : ℓ=a+a*b*k/(n*B)) :
    n*(q*ℓ-B)/ℓ^2 ≤ 16 := by
  obtain ⟨hq,_,_,ha,hn,_,_,hu,_,_,hal,_,_⟩ := h.sizes
  obtain ⟨hlo,_,hz,hu'⟩ := h.ceiling hl
  have hsq : 8 ≤ q^2 := by nlinarith [h.lower]
  have hm := mul_le_mul hu (by linarith : q*ℓ-B ≤ 2*q^2) hz (by positivity)
  have hh := (sq_le_sq₀ (by positivity : 0 ≤ q^3/4) (ha.le.trans hlo)).mpr (hal.trans hlo)
  apply (div_le_iff₀ (sq_pos_of_pos (ha.trans_le hlo))).mpr
  linarith only [hm,hh]

lemma Parameters.squares_lower (h : Parameters q k m b n a B)
    (hl : ℓ=a+a*b*k/(n*B)) :
    2*n*q*ℓ ≤ m*ℓ^2+n*B := by
  obtain ⟨hq,hm,hb,_,_,_,_,_,_,_,_,_,_⟩ := h.sizes
  have hk := h.k0
  have hx := sub_nonneg.mpr (h.ceiling hl).1
  have hid : m*ℓ^2+n*B-2*n*q*ℓ =
      m*(ℓ-a)^2+2*q*k*(ℓ-a)+k*(b+k) := by
    rw [h.hB,h.hn,h.ha,h.hm,h.hb]
    ring
  apply sub_nonneg.mp
  rw [hid]
  positivity
end Gerzon.SpanBounds

noncomputable section
namespace Gerzon.SpanBounds
open Finset
variable {q k m b n a B ℓ : ℝ} {ι : Type} [Fintype ι]

def deficit (ℓ t : ℝ) := 1-t/ℓ

theorem Parameters.trace_deficits (h : Parameters q k m b n a B)
    (hl : ℓ=a+a*b*k/(n*B)) (f : ι → ℝ)
    (h0 : ∀ i,0 ≤ f i) (h1 : ∀ i,f i ≤ ℓ)
    (hs : ∑ i,f i=n*q) (ht : ∑ i,f i^2=n*B) :
    (∀ i,0 ≤ deficit ℓ (f i) ∧ deficit ℓ (f i) ≤ 1) ∧
    (∑ i,deficit ℓ (f i)*(1-deficit ℓ (f i))) ≤ 16 ∧
    (Fintype.card ι : ℝ)-m ≤ ∑ i,deficit ℓ (f i)^2 := by
  have ha := h.sizes.2.2.2.1
  have hp : 0 < ℓ := ha.trans_le (h.ceiling hl).1
  have hdiv (i : ι) : deficit ℓ (f i)*(1-deficit ℓ (f i)) =
      (ℓ*f i-f i^2)/ℓ^2 := by
    unfold deficit
    field_simp
    ring
  have hsq (i : ι) : deficit ℓ (f i)^2 =
      1-(2*ℓ*f i-f i^2)/ℓ^2 := by
    unfold deficit
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold deficit
    exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (h1 i)),
      sub_le_self _ (div_nonneg (h0 i) hp.le)⟩
  · simp_rw [hdiv,← sum_div,sum_sub_distrib,← mul_sum,hs,ht]
    rw [show ℓ*(n*q)-n*B=n*(q*ℓ-B) by ring]
    exact h.mix_bound hl
  · simp_rw [hsq,sum_sub_distrib,← sum_div,sum_sub_distrib,← mul_sum,hs,ht,
      sum_const,card_univ,nsmul_eq_mul,mul_one]
    have hx : (2*ℓ*(n*q)-n*B)/ℓ^2 ≤ m := by
      apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
      linarith only [h.squares_lower hl]
    linarith only [hx]

/-- Split at the m-th eigenvalue. The second bound is uniform in m.
Adding back the m-th direction gives 33 for the split at m−1. -/
theorem tail [DecidableEq ι] (s : ι → ℝ) (H T : Finset ι)
    (h0 : ∀ i,0 ≤ s i ∧ s i ≤ 1)
    (hpartition : Disjoint H T) (hunion : H ∪ T = univ)
    (horder : ∀ i ∈ H, ∀ j ∈ T, s i ≤ s j)
    (hmix : ∑ i,s i*(1-s i) ≤ 16)
    (hsq : (T.card : ℝ) ≤ ∑ i,s i^2) :
    (∑ i ∈ T,(1-s i)) ≤ (∑ i ∈ H,s i^2) ∧ (∑ i ∈ T,(1-s i)) ≤ 32 := by
  have hpart (f : ι → ℝ) : (∑ i ∈ H,f i)+(∑ i ∈ T,f i) = ∑ i,f i := by
    rw [← sum_union hpartition,hunion]
  have hfirst : (∑ i ∈ T,(1-s i)) ≤ ∑ i ∈ H,s i^2 := by
    have hu := sum_le_sum (s := T) (fun i _ =>
      (by nlinarith [(h0 i).1,(h0 i).2] : 1-s i ≤ 1-s i^2))
    rw [sum_sub_distrib (s := T) (f := fun _ => (1:ℝ)) (g := fun i => s i^2),
      sum_const,nsmul_eq_mul,mul_one] at hu
    linarith only [hu,hsq,hpart (fun i => s i^2)]
  have hpos (U : Finset ι) : 0 ≤ ∑ i ∈ U,s i*(1-s i) :=
    sum_nonneg fun i _ => mul_nonneg (h0 i).1 (sub_nonneg.mpr (h0 i).2)
  have hsum := hpart (fun i => s i*(1-s i))
  refine ⟨hfirst,?_⟩
  by_cases hsmall : ∀ i ∈ H,s i ≤ 1/2
  · have hh := sum_le_sum (s := H) (fun i hi =>
      (by nlinarith [(h0 i).1,hsmall i hi] : s i^2 ≤ s i*(1-s i)))
    linarith only [hfirst,hh,hpos T,hsum,hmix]
  push_neg at hsmall
  obtain ⟨i,hi,hbig⟩ := hsmall
  have hh := sum_le_sum (s := T) (fun j hj =>
    (by nlinarith [(h0 j).2,horder i hi j hj] : 1-s j ≤ 2*(s j*(1-s j))))
  rw [← mul_sum] at hh
  linarith only [hh,hpos H,hsum,hmix]

/-- Simultaneous choice in the fourth-moment argument, with no asymptotic notation. -/
theorem simultaneous_choice [Nonempty ι] (p f : ι → ℝ) (z C : ℝ)
    (hz : 0 < z) (hC : 0 < C)
    (hp : ∀ i,0 ≤ p i) (hf : ∀ i,0 ≤ f i)
    (hs : ∑ i,p i=z) (ht : ∑ i,f i ≤ (Fintype.card ι : ℝ)*C) :
    ∃ j, (Fintype.card ι : ℝ)*p j ≤ 4*z ∧ f j ≤ 4*C := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  by_contra! hbad
  have hlow (j : ι) : 4*z*C ≤ (Fintype.card ι : ℝ)*C*p j+z*f j := by
    by_cases hj : (Fintype.card ι : ℝ)*p j ≤ 4*z
    · linarith only [mul_lt_mul_of_pos_left (hbad j hj) hz,
        mul_nonneg (mul_pos hn hC).le (hp j)]
    · linarith only [mul_lt_mul_of_pos_right (lt_of_not_ge hj) hC,mul_nonneg hz.le (hf j)]
  have hh := sum_le_sum (s := univ) (fun j _ => hlow j)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,hs] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht hz.le,mul_pos (mul_pos hn hz) hC]

/-- Final trace contradiction. T majorizes the summed normalized errors
and M is the operator norm. Constants are uniform in the chosen system. -/
theorem trace_comparison {q b z r M T A C : ℝ} (hq : 1 ≤ q) (hb : b ≤ q^2)
    (hz : 0 < z) (hr : 3 ≤ r) (hrq : r ≤ q^2)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ht : (r-3)*q*z ≤ 2*b*(1+M)*T) (hb0 : 0 < b)
    (he : (M ≤ A*q ∧ T*q ≤ C*z) ∨
        (M*Real.sqrt r ≤ A*q^2 ∧ T*q^2 ≤ C*Real.sqrt r*z)) :
    r ≤ (2*(1+A)*C+3)*q := by
  have hq' : 0 < q := by linarith
  have hup : (1+M)*T ≤ (1+A)*C*z := by
    rcases he with ⟨hm,hu⟩ | ⟨hm,hu⟩
    · apply le_of_mul_le_mul_right _ hq'
      have h1 : 1+M ≤ (1+A)*q := by linarith
      linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1+M),
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hC hz.le)]
    · have hroot : Real.sqrt r ≤ q := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) hq'.le).mp
        rw [Real.sq_sqrt (by linarith : 0 ≤ r)]
        exact hrq
      have h1 : (1+M)*Real.sqrt r ≤ (1+A)*q^2 := by nlinarith
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq')
      linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1+M),
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hC hz.le)]
  have h1 := mul_le_mul_of_nonneg_left hup (show 0 ≤ 2*b by positivity)
  have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ (1+A)*C*z by positivity)
  have hu : r-3 ≤ 2*(1+A)*C*q := by
    apply le_of_mul_le_mul_right _ (mul_pos hq' hz)
    linarith only [h1,h2,ht]
  linarith only [hu,hq]

end Gerzon.SpanBounds

/-! Quantitative comparison of the number of exceptional eigenvalues
and consequences for the tail. -/
namespace Gerzon.SpanBounds
open Finset

theorem decay {s r A B C q : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hrq : r ≤ q^2)
    (hC : 0 ≤ C)
    (halt : q^2*s ≤ C ∨
      (0 ≤ A ∧ 0 ≤ B ∧ r ≤ A+B ∧ A*s^2 ≤ C ∧ B*s ≤ C)) :
    r*s^2 ≤ 2*C := by
  rcases halt with hsmall | ⟨_,_,hcount,h1,h2⟩
  · have he := mul_le_mul_of_nonneg_right hrq (sq_nonneg s)
    have hf := mul_le_mul_of_nonneg_right hsmall hs
    linarith only [he,hf,mul_le_mul_of_nonneg_left hu hC,hC]
  · linarith only [mul_le_mul_of_nonneg_right hcount (sq_nonneg s),h1,
      mul_le_mul_of_nonneg_right h2 hs,mul_le_mul_of_nonneg_left hu hC]

theorem tail_decay {ι : Type} (I : Finset ι) (t : ι → ℝ) {s z ℓ : ℝ}
    (hs : 0 ≤ s) (hu : s ≤ 1/2) (hl : 0 < ℓ)
    (h0 : ∀ i ∈ I, 0 ≤ t i ∧ t i ≤ s)
    (hmix : ∑ i ∈ I,t i*(1-t i) ≤ 16)
    (hz : z ≤ ℓ*(∑ i ∈ I,t i^2)) :
    z ≤ 32*s*ℓ := by
  have h1 := sum_le_sum (s := I) (fun i hi =>
    (by nlinarith [(h0 i hi).1,(h0 i hi).2] : t i ≤ 2*(t i*(1-t i))))
  rw [← mul_sum] at h1
  have h2 := sum_le_sum (s := I) (fun i hi =>
    (by rw [sq]; exact mul_le_mul_of_nonneg_right (h0 i hi).2 (h0 i hi).1 :
      t i^2 ≤ s*t i))
  rw [← mul_sum] at h2
  have h3 : (∑ i ∈ I,t i^2) ≤ 32*s := by
    linarith only [h2,mul_le_mul_of_nonneg_left (h1.trans
      (mul_le_mul_of_nonneg_left hmix (by norm_num : (0:ℝ)≤2))) hs]
  linarith only [hz,mul_le_mul_of_nonneg_left h3 hl.le]

theorem compression_scale {ι : Type} [Fintype ι] (p : ι → ℝ) {q k m b n a B ℓ z : ℝ}
    (h : Parameters q k m b n a B) (hl : ℓ=a+a*b*k/(n*B))
    (hz : 2*z ≤ ℓ) (h0 : ∀ i,0 ≤ p i)
    (h1 : ∀ i,(ℓ-z)*p i ≤ q*ℓ-B) (h2 : ∑ i,p i=z) :
    (∀ i,p i ≤ 16/q) ∧ ∑ i,p i^2 ≤ 16*z/q := by
  obtain ⟨hq,_,_,_,_,_,_,_,_,_,hal,_,_⟩ := h.sizes
  obtain ⟨ha,_,_,hup⟩ := h.ceiling hl
  have hs : 8 ≤ q^2 := by nlinarith [h.lower]
  have hbound (i : ι) : p i ≤ 16/q := by
    apply (le_div_iff₀ hq).mpr
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    have hw : q^3 ≤ 8*(ℓ-z) := by linarith only [hal,ha,hz]
    linarith only [mul_le_mul_of_nonneg_right hw (h0 i),h1 i,hup,hs]
  refine ⟨hbound,?_⟩
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hbound i) (h0 i))
  simp only [← sq,← mul_sum,h2] at hh
  rw [div_mul_eq_mul_div] at hh
  exact hh
end Gerzon.SpanBounds

/-! §9. Explicit finite version of the positive-density sieve. -/
namespace Gerzon.Sieve
open Finset

def bad (A X p : ℕ) := (range X).filter (fun j => p*p ∣ A*j+(A-1))

lemma spacing {A M i j : ℕ} (hA : 1 ≤ A) (hij : i<j)
    (hi : M ∣ A*i+(A-1)) (hj : M ∣ A*j+(A-1)) : i+M ≤ j := by
  have hh : M ∣ A*(j-i) := by
    rw [Nat.mul_sub,← Nat.add_sub_add_right _ (A-1) _]
    exact Nat.dvd_sub hj hi
  have h1 := Nat.dvd_trans hh (Nat.dvd_mul_right _ (i+1))
  have h2 := Nat.dvd_trans hi (Nat.dvd_mul_right _ (j-i))
  have he : A*(j-i)*(i+1) = (A*i+(A-1))*(j-i)+(j-i) := by
    calc
      _ = (A*i+(A-1+1))*(j-i) := by rw [Nat.sub_add_cancel hA]; ring
      _ = _ := by ring
  have hΔ := Nat.dvd_sub h1 h2
  rw [he,Nat.add_sub_cancel_left] at hΔ
  have := Nat.le_of_dvd (by omega : 0 < j-i) hΔ
  omega

lemma counting (S : Finset ℕ) {p N : ℕ}
    (hcap : ∀ j ∈ S, j+p ≤ N) (hgap : ∀ i ∈ S, ∀ j ∈ S, i<j → i+p ≤ j) :
    S.card*p ≤ N := by
  induction S using Finset.strongInductionOn generalizing N with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hn
    · simp [he]
    let r := S.max' hn
    have hr : r ∈ S := S.max'_mem hn
    have hm (i : ℕ) (hi : i ∈ S.erase r) : i+p ≤ r := by
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      exact hgap i hmem r hr (lt_of_le_of_ne (S.le_max' i hmem) hne)
    have hu := ih (S.erase r) (erase_ssubset hr) hm
      (fun i hi j hj => hgap i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
    rw [← card_erase_add_one hr,add_mul,one_mul]
    exact le_trans (Nat.add_le_add_right hu p) (hcap r hr)

lemma bad_count (A X p : ℕ) (hA : 1 ≤ A) (hp : 0 < p) :
    ((bad A X p).card : ℝ) ≤ (X:ℝ)/((p:ℝ)^2)+1 := by
  have hbound : (bad A X p).card*(p*p) ≤ X+p*p := by
    apply counting
    · exact fun j hj => Nat.add_le_add_right (mem_range.mp (mem_filter.mp hj).1).le _
    · exact fun _ hi _ hj hij => spacing hA hij (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hr : ((bad A X p).card : ℝ)*((p:ℝ)*(p:ℝ)) ≤ (X:ℝ)+(p:ℝ)*(p:ℝ) := by
    exact_mod_cast hbound
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)]
  linarith only [hr]

def removed (X : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => removed X i ∪ bad 6 X (i+5) ∪ bad 12 X (i+5)

lemma removed_count (X k : ℕ) :
    ((removed X k).card : ℝ) ≤ (X:ℝ)/2-2*X/((k:ℝ)+4)+2*k := by
  induction k with
  | zero =>
    simp only [removed,card_empty,Nat.cast_zero]
    linarith
  | succ k ih =>
    have hu : (removed X (k+1)).card ≤
        (removed X k).card+(bad 6 X (k+5)).card+(bad 12 X (k+5)).card :=
      le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)
    have hh : ((removed X (k+1)).card : ℝ) ≤
        ((removed X k).card:ℝ)+(bad 6 X (k+5)).card+(bad 12 X (k+5)).card := by
      exact_mod_cast hu
    have h6 := bad_count 6 X (k+5) (by decide) (by omega)
    have h12 := bad_count 12 X (k+5) (by decide) (by omega)
    have ht : (X:ℝ)/((k:ℝ)+5)^2 ≤ X/((k:ℝ)+4)-X/((k:ℝ)+5) := by
      have hk4 : 0 < (k:ℝ)+4 := by positivity
      have hk5 : 0 < (k:ℝ)+5 := by positivity
      rw [div_sub_div _ _ hk4.ne' hk5.ne', show (X:ℝ)*(k+5)-(k+4)*(X:ℝ)=X by ring]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg X) (mul_pos hk4 hk5)
        (by linarith only [hk5])
    push_cast at h6 h12 ⊢
    rw [show (k:ℝ)+1+4=(k:ℝ)+5 by ring]
    rw [show 2*(X:ℝ)/((k:ℝ)+4)=2*((X:ℝ)/((k:ℝ)+4)) by ring] at ih
    rw [show 2*(X:ℝ)/((k:ℝ)+5)=2*((X:ℝ)/((k:ℝ)+5)) by ring]
    linarith only [ih,hh,h6,h12,ht]

lemma removed_includes (X k p : ℕ) (hl : 5 ≤ p) (hu : p ≤ k+4) :
    bad 6 X p ∪ bad 12 X p ⊆ removed X k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro j hj
    rw [removed]
    by_cases hp : p=k+5
    · subst p
      rcases mem_union.mp hj with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_left _ (ih (by omega) hj))

def good (X : ℕ) := range X \ removed X (X/8)

theorem good_count (X : ℕ) : X ≤ 4*(good X).card := by
  have hh := removed_count X (X/8)
  have hu : (↑(X/8 : ℕ) : ℝ)*8 ≤ X := by
    exact_mod_cast (by omega : X/8*8 ≤ X)
  have hp : 0 ≤ 2*(X:ℝ)/((↑(X/8 : ℕ) : ℝ)+4) := by positivity
  have hbound : 4*((removed X (X/8)).card:ℝ) ≤ 3*X := by linarith only [hh,hu,hp]
  have hb : 4*(removed X (X/8)).card ≤ 3*X := by exact_mod_cast hbound
  have hc := card_le_card_sdiff_add_card (s := range X) (t := removed X (X/8))
  rw [card_range] at hc
  unfold good
  omega

theorem good_square {X j : ℕ} (hX : 1024 ≤ X) (hj : j ∈ good X)
    {p : ℕ} (hp : 5 ≤ p) :
    ¬p*p ∣ 6*j+5 ∧ ¬p*p ∣ 12*j+11 := by
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hj
  have hj' := mem_range.mp hl
  by_cases hs : p ≤ X/8+4
  · have hbad := removed_includes X (X/8) p hp hs
    refine ⟨fun h => hu (hbad (mem_union_left _ ?_)),
      fun h => hu (hbad (mem_union_right _ ?_))⟩
    · exact mem_filter.mpr ⟨hl,h⟩
    · exact mem_filter.mpr ⟨hl,h⟩
  have hbig : 12*X+11 < p*p := by
    have hp' : 128 ≤ p := by omega
    have := Nat.mul_le_mul_right p hp'
    omega
  exact ⟨fun h => by have := Nat.le_of_dvd (by omega : 0 < 6*j+5) h; omega,
    fun h => by have := Nat.le_of_dvd (by omega : 0 < 12*j+11) h; omega⟩

lemma square_divisor {p a b : ℕ} (hp : Nat.Prime p) (ha : ¬p ∣ a)
    (hd : p*p ∣ a*b) : p*p ∣ b := by
  have hb : p ∣ b := (hp.dvd_mul.mp (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)).resolve_left ha
  obtain ⟨c,hc⟩ := hb
  rw [hc,mul_left_comm a p c] at hd
  obtain ⟨r,hr⟩ := hd
  rw [mul_assoc p p r] at hr
  have ht : p ∣ a*c := ⟨r,Nat.mul_left_cancel hp.pos hr⟩
  obtain ⟨s,hs⟩ := (hp.dvd_mul.mp ht).resolve_left ha
  rw [hc,hs,← mul_assoc]
  exact dvd_mul_right _ _

/-- The arithmetic progression admitted by the sieve. -/
theorem progression {X j : ℕ} (hX : 1024 ≤ X) (hj : j ∈ good X) :
    let m := 12*j+10
    let q := 24*j+21
    q=2*m+1 ∧ m%8 ≠ 0 ∧ m%3=1 ∧
    ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬p*p ∣ m*(m+1) := by
  intro m q
  refine ⟨by unfold m q; omega,by unfold m; omega,by unfold m; omega,?_⟩
  intro p hp hpl hd
  have h2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have he : m*(m+1)=2*((6*j+5)*(12*j+11)) := by unfold m; ring
  rw [he] at hd
  have ht := square_divisor hp h2 hd
  have hl : 5 ≤ p := by
    by_contra! hh
    have hsmall : p=3 ∨ p=4 := by omega
    rcases hsmall with rfl | rfl
    · have hb := Nat.dvd_trans (Nat.dvd_mul_right _ _) ht
      rcases hp.dvd_mul.mp hb with h | h <;> omega
    · exact (by decide : ¬Nat.Prime 4) hp
  obtain ⟨h6,h12⟩ := good_square hX hj hl
  by_cases hA : p ∣ 6*j+5
  · have hB : ¬p ∣ 12*j+11 := by
      intro hB
      have hh := Nat.dvd_sub hB (Nat.dvd_trans hA (Nat.dvd_mul_right _ 2))
      rw [show 12*j+11-(6*j+5)*2=1 by omega] at hh
      exact hp.not_dvd_one hh
    rw [mul_comm (6*j+5)] at ht
    exact h6 (square_divisor hp hB ht)
  · exact h12 (square_divisor hp hA ht)

end Gerzon.Sieve


/-! Equality in the overlap bound. A block is the subset of unshared
indices incident with a given unshared line from the second system. -/
noncomputable section
open Finset Gerzon.Geometry
namespace Gerzon.Uniqueness
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {q : ℝ} {x : ι → Vec d} {z : κ → Vec d}

structure Difference (x : ι → Vec d) (z : κ → Vec d) (q : ℝ) (A : Finset ι) : Prop where
  size : (A.card:ℝ)=(q-1)*(q^2-1)
  mem : ∀ i,i ∈ A ↔ ∀ j,P (x i) ≠ P (z j)

variable {A : Finset ι} {C : Finset κ}
structure Profile (x : ι → Vec d) (q : ℝ) (A : Finset ι) (y : Vec d) : Prop where
  support : exceptional q x y=A
  pairs : ∀ i ∈ A,coeff q (x i) y= -1 ∨ coeff q (x i) y=q
  count : ((bright A q x y).card:ℝ)=q*(q-1)
  repr : ∑ i ∈ A,coeff q (x i) y • P (x i)=(q^2-1) • P y

theorem profile (hq : 11 ≤ q) (hd : (d:ℝ) ≤ q^2)
    (h : System x (1/q)) (g : System z (1/q))
    (hx : Fintype.card ι = (d+1).choose 2)
    (hA : Difference x z q A) (hC : Difference z x q C)
    (j : κ) (hj : j ∈ C) : Profile x q A (z j) := by
  classical
  have hy := g.unit j
  have hnew (i : ι) : |ip (x i) (z j)| < 1 :=
    different_line (h.unit i) hy (Ne.symm ((hC.mem j).mp hj i))
  have hspan : P (z j) ∈ Submodule.span ℝ (Set.range (fun i => P (x i))) := by
    rw [tight_span h hx]
    exact Submodule.mem_top
  have hh := (uniqueness hq hd h hy hnew hspan).1
  have hsub : exceptional q x (z j) ⊆ A := by
    intro i hi
    apply (hA.mem i).mpr
    intro l he
    have hl : l ≠ j := by intro hlj; subst l; exact (hC.mem j).mp hj i he.symm
    apply (mem_filter.mp hi).2
    rw [← g.equi l j hl]
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs,← frob_P,← frob_P,he]
  have heq := eq_of_subset_of_card_le hsub (Nat.cast_le (α := ℝ) |>.mp
    (hA.size.trans_le hh))
  have he := expand hq h hy hspan
  rw [heq] at he
  have hu := fun (i : ι) (hi : i ∈ A) =>
    coeff_bound A hq hd h hy he hA.size.le i hi (hnew i)
  have hP := perron A hq h hy he (fun i hi => (hu i hi).2)
  have hr := (Gerzon.Uniqueness.support A (fun i => coeff q (x i) (z j)) hq hu
    (first_moment A h hy he) (second_moment A h hy he) hP).2 hA.size
  exact ⟨heq,hr.1,hr.2,he⟩

lemma profile_dot {j l : κ} (hq : 11 ≤ q) (h : System x (1/q)) (g : System z (1/q))
    (hj : Profile x q A (z j)) (hne : j ≠ l) :
    ∑ i ∈ A,coeff q (x i) (z j)*coeff q (x i) (z l)=0 := by
  have he := congrArg (fun Y => frob Y (P (z l))) hj.repr
  simp only [fs,frob_smul,frob_P] at he
  have hq' : q ≠ 0 := by linarith
  have hh : q^2*ip (z j) (z l)^2=1 := by
    rw [← sq_abs (ip (z j) (z l)),g.equi j l hne]
    field_simp
  have hi (i : ι) : coeff q (x i) (z j)*coeff q (x i) (z l) =
      q^2*(coeff q (x i) (z j)*ip (x i) (z l)^2)-coeff q (x i) (z j) := by
    unfold coeff; ring
  simp_rw [hi,sum_sub_distrib,← mul_sum,he,first_moment A h (g.unit j) hj.repr]
  linarith only [congrArg (fun t : ℝ => (q^2-1)*t) hh]

lemma common_blocks {j l : κ} (hq : 11 ≤ q) (h : System x (1/q)) (g : System z (1/q))
    (hA : Difference x z q A)
    (hj : Profile x q A (z j)) (hl : Profile x q A (z l)) (hne : j ≠ l) :
    ((A.filter (fun i => 0 < coeff q (x i) (z j) ∧ 0 < coeff q (x i) (z l))).card:ℝ)=q-1 := by
  have hid (u v : ℝ) (hu : u= -1 ∨ u=q) (hv : v= -1 ∨ v=q) :
      u*v = (q+1)^2*(if 0<u ∧ 0<v then 1 else 0) -
        (q+1)*(if 0<u then 1 else 0) - (q+1)*(if 0<v then 1 else 0) + 1 := by
    have hq' : 0 < q := by linarith
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [hq',show ¬ (0:ℝ)< -1 by norm_num] <;> ring
  have hs := sum_congr (s₁ := A) rfl (fun i hi => hid _ _ (hj.pairs i hi) (hl.pairs i hi))
  rw [profile_dot hq h g hj hne] at hs
  have hcj := hj.count
  have hcl := hl.count
  unfold bright at hcj hcl
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,
    mul_one,hA.size,hcj,hcl] at hs
  have hq0 : 0 < q := by linarith
  apply mul_left_cancel₀ (show (q+1)^2 ≠ 0 by positivity)
  linarith only [hs]

omit [Fintype ι] in
lemma sum_integral (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i=1 ∨ f i= -1) : ∃ t : ℤ, ∑ i ∈ S,f i=t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨t,ht⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    rw [sum_insert hi,ht]
    rcases hf i (mem_insert_self i S) with he | he
    · exact ⟨1+t,by rw [he];push_cast <;> rfl⟩
    · exact ⟨-1+t,by rw [he];push_cast <;> rfl⟩

theorem square_at_equality {Q : ℕ} (hQ : 11 ≤ (Q:ℝ))
    (h : System x (1/(Q:ℝ))) {y : Vec d} (hy : ip y y = 1)
    (p : Profile x (Q:ℝ) A y) (r : ι) (hr : r ∉ A) :
    IsSquare (Q+1) := by
  let q := (Q:ℝ)
  have hq : 11 ≤ q := hQ
  have hq' : 0 < q := by linarith
  have hsign (t : ℝ) (ht : |t|=1/q) : q*t=1 ∨ q*t= -1 := by
    apply sq_eq_one_iff.mp
    rw [← sq_abs,abs_mul,abs_of_pos hq',ht]
    field_simp
  have h0 : |ip (x r) y|=1/q := by
    by_contra hn
    exact hr (by rw [← p.support]; exact mem_filter.mpr ⟨mem_univ _,hn⟩)
  have h1 (i : ι) (hi : i ∈ bright A q x y) : q*ip (toward y (x i)) (x r)=1 ∨
      q*ip (toward y (x i)) (x r)= -1 := by
    have hn : i ≠ r := fun he => hr (he ▸ (mem_filter.mp hi).1)
    apply hsign
    unfold toward
    split
    · rw [ip_comm,ip_neg,abs_neg,h.equi r i (Ne.symm hn)]
    · exact h.equi i r hn
  obtain ⟨t,ht⟩ := sum_integral (bright A q x y) _ h1
  rw [← mul_sum] at ht
  have hs : Real.sqrt (q+1)*(∑ i ∈ bright A q x y, ip (toward y (x i)) (x r)) =
      (q^2-1)*ip (x r) y := by
    rw [evaluated_sum A hq hy p.repr p.pairs,ip_comm y]
  have hh : Real.sqrt (q+1)*(t:ℝ) = (q^2-1)*(q*ip (x r) y) := by
    rw [← ht]
    linarith only [congrArg (fun a : ℝ => a*q) hs]
  have ht0 : (t:ℝ) ≠ 0 := by
    intro he
    rw [he,mul_zero] at hh
    rcases hsign _ h0 with h' | h' <;> rw [h'] at hh <;> nlinarith
  obtain ⟨u,hu⟩ : ∃ u : ℚ,(u:ℝ)=Real.sqrt (q+1) := by
    rcases hsign _ h0 with h' | h'
    · refine ⟨((Q:ℚ)^2-1)/t,?_⟩
      rw [h'] at hh
      push_cast
      apply (div_eq_iff ht0).mpr
      change q^2-1=_
      linarith only [hh]
    · refine ⟨-((Q:ℚ)^2-1)/t,?_⟩
      rw [h'] at hh
      push_cast
      apply (div_eq_iff ht0).mpr
      change -(q^2-1)=_
      linarith only [hh]
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨u,?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [hu,← sq, Real.sq_sqrt (by linarith : 0 ≤ q+1)]
end Gerzon.Uniqueness

/-! §8. Projection estimates applied to the unnormalized Gram matrix of
the given family. The spectrum is indexed by all columns. Zero eigenvalues
have deficit one and contribute nothing to the mixed or tail sum. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {d : ℕ} {ι : Type} [Fintype ι] {q k M β N α T μ : ℝ} {v : ι → Vec d}

structure Frame (q k M β N α T : ℝ) (v : ι → Vec d) : Prop
    extends Parameters q k M β N α T where
  size : (Fintype.card ι : ℝ) = N
  norm : ∀ i, ip (v i) (v i) = q
  angle : ∀ i j, i ≠ j → ip (v i) (v j)^2 = 1

lemma Frame.pair [DecidableEq ι] (h : Frame q k M β N α T v) (i j : ι) :
    ip (v i) (v j)^2 = (if i=j then β else 0)+1 := by
  by_cases hij : i=j
  · subst j
    rw [h.norm,if_pos rfl,h.hb]
    ring
  · rw [h.angle i j hij, if_neg hij,zero_add]

lemma Frame.expand (h : Frame q k M β N α T v) (t : ι → ℝ) (j : ι) :
    frob (∑ i, t i • P (v i)) (P (v j)) = β*t j + ∑ i, t i := by
  classical
  rw [frob_sum]
  simp only [frob_smul,frob_P,h.pair,mul_add,mul_ite,mul_zero,mul_one,
    sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [mul_comm]

theorem Frame.bessel (h : Frame q k M β N α T v) (W : Symm d) :
    T*(∑ i, frob (P (v i)) W ^2) ≤
      T*β*frob W W + (∑ i, frob (P (v i)) W)^2 := by
  obtain ⟨_,_,hb,_,_,hB,_⟩ := h.toParameters.sizes
  let r (i : ι) := frob (P (v i)) W
  let m := (∑ i, r i) / T
  let t (i : ι) := r i-m
  let A := ∑ i, t i • P (v i)
  have hm : m*T = ∑ i, r i := div_mul_cancel₀ _ hB.ne'
  have ht : ∑ i, t i = β*m := by
    unfold t
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,h.size,← hm,h.hB]
    ring
  have hr (i : ι) : frob (P (v i)) A = β*r i := by
    rw [frob_comm, h.expand, ht]
    unfold t
    ring
  have ha : frob A A = β*frob A W := by
    change frob (∑ i, t i • P (v i)) A = β*frob (∑ i, t i • P (v i)) W
    rw [frob_sum, frob_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [frob_smul, frob_smul,hr]
    unfold r
    ring
  have hsum : frob A W = (∑ i, r i^2) - m*(∑ i, r i) := by
    unfold A
    rw [frob_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [frob_smul]
    unfold t r
    ring
  have hc := mul_le_mul_of_nonneg_left (frob_comp A W (β) ha hb) hB.le
  rw [hsum] at hc
  change T*(∑ i, r i^2) ≤ T*β*frob W W + (∑ i, r i)^2
  linarith only [hc, congrArg (fun t : ℝ => t*(∑ i,r i)) hm]

lemma Frame.project_one (h : Frame q k M β N α T v) (a : ι → ℝ) (ha : ∑ i, a i^2=1)
    (he : G v *ᵥ a = μ • a) (j : ι) :
    T*(β*(μ^2*a j^2) + μ^2) ≤
      T*β*((q*μ+μ^2*a j^2)/2)+(μ^2*a j)^2 := by
  classical
  let w := ∑ i,a i • v i
  have hr (i : ι) : frob (P (v i)) (mix (v j) w) = ip (v i) (v j)*(μ*a i) := by
    rw [mix_ip,eigen_ip a he]
  have ht : ∑ i, frob (P (v i)) (mix (v j) w) = μ^2*a j := by
    have he' := congrFun he j
    simp only [mulVec,dotProduct,entry,Pi.smul_apply,smul_eq_mul] at he'
    rw [sq,mul_assoc,← he',mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hr,symm]
    ring
  have hs : ∑ i, frob (P (v i)) (mix (v j) w)^2 = β*(μ^2*a j^2) + μ^2 := by
    simp only [hr, mul_pow,h.pair,add_mul,ite_mul,zero_mul,one_mul,
      sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum,ha,mul_one]
  have hx := h.bessel (mix (v j) w)
  rw [hs,ht,mix_norm,h.norm,eigen_norm a ha he,eigen_ip a he,mul_pow] at hx
  exact hx

theorem Frame.projection (h : Frame q k M β N α T v) (a : ι → ℝ) (ha : ∑ i,a i^2=1)
    (he : G v *ᵥ a = μ • a) (hm : 0 ≤ μ) :
    (N+β/2)*T*μ ≤ N*T*α+μ^3 := by
  obtain ⟨_,_,hb,hL,hn,hB,_⟩ := h.toParameters.sizes
  rcases eq_or_lt_of_le hm with h0 | hp
  · rw [← h0]
    simp only [mul_zero,zero_pow (by decide : 3 ≠ 0),add_zero]
    positivity
  have hs := sum_le_sum (s := univ) (fun i _ => h.project_one a ha he i)
  simp only [mul_pow, ← mul_sum,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← sum_div,h.size,ha,mul_one] at hs
  apply le_of_mul_le_mul_left _ hp
  rw [h.ha]
  linarith only [hs]

lemma Frame.square_diag (h : Frame q k M β N α T v) (i : ι) : (G v*G v) i i = T := by
  classical
  have he (j : ι) : G v i j*G v j i = (if i=j then β else 0)+1 := by
    rw [entry,entry,symm (v j),← sq,h.pair]
  rw [mul_apply]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    nsmul_eq_mul,mul_one,h.size,h.hB,add_comm]

variable [DecidableEq ι]

lemma Frame.sums (h : Frame q k M β N α T v) :
    (∑ i,eig v i) = q*N ∧ (∑ i, eig v i^2) = N*T := by
  have ht : (G v).trace = q*N := by simp [Matrix.trace,entry,h.norm,h.size,mul_comm]
  have hs : (G v*G v).trace = N*T := by simp [Matrix.trace,h.square_diag,h.size]
  rw [spectral_G,spectral_trace] at ht
  rw [spectral_G,spectral_mul,spectral_trace] at hs
  exact ⟨ht,by simpa only [sq] using hs⟩

lemma Frame.coarse (h : Frame q k M β N α T v) (hr : ((columns v).rank : ℝ) ≤ 2*q^2) (j : ι)
    (hp : eig v j ≠ 0) :
    eig v j^2 ≤ N*T ∧ (q*N-eig v j)^2 ≤ 2*q^2*(N*T-eig v j^2) := by
  let s := univ.filter (fun i => eig v i ≠ 0)
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _,hp⟩
  have hc : s.card = (columns v).rank := by
    rw [← rank_transpose_mul_self (columns v)]
    change s.card=(G v).rank
    rw [(gpsd v).1.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  have h1 : ∑ i ∈ s, eig v i = q*N :=
    (sum_filter_ne_zero _).trans h.sums.1
  have h2 : ∑ i ∈ s, eig v i^2 = N*T := by
    unfold s
    rw [sum_filter_of_ne (by intro i _ hi he; exact hi (by rw [he]; norm_num))]
    exact h.sums.2
  have hl : ∑ i ∈ s.erase j, eig v i = q*N-eig v j :=
    eq_sub_iff_add_eq.mpr ((sum_erase_add _ _ hj).trans h1)
  have hu : ∑ i ∈ s.erase j, eig v i^2 = N*T-eig v j^2 :=
    eq_sub_iff_add_eq.mpr ((sum_erase_add _ _ hj).trans h2)
  have hn : 0 ≤ N*T-eig v j^2 := hu ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hs : ((s.erase j).card : ℝ) ≤ 2*q^2 := by
    apply le_trans _ hr
    rw [← hc]
    exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have cs := sum_mul_sq_le_sq_mul_sq (s.erase j) (fun _ => (1:ℝ)) (eig v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hl,hu] at cs
  exact ⟨sub_nonneg.mp hn,cs.trans (mul_le_mul_of_nonneg_right hs hn)⟩

theorem Frame.frame_upper (h : Frame q k M β N α T v)
    (hr : ((columns v).rank:ℝ) ≤ 2*q^2) (j : ι) :
    eig v j ≤ α+α*β*k/(N*T) := by
  by_cases hz : eig v j=0
  · rw [hz]
    exact h.toParameters.sizes.2.2.2.1.le.trans (h.toParameters.ceiling rfl).1
  have hv := (gpsd v).1.mulVec_eigenvectorBasis j
  let a : ι → ℝ := (gpsd v).1.eigenvectorBasis j
  have ha : ∑ i,a i^2=1 := by
    have he : star a ⬝ᵥ a = (1:ℝ) := by
      let u := (gpsd v).1.eigenvectorBasis j
      change star (⇑u) ⬝ᵥ (⇑u) = (1:ℝ)
      rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct u u,
        real_inner_self_eq_norm_sq,(gpsd v).1.eigenvectorBasis.orthonormal.1 j,one_pow]
    simpa only [dotProduct,Pi.star_apply,star_trivial,sq] using he
  obtain ⟨hs,hc⟩ := h.coarse hr j hz
  rw [mul_comm q N] at hc
  have hm : 0 ≤ eig v j := (gpsd v).eigenvalues_nonneg j
  exact h.toParameters.eigen_upper hm hs hc (h.projection a ha hv hm)

theorem Frame.first_estimates (h : Frame q k M β N α T v)
    (hr : ((columns v).rank:ℝ) ≤ 2*q^2) :
    let ℓ := α+α*β*k/(N*T)
    let s := fun i => deficit ℓ (eig v i)
    (∀ i, eig v i ≤ ℓ) ∧ ℓ ≤ α+8/q ∧
    (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
    (∑ i,s i*(1-s i)) ≤ 16 ∧ (Fintype.card ι:ℝ)-M ≤ ∑ i,s i^2 := by
  intro ℓ s
  have hh := h.frame_upper hr
  refine ⟨hh,(h.toParameters.ceiling rfl).2.1,?_⟩
  have hn (i : ι) : 0 ≤ eig v i := (gpsd v).eigenvalues_nonneg i
  exact h.toParameters.trace_deficits rfl (eig v) hn hh (h.sums.1.trans (mul_comm _ _)) h.sums.2

theorem Frame.tail_estimates (h : Frame q k M β N α T v)
    (hr : ((columns v).rank:ℝ) ≤ 2*q^2) (I J : Finset ι)
    (hcard : (I.card : ℝ)=M) (hd : Disjoint I J) (hu : I ∪ J=univ)
    (horder : ∀ i ∈ I, ∀ j ∈ J, eig v j ≤ eig v i) :
    let ℓ := α+α*β*k/(N*T)
    let s := fun i => deficit ℓ (eig v i)
    (∑ i ∈ J,(1-s i)) ≤ (∑ i ∈ I,s i^2) ∧ (∑ i ∈ J,(1-s i)) ≤ 32 := by
  intro ℓ s
  obtain ⟨_,_,h0,hmix,hsq⟩ := h.first_estimates hr
  have hp : 0 < ℓ := h.toParameters.sizes.2.2.2.1.trans_le (h.toParameters.ceiling rfl).1
  have hc : (I.card:ℝ)+(J.card:ℝ)=Fintype.card ι := by
    exact_mod_cast (card_union_of_disjoint hd).symm.trans (by rw [hu,card_univ])
  apply tail s I J h0 hd hu _ hmix
  · exact le_trans (by linarith only [hc,hcard] : (J.card:ℝ) ≤ (Fintype.card ι:ℝ)-M) hsq
  · intro i hi j hj
    exact sub_le_sub_left ((div_le_div_iff_of_pos_right hp).mpr (horder i hi j hj)) 1

end Gerzon.SpanBounds


/-! §8. The mixed-block and squared Gram matrix identities, written in
coordinates. A split can be any decomposition preserving pairwise inner
products. The estimates require no asymptotic or spectral input. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry

variable {d r t : ℕ} {ι : Type} [Fintype ι] {q k M β N α T : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}

lemma sum_turn {E F H : Type} [Fintype E] [Fintype F] [Fintype H]
    (f : E → F → H → ℝ) :
    (∑ l,∑ i,∑ j,f l i j) = ∑ i,∑ j,∑ l,f l i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

def tensor_size (a : ι → ℝ) (y : ι → Vec r) (u : ι → Vec t) :=
  ∑ i,∑ j,a i*a j*(ip (y i) (y j)*ip (u i) (u j))

theorem tensor_size_eq (a : ι → ℝ) (y : ι → Vec r) (u : ι → Vec t) :
    tensor_size a y u =
      ∑ h,∑ l,(∑ i,a i*(y i h*u i l))^2 := by
  let f (p : Fin r × Fin t) (i j : ι) :=
    (a i*(y i p.1*u i p.2))*(a j*(y j p.1*u j p.2))
  have he : (∑ h,∑ l,(∑ i,a i*(y i h*u i l))^2) =
      ∑ i,∑ j,∑ p,f p i j := by
    rw [← sum_turn f,Fintype.sum_prod_type]
    simp only [sq,sum_mul_sum,f]
  rw [he,tensor_size]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,ip,ip,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  unfold f
  ring

lemma tensor_size_nonneg (a : ι → ℝ) (y : ι → Vec r) (u : ι → Vec t) :
    0 ≤ tensor_size a y u := by
  rw [tensor_size_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma Frame.synthesis (h : Frame q k M β N α T v) (a : ι → ℝ) :
    tensor_size a v v = β*(∑ i,a i^2)+(∑ i,a i)^2 := by
  classical
  have hi (i j : ι) : a i*a j*(ip (v i) (v j)*ip (v i) (v j)) =
      (if i=j then β*a i^2 else 0)+a i*a j := by
    rw [← sq,h.pair]
    by_cases hij : i=j
    · subst j
      simp only [if_pos rfl,if_true]
      ring
    · simp only [if_neg hij]
      ring
  simp only [tensor_size,hi,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    ← mul_sum,← sum_mul,sq]

def splitGram (v : ι → Vec d) (y : ι → Vec r) (u : ι → Vec t) : Prop :=
  ∀ i j,ip (v i) (v j) = ip (y i) (y j)+ip (u i) (u j)

lemma Frame.compress (h : Frame q k M β N α T v) (hs : splitGram v y u) (a : ι → ℝ) :
    tensor_size a y y ≤ β*(∑ i,a i^2)+(∑ i,a i)^2 := by
  have he : tensor_size a v v =
      tensor_size a y y + 2*tensor_size a y u + tensor_size a u u := by
    simp only [tensor_size,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs]
    ring
  rw [← h.synthesis]
  linarith only [he,tensor_size_nonneg a y u,tensor_size_nonneg a u u]

def avg (N : ℝ) (x : ι → ℝ) := (∑ i,x i)/N

lemma centered {N : ℝ} (hN : (Fintype.card ι : ℝ)=N) (hn : 0 < N) (x : ι → ℝ) :
    (∑ i,(x i-avg N x))=0 ∧ (∑ i,(x i-avg N x)^2) ≤ ∑ i,x i^2 := by
  have he : N*avg N x = ∑ i,x i := mul_div_cancel₀ _ hn.ne'
  constructor
  · rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hN,he,sub_self]
  · simp_rw [sub_sq, sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul,hN]
    linarith only [mul_nonneg hn.le (sq_nonneg (avg N x)),
      congrArg (fun z : ℝ => z*avg N x) he]

lemma Frame.centered_compress (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (x : ι → ℝ) :
    (∑ a,∑ b,((∑ i,x i*(y i a*y i b)) - avg N x*(∑ i,y i a*y i b))^2) ≤
      β*(∑ i,x i^2) := by
  obtain ⟨_,_,hb,_,hn,_⟩ := h.toParameters.sizes
  obtain ⟨h0,h1⟩ := centered h.size hn x
  have hh := h.compress hs (fun i => x i-avg N x)
  rw [tensor_size_eq,h0,zero_pow (by decide : 2≠0),add_zero] at hh
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h1 hb.le)

/-- The estimate labelled eq:sp-mix. Its left hand side is the squared
Frobenius norm of the centered tensor covariance. -/
theorem Frame.mixed (h : Frame q k M β N α T v) (hs : splitGram v y u) :
    (∑ l,∑ j,∑ a,∑ b,((∑ i,(u i l*u i j)*(y i a*y i b)) -
      avg N (fun i => u i l*u i j)*(∑ i,y i a*y i b))^2) ≤
    β*(∑ i,ip (u i) (u i)^2) := by
  have hh := sum_le_sum (s := univ) (fun l _ =>
    sum_le_sum (s := univ) (fun j _ => h.centered_compress hs (fun i => u i l*u i j)))
  refine hh.trans (le_of_eq ?_)
  simp only [← mul_sum]
  congr 1
  have hi (i : ι) : ip (u i) (u i)^2 = ∑ l,∑ j,(u i l*u i j)^2 := by
    unfold ip
    rw [sq,sum_mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hi]
  exact (sum_turn (fun i l j => (u i l*u i j)^2)).symm

theorem Frame.squared_gram [DecidableEq ι] (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (i j : ι) :
    ip (y i) (y j)^2 = (if i=j then β else 0)+1 -
      2*(ip (y i) (y j)*ip (u i) (u j)) - ip (u i) (u j)^2 := by
  rw [← h.pair,hs]
  ring

end Gerzon.SpanBounds



namespace Gerzon.SpanBounds
lemma cast_choose (d : ℕ) : (((d+1).choose 2 : ℕ):ℝ)*2=((d:ℝ)+1)*d := by
  have h : (d+1).choose 2*2=(d+1)*d := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.div_mul_cancel]
    rw [mul_comm]
    exact (Nat.even_mul_succ_self d).two_dvd
  exact_mod_cast h


end Gerzon.SpanBounds

/-! Equality case of Corollary 5.2. For two actual systems, the equal
difference sizes mean that they share exactly the stipulated number of
lines. Incidence is symmetric since the inner product is symmetric. -/
namespace Gerzon.Uniqueness
open Finset Gerzon.Geometry
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {q : ℝ} {x : ι → Vec d} {z : κ → Vec d}
    {A : Finset ι} {C : Finset κ}

def BlockParameters (q : ℝ) (x : ι → Vec d) (z : κ → Vec d)
    (A : Finset ι) (C : Finset κ) : Prop :=
  (∀ j ∈ C,((bright A q x (z j)).card:ℝ)=q*(q-1)) ∧
  (∀ j ∈ C,∀ l ∈ C, j ≠ l →
    ((A.filter (fun i => 0 < coeff q (x i) (z j) ∧ 0 < coeff q (x i) (z l))).card:ℝ)=q-1) ∧
  ∀ j ∈ C,∀ i ∈ A, (0 < coeff q (x i) (z j) ↔ |ip (x i) (z j)|=Real.sqrt (q+1)/q)

lemma design_parameters (hq : 11 ≤ q) (hd : (d:ℝ) ≤ q^2)
    (h : System x (1/q)) (g : System z (1/q))
    (hx : Fintype.card ι = (d+1).choose 2)
    (hA : Difference x z q A) (hC : Difference z x q C) :
    BlockParameters q x z A C := by
  have hh := profile hq hd h g hx hA hC
  refine ⟨fun j hj => (hh j hj).count,
    fun j hj l hl hne => common_blocks hq h g hA (hh j hj) (hh l hl) hne,?_⟩
  intro j hj i hi
  obtain ⟨hp,hn⟩ := bright_cases hq (hh j hj).pairs i hi
  refine ⟨fun hb => (hp (mem_filter.mpr ⟨hi,hb⟩)).2,?_⟩
  intro he
  by_contra hbad
  have hz := hn (fun hb => hbad (mem_filter.mp hb).2)
  rw [hz,abs_zero] at he
  have hq0 : 0 < q := by linarith
  exact (ne_of_lt (by positivity : 0 < Real.sqrt (q+1)/q)) he

theorem design {Q : ℕ} (hQ : 11 ≤ (Q:ℝ)) (hd : (d:ℝ)+2=(Q:ℝ)^2)
    (h : System x (1/(Q:ℝ))) (g : System z (1/(Q:ℝ)))
    (hx : Fintype.card ι = (d+1).choose 2) (hz : Fintype.card κ = (d+1).choose 2)
    (hA : Difference x z (Q:ℝ) A) (hC : Difference z x (Q:ℝ) C) :
    IsSquare (Q+1) ∧ BlockParameters Q x z A C ∧ BlockParameters Q z x C A := by
  have hd' : (d:ℝ) ≤ (Q:ℝ)^2 := by linarith only [hd]
  have hs : (A.card:ℝ) < Fintype.card ι := by
    rw [hx,hA.size,show (Q:ℝ)^2=(d:ℝ)+2 by exact hd.symm]
    have h1 : 2*((Q:ℝ)-1)<d := by nlinarith only [hQ,hd]
    linarith only [Gerzon.SpanBounds.cast_choose d,
      mul_lt_mul_of_pos_right h1 (by positivity : 0 < (d:ℝ)+1)]
  have hc : 0 < (C.card:ℝ) := by
    rw [hC.size]
    exact mul_pos (by linarith) (by nlinarith)
  obtain ⟨j,hj⟩ := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp hc)
  have hr : ∃ r,r ∉ A := by
    by_contra! hbad
    rw [eq_univ_of_forall hbad,card_univ] at hs
    exact lt_irrefl _ hs
  obtain ⟨r,hr⟩ := hr
  exact ⟨square_at_equality hQ h (g.unit j) (profile hQ hd' h g hx hA hC j hj) r hr,
    design_parameters hQ hd' h g hx hA hC,design_parameters hQ hd' g h hz hC hA⟩
end Gerzon.Uniqueness

