import SpanTests
import SpanFinal
import PacketTrace
import PacketLocal
import PacketScores

/-! §8. Span rigidity. The absolute constant is made explicit, without
attempting to optimize the threshold. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] {d r t n : ℕ}
  {q k M β N α T ℓ z : ℝ} {v : ι → Vec d}
  {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}

theorem Packet.sum_lower (h : Packet q k M β N α T ℓ z v y u L)
    (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) :
    let D := radius q (M-k) z
    let f := cost q β α L
    (n:ℝ)*q*z/(2*β) ≤
      (D-1-k/β)*(∑ j,value f (W.col j))+
      D*scoreQ y u W/β+2*|scoreJ y u W L D f|/(q*β^2) := by
  intro D f
  obtain ⟨hq,_,hb,_⟩ := h.toParameters.sizes
  have hp (j : Fin n) (a : Fin r) :
      test β y (basisVector a) (W.col j)+adjust q β y u (basisVector a) (W.col j) ≥ 0 :=
    h.toFrame.positive_test h.hs h.dimension _ _
  have hh := sum_le_sum (s := univ) fun j _ =>
    h.trace_lower (W.col j) (tests_normal W hw j) (hp j)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh
  have he : (n:ℝ)*q*z/(2*β) ≤
      (D-1-k/β)*(∑ j,value f (W.col j))+
      D*scoreQ y u W/β+2*scoreJ y u W L D f/(q*β^2) := by
    rw [show (n:ℝ)*q*z/(2*β)=n*(q*z/(2*β)) by ring,
      show D*scoreQ y u W/β=D/β*scoreQ y u W by ring,
      show 2*scoreJ y u W L D f/(q*β^2)=2/(q*β^2)*scoreJ y u W L D f by ring]
    exact hh
  refine he.trans (add_le_add (le_refl _) ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (by positivity)

theorem Packet.sum_upper (h : Packet q k M β N α T ℓ z v y u L)
    (j : ι) (hj : levers u j*q^4≤16*z) (W : Matrix (Fin r) (Fin n) ℝ)
    (ht : Tests y (levers u) (corr (block v u)) (y j) W) :
    let E := ∑ l,power (projectW (block v u)) (evals y (y j) (W.col l))
    (∑ l,value (cost q β α L) (W.col l)) ≤
      4*q*E/β^2+(n:ℝ)*q*levers u j/2+q/β*Real.sqrt n*(100000*z/q) := by
  intro E
  refine (h.local_upper j hj W ht.ortho).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [show 4*q*E/β^2=q*(4*E/β^2) by ring]
  exact mul_le_mul_of_nonneg_left (h.local_tests j W ht) h.toParameters.sizes.1.le

lemma Packet.main_comparison (h : Packet q k M β N α T ℓ z v y u L)
    (j : ι) (hj : levers u j*q^4≤16*z) (W : Matrix (Fin r) (Fin n) ℝ)
    (ht : Tests y (levers u) (corr (block v u)) (y j) W) :
    let D := radius q (M-k) z
    let f := cost q β α L
    let E := ∑ l,power (projectW (block v u)) (evals y (y j) (W.col l))
    (n:ℝ)*q*z/(2*β) ≤ (D-1-k/β)*
      (4*q*E/β^2+(n:ℝ)*q*levers u j/2+q/β*Real.sqrt n*(100000*z/q))+
      D*scoreQ y u W/β+2*|scoreJ y u W L D f|/(q*β^2) := by
  intro D f E
  have hT : 0 ≤ D-1-k/β := (h.toParameters.radius_data h.hr z).2.1
  refine (h.sum_lower W ht.ortho).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_left (h.sum_upper j hj W ht) hT

theorem Packet.impossible (h : Packet q k M β N α T ℓ z v y u L) : False := by
  obtain ⟨hq,_,hb,_⟩ := h.toParameters.sizes
  have hz := h.hz
  obtain ⟨j,hj,hk⟩ := h.j_choice
  obtain ⟨n,hn,W,ht⟩ := h.toFrame.test_space h.hs h.loss h.hm' (y j) (corr (block v u))
  let A := projectW (block v u)
  let X := K y A (y j)
  let E := ∑ l,power A (evals y (y j) (W.col l))
  let D := radius q (M-k) z
  have hnq : (n:ℝ) ≤ q^2 := by
    have hnr : (n:ℝ) ≤ r := by exact_mod_cast tests_card W ht.ortho
    linarith only [hnr,h.hm',h.hm]
  have hR : M-k ≤ q^2 := by linarith only [h.hm,h.k0]
  have hb' : q^2/2 ≤ β := by nlinarith [h.hb,h.lower]
  have hb'' : β ≤ q^2 := by linarith [h.hb]
  obtain ⟨hD,hT,hT',hD1,hD2⟩ := h.toParameters.radius_data h.hr z
  obtain ⟨hQ0,hQ,hJ,hcase⟩ := h.scores W ht.ortho
  have he : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hK := tests_K y (y j) A W ht.ortho
  have he' : E ≤ 1000000*q^2*z := by
    have hu := hK.1.trans (h.j_K j hj)
    linarith only [hu,show 0 ≤ q^2*z by positivity]
  have H0 : 0 ≤ 100000*z/q := by positivity
  refine finish_span h.lower h.hr hR hb' hb'' hn hnq hz hD
    ⟨h.lever_pos j,hT,he,H0,hQ0,abs_nonneg _⟩ hj hT' he' le_rfl hQ hJ ?_
    (h.main_comparison j hj W ht)
  rcases le_or_gt z q with hsmall|hbig
  · exact Or.inl ⟨hsmall,hD1 hsmall⟩
  refine Or.inr ⟨hbig,hD2 hbig,?_,hcase hbig⟩
  have hh : Real.sqrt (energy (X*Xᵀ)) ≤ 40*q*z := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hc : energy (X*Xᵀ) ≤ 1600*q^2*z^2 := hk hbig
    linarith only [hc]
  have hu : E ≤ Real.sqrt n*(40*q*z) := hK.2.trans
    (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  linarith only [hu,show 0 ≤ Real.sqrt n*q*z by positivity]

/-- The upper rank assertion in Theorem 8.1, expressed for the original
scaled representatives. The matching lower bound is the Gerzon bound in
their linear span. -/
theorem Frame.rigid [DecidableEq ι] (h : Frame q k M β N α T v)
    (hrk : ((columns v).rank:ℝ) ≤ 2*q^2) (hr : (10:ℝ)^30*q ≤ M-k)
    (m : ℕ) (hm : (m:ℝ)=M) : (columns v).rank ≤ m := by
  by_contra! hbad
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := h.packet_of_large hrk hr m hm hbad
  exact hp.impossible

end Gerzon.SpanBounds
