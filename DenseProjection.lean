import Maximal

/-! Projection estimate for systems without any prior upper bound on size.
Removing one nonzero eigenvalue leaves rank at most the ambient dimension
minus one. -/
noncomputable section
namespace Gerzon.Dense
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {d : ℕ} {ι : Type} [Fintype ι] {q β N α T μ : ℝ} {v : ι → Vec d}

structure Frame (q β N α T : ℝ) (v : ι → Vec d) : Prop where
  hb : β = q^2-1
  ha : α = q*β/2
  hB : T = N+β
  hp : 0 < β
  ht : 0 < T
  hn : 0 < N
  hpos : 0 < α
  size : (Fintype.card ι : ℝ) = N
  norm : ∀ i, ip (v i) (v i) = q
  angle : ∀ i j, i ≠ j → ip (v i) (v j)^2 = 1

lemma Frame.pair [DecidableEq ι] (h : Frame q β N α T v) (i j : ι) :
    ip (v i) (v j)^2 = (if i=j then β else 0)+1 := by
  by_cases hij : i=j
  · subst j
    rw [h.norm,if_pos rfl,h.hb]
    ring
  · rw [h.angle i j hij, if_neg hij,zero_add]

lemma Frame.expand (h : Frame q β N α T v) (t : ι → ℝ) (j : ι) :
    frob (∑ i, t i • P (v i)) (P (v j)) = β*t j + ∑ i, t i := by
  classical
  rw [frob_sum]
  simp only [frob_smul,frob_P,h.pair,mul_add,mul_ite,mul_zero,mul_one,
    sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [mul_comm]

theorem Frame.bessel (h : Frame q β N α T v) (W : Symm d) :
    T*(∑ i, frob (P (v i)) W ^2) ≤
      T*β*frob W W + (∑ i, frob (P (v i)) W)^2 := by
  have hb := h.hp
  have hB := h.ht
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

lemma Frame.project_one (h : Frame q β N α T v) (a : ι → ℝ) (ha : ∑ i, a i^2=1)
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

theorem Frame.projection (h : Frame q β N α T v) (a : ι → ℝ) (ha : ∑ i,a i^2=1)
    (he : G v *ᵥ a = μ • a) (hm : 0 ≤ μ) :
    (N+β/2)*T*μ ≤ N*T*α+μ^3 := by
  have hL := h.hpos
  have hn := h.hn
  have hB := h.ht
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

lemma Frame.square_diag (h : Frame q β N α T v) (i : ι) : (G v*G v) i i = T := by
  classical
  have he (j : ι) : G v i j*G v j i = (if i=j then β else 0)+1 := by
    rw [entry,entry,symm (v j),← sq,h.pair]
  rw [mul_apply]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    nsmul_eq_mul,mul_one,h.size,h.hB,add_comm]

variable [DecidableEq ι]

lemma Frame.sums (h : Frame q β N α T v) :
    (∑ i,eig v i) = q*N ∧ (∑ i, eig v i^2) = N*T := by
  have ht : (G v).trace = q*N := by simp [Matrix.trace,entry,h.norm,h.size,mul_comm]
  have hs : (G v*G v).trace = N*T := by simp [Matrix.trace,h.square_diag,h.size]
  rw [spectral_G,spectral_trace] at ht
  rw [spectral_G,spectral_mul,spectral_trace] at hs
  exact ⟨ht,by simpa only [sq] using hs⟩

lemma Frame.coarse (h : Frame q β N α T v) (j : ι)
    (hp : eig v j ≠ 0) :
    eig v j^2 ≤ N*T ∧ (q*N-eig v j)^2 ≤ ((↑(d-1 : ℕ)):ℝ)*(N*T-eig v j^2) := by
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
  have hs : ((s.erase j).card : ℝ) ≤ ↑(d-1 : ℕ) := by
    rw [card_erase_of_mem hj,hc]
    apply Nat.cast_le.mpr
    exact Nat.sub_le_sub_right (by simpa using (columns v).rank_le_card_height) _
  have cs := sum_mul_sq_le_sq_mul_sq (s.erase j) (fun _ => (1:ℝ)) (eig v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hl,hu] at cs
  exact ⟨sub_nonneg.mp hn,cs.trans (mul_le_mul_of_nonneg_right hs hn)⟩


theorem Frame.spectral_upper (h : Frame q β N α T v) (j : ι) :
    (N+β/2)*T*(eig v j) ≤ N*T*α+(eig v j)^3 := by
  have hv := (gpsd v).1.mulVec_eigenvectorBasis j
  let a : ι → ℝ := (gpsd v).1.eigenvectorBasis j
  have ha : ∑ i,a i^2=1 := by
    have he : star a ⬝ᵥ a = (1:ℝ) := by
      let u := (gpsd v).1.eigenvectorBasis j
      change star (⇑u) ⬝ᵥ (⇑u) = (1:ℝ)
      rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct u u,
        real_inner_self_eq_norm_sq,(gpsd v).1.eigenvectorBasis.orthonormal.1 j,one_pow]
    simpa only [dotProduct,Pi.star_apply,star_trivial,sq] using he

  exact h.projection a ha hv ((gpsd v).eigenvalues_nonneg j)

theorem Frame.card_bound (h : Frame q β N α T v)
    (hu : ∀ j, eig v j ≤ α) : T ≤ q*α := by
  have hle := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_right (hu j) (show 0 ≤ eig v j from (gpsd v).eigenvalues_nonneg j)
  simp only [← sq,← mul_sum,h.sums.1,h.sums.2] at hle
  apply le_of_mul_le_mul_left _ h.hn
  linarith only [hle]

end Gerzon.Dense
end
