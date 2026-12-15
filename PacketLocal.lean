import PacketTrace
noncomputable section
namespace Gerzon.SpanBounds
open Matrix Finset Gerzon.Geometry
variable {ι : Type} [Fintype ι] {d r t n : ℕ} {q k M β N α T ℓ z : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}
set_option maxHeartbeats 1100000

private def diffRow (v : ι → Vec d) (y : ι → Vec r) (j i : ι) :=
  ip (v i) (v j)^2 - ip (y i) (y j)^2

private lemma col_ip (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) (i j : Fin n) :
    ip (W.col i) (W.col j) = if i=j then 1 else 0 := by
  rw [← Matrix.one_apply,← hw]
  rfl

private lemma cross_cauchy (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1)
    (y : ι → Vec r) (c : ι → ℝ) :
    (∑ l, ∑ i, c i * ip (y i) (W.col l)^2)^2 ≤ (n:ℝ) * tensor_size c y y := by
  let A : Fin r × Fin r → ℝ := fun p => ∑ i, c i*(y i p.1*y i p.2)
  let P : Fin r × Fin r → ℝ := fun p => ∑ l, W.col l p.1*W.col l p.2
  have hP : (∑ p, P p ^2) = (n:ℝ) := by
    have he := tensor_size_eq (fun _ : Fin n => 1) W.col W.col
    simp only [tensor_size,col_ip W hw,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,
      if_true,sum_ite_eq,sum_ite_eq',mem_univ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    simpa only [P,Fintype.sum_prod_type] using he.symm
  have hA : (∑ p,A p ^2) = tensor_size c y y := by
    rw [tensor_size_eq,Fintype.sum_prod_type]
  have he : (∑ l, ∑ i,c i * ip (y i) (W.col l)^2) = ∑ p,P p*A p := by
    let f (p : Fin r × Fin r) (l : Fin n) (i : ι) :=
      (W.col l p.1 * W.col l p.2) * (c i * (y i p.1 * y i p.2))
    have hp : (∑ p,P p*A p) = ∑ p,∑ l,∑ i,f p l i := by
      simp only [P,A,sum_mul_sum,f]
    rw [hp,sum_turn]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    rw [ip,sq,sum_mul_sum,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold f
    ring
  rw [he,← hP,← hA]
  exact sum_mul_sq_le_sq_mul_sq univ P A

omit [Fintype ι] in
private lemma lever_nonneg (u : ι → Vec t) (i : ι) : 0 ≤ levers u i := by
  unfold levers ip
  exact sum_nonneg fun _ _ => mul_self_nonneg _

omit [Fintype ι] in
private lemma tail_cs (u : ι → Vec t) (i j : ι) :
    ip (u i) (u j)^2 ≤ levers u i * levers u j := by
  simpa only [ip,levers,sq] using sum_mul_sq_le_sq_mul_sq univ (u i) (u j)

private lemma Packet.diff_sum (h : Packet q k M β N α T ℓ z v y u L) (j : ι) :
    (∑ i,diffRow v y j i) = ∑ i,ip (u i) (u j)^2 := by
  classical
  have hev : (∑ i, ip (v i) (v j)^2) = T := by
    simp only [h.toFrame.pair,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
      sum_const,card_univ,nsmul_eq_mul,mul_one,h.size,h.hB,add_comm]
  unfold diffRow
  rw [sum_sub_distrib,hev,h.value_L]
  have he (i : ι) : ip (u i) (u j) = ip (u j) (u i) := by
    unfold ip
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [he]
  linarith only [h.hw j]

private lemma Packet.diff_bound (h : Packet q k M β N α T ℓ z v y u L) (j : ι) :
    0 ≤ (∑ i,diffRow v y j i) ∧ (∑ i,diffRow v y j i) ≤ z * levers u j := by
  rw [h.diff_sum]
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  rw [← h.hzt,sum_mul]
  exact sum_le_sum fun i _ => tail_cs u i j

private lemma Packet.diff_square (h : Packet q k M β N α T ℓ z v y u L) (j : ι) :
    (∑ i,diffRow v y j i ^2) ≤ 9*z*levers u j + 9*q^2*levers u j^2 := by
  classical
  have hq := h.toParameters.sizes.1
  have hp (i : ι) : levers u i ≤ 1 :=
    (h.hp i).trans ((div_le_iff₀ hq).mpr (by linarith [h.lower]))
  have hb (i : ι) :
      diffRow v y j i ^2 ≤
        9*ip (u i) (u j)^2 + (if i=j then 9*q^2*levers u j^2 else 0) := by
    let g := ip (v i) (v j)
    let a := ip (u i) (u j)
    have hz : a^2 ≤ 1 := (tail_cs u i j).trans
      (by simpa using mul_le_mul (hp i) (hp j) (lever_nonneg u _) zero_le_one)
    have he : diffRow v y j i = (2*g-a)*a := by
      unfold diffRow g a
      rw [h.hs]
      ring
    rw [he,mul_pow]
    by_cases hij : i=j
    · rw [if_pos hij]
      have hga : g=q := by unfold g; rw [hij,h.norm]
      have haa : a=levers u j := by unfold a levers; rw [hij]
      have hh : (2*g-a)^2 ≤ 9*q^2 := by
        rw [hga]
        nlinarith only [hz,sq_nonneg (q+a),h.lower]
      rw [← haa]
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg a),sq_nonneg a]
    · rw [if_neg hij,add_zero]
      have hg : g^2=1 := h.angle i j hij
      have hh : (2*g-a)^2 ≤ 9 := by nlinarith only [hz,hg,sq_nonneg (g+a)]
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg a)
  have hs := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_univ j),← h.diff_sum] at hs
  apply hs.trans
  linarith only [(h.diff_bound j).2]

private lemma diff_estimate {p : ℝ} (hq : 100 ≤ q) (hb : β = q^2-1) (hz : 0 < z)
    (hza : z ≤ q^3) (hp : 0 ≤ p) (hj : p*q^4 ≤ 16*z) :
    β*(9*z*p+9*q^2*p^2) + (z*p)^2 ≤ (100000*z/q)^2 := by
  have hq0 : 0 < q := by linarith
  have e1 := mul_le_mul_of_nonneg_right hj hz.le
  have e2 := pow_le_pow_left₀ (show 0 ≤ p*q^4 by positivity) hj 2
  have e3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ q by linarith)
    (show 6 ≤ (8:ℕ) by decide)) (sq_nonneg p)
  have e4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hza 2)
    (show 0 ≤ q^2*p^2 by positivity)
  rw [hb,div_pow,le_div_iff₀ (sq_pos_of_pos hq0)]
  linarith only [e1,e2,e3,e4,sq_nonneg z,
    show 0 ≤ q^2*z*p by positivity,show 0 ≤ q^4*p^2 by positivity]

private lemma Packet.diff_tensor (h : Packet q k M β N α T ℓ z v y u L)
    (j : ι) (hj : levers u j*q^4 ≤ 16*z) :
    tensor_size (diffRow v y j) y y ≤ (100000*z/q)^2 := by
  obtain ⟨_,_,hb,_⟩ := h.toParameters.sizes
  obtain ⟨hn,hs⟩ := h.diff_bound j
  apply (h.toFrame.compress h.hs _).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.diff_square j) hb.le)
    (pow_le_pow_left₀ hn hs 2)).trans ?_
  have hc : z ≤ q^3 := by
    apply h.hza.trans
    rw [h.ha,h.hb]
    nlinarith [h.lower,show 0 ≤ q^3 by have := h.lower; positivity]
  exact diff_estimate h.lower h.hb h.hz hc (lever_nonneg u _) hj

private lemma Packet.local_eq (h : Packet q k M β N α T ℓ z v y u L)
    (j : ι) (w : Vec r) (hw : ip w w = 1) :
    value (cost q β α L) w =
      q*test β y (y j) w + q*levers u j/2 -
        q/β*(∑ i,diffRow v y j i*ip (y i) w^2) := by
  classical
  have hb := h.toParameters.sizes.2.2.1
  have hn : ip (y j) (y j) = q - levers u j := by
    unfold levers
    linarith only [h.norm j,h.hs j j]
  have hc : value (cost q β α L) w = q*(α-value L w)/β := by
    unfold value cost
    have hw' : (∑ a,w a^2)=1 := by simpa only [ip,sq] using hw
    calc
      _ = q*(α*(∑ a,w a^2) - ∑ a,L a*w a^2)/β := by
        simp only [mul_sum,← sum_sub_distrib,Finset.sum_div]
        refine sum_congr rfl fun a _ => ?_
        ring
      _ = _ := by rw [hw',mul_one]
  have he : (∑ i,evals y (y j) w i ^2) =
      β*ip (y j) w^2 + value L w - ∑ i,diffRow v y j i*ip (y i) w^2 := by
    have ee (i : ι) : evals y (y j) w i ^2 =
        (if i=j then β*ip (y i) w^2 else 0) +
        ip (y i) w^2 - diffRow v y j i*ip (y i) w^2 := by
      rw [evals,mul_pow,diffRow,h.toFrame.pair]
      split <;> ring
    simp only [ee,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true,h.value_L]
  rw [hc,test,he,hw,hn,h.ha]
  field_simp
  ring

theorem Packet.local_upper (h : Packet q k M β N α T ℓ z v y u L)
    (j : ι) (hj : levers u j*q^4 ≤ 16*z)
    (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) :
    (∑ l,value (cost q β α L) (W.col l)) ≤
      q*(∑ l,test β y (y j) (W.col l)) +
      (n:ℝ)*q*levers u j/2 +
      q/β*Real.sqrt n*(100000*z/q)
    := by
  have hq := h.toParameters.sizes.1
  have hb := h.toParameters.sizes.2.2.1
  have he (l : Fin n) : ip (W.col l) (W.col l) = 1 := by rw [col_ip W hw,if_pos rfl]
  have hs := (cross_cauchy W hw y (diffRow v y j)).trans
    (mul_le_mul_of_nonneg_left (h.diff_tensor j hj) (Nat.cast_nonneg n))
  have hz := h.hz
  have hl : -(∑ l, ∑ i,diffRow v y j i*ip (y i) (W.col l)^2) ≤
      Real.sqrt n*(100000*z/q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hs
  simp only [fun l => h.local_eq j _ (he l),sum_sub_distrib,sum_add_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination (q/β)*hl

end Gerzon.SpanBounds
end
