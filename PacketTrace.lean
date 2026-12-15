import Packet
noncomputable section
namespace Gerzon.SpanBounds
open Matrix Finset Gerzon.Geometry
variable {ι : Type} [Fintype ι] {d r t : ℕ} {q k M β N α T ℓ z : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}

set_option maxHeartbeats 900000

private lemma packet_left (a : Fin r) (w : Vec r) :
    ip (basisVector a) w = w a := by
  simp [basisVector,ip,ite_mul]

private lemma packet_right (a : Fin r) (w : Vec r) :
    ip w (basisVector a) = w a := by
  simp [basisVector,ip,mul_ite]

omit [Fintype ι] in
private lemma packet_eval (a : Fin r) (w : Vec r) (i : ι) :
    evals y (basisVector a) w i = y i a * ip (y i) w := by
  rw [evals,packet_right]

private lemma packet_ones (w : Vec r) :
    value (fun _ => 1) w = ip w w := by simp [value,ip,sq]

theorem Packet.sum_evals (h : Packet q k M β N α T ℓ z v y u L) (a : Fin r) (w : Vec r) :
    (∑ i, evals y (basisVector a) w i) = L a * w a := by
  simp_rw [packet_eval,ip,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,← sum_mul,h.hL]
  simp [ite_mul]

theorem Packet.value_L (h : Packet q k M β N α T ℓ z v y u L) (w : Vec r) :
    (∑ i, ip (y i) w ^ 2) = value L w := by
  calc
    _ = ∑ i, ∑ a, evals y (basisVector a) w i * w a := by
      refine sum_congr rfl fun i _ => ?_
      rw [sq]
      calc
        _ = ∑ a, y i a * w a * ip (y i) w := Finset.sum_mul univ (fun a => y i a*w a) (ip (y i) w)
        _ = _ := by
          refine sum_congr rfl fun a _ => ?_
          rw [packet_eval,mul_right_comm]
    _ = _ := by
      rw [sum_comm,value]
      simp_rw [← sum_mul,h.sum_evals,sq,mul_assoc]

private lemma packet_test (c : Fin r → ℝ) (w : Vec r) (hw : ip w w = 1) :
    (∑ a, c a * test β y (basisVector a) w) =
      (∑ a, c a)/2 + value c w - (∑ i, value c (y i)*ip (y i) w^2)/β := by
  have hn (a : Fin r) : ip (basisVector a) (basisVector a) = 1 := by
    rw [packet_left]; simp [basisVector]
  have he : (∑ a, c a * (∑ i, evals y (basisVector a) w i ^ 2)) =
      ∑ i, value c (y i)*ip (y i) w^2 := by
    simp only [mul_sum,packet_eval,mul_pow,value,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [test,hn,hw,packet_left,mul_one,mul_sub,mul_add,← mul_div_assoc,
    sum_sub_distrib,sum_add_distrib,← sum_div,he,value]

private lemma packet_cost (w : Vec r) :
    value (cost q β α L) w = q*(α*ip w w-value L w)/β := by
  unfold value cost ip
  simp only [mul_sum,← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro a _
  ring

theorem Packet.adjust_sum (h : Packet q k M β N α T ℓ z v y u L)
    (w : Vec r) (c : Fin r → ℝ) :
    (∑ a, c a * adjust q β y u (basisVector a) w) =
      2/(q*β^2)*(∑ a,L a*c a*w a*(∑ i,levers u i*y i a*ip (y i) w)) := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : dot (evals y (basisVector a) w) (levers u) =
      ∑ i, levers u i*y i a*ip (y i) w := by
    unfold dot
    refine sum_congr rfl fun i _ => ?_
    rw [packet_eval]
    ring
  rw [adjust,h.sum_evals,he]
  ring

private lemma Packet.head_norm (h : Packet q k M β N α T ℓ z v y u L) (i : ι) :
    ip (y i) (y i) = q-levers u i := by
  unfold levers
  linarith only [h.norm i,h.hs i i]

theorem Packet.trace_cost (h : Packet q k M β N α T ℓ z v y u L) :
    (∑ a, cost q β α L a) = q*(q*k+z)/β := by
  have hz : (∑ i, levers u i) = z := h.hzt
  have hL : (∑ a, L a) = N*q-z := by
    calc
      _ = ∑ i, ip (y i) (y i) := by
        simp only [ip]
        rw [sum_comm (f:=fun i a => y i a*y i a)]
        simp only [h.hL,if_true]
      _ = _ := by
        simp only [h.head_norm,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,h.size,hz]
  simp only [cost,← sum_div,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,h.hm',hL]
  rw [h.hn,h.ha]
  ring

theorem Packet.test_identity (h : Packet q k M β N α T ℓ z v y u L)
    (w : Vec r) (hw : ip w w=1) :
    (∑ a, test β y (basisVector a) w) = value (cost q β α L) w +
      (∑ i, levers u i * ip (y i) w^2)/β := by
  have he := packet_test (β:=β) (y:=y) (fun _ => 1) w hw
  simp only [one_mul,packet_ones,hw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,h.hm',h.head_norm,sub_mul,sum_sub_distrib,← mul_sum,h.value_L] at he
  have hb := h.toParameters.sizes.2.2.1
  rw [he,packet_cost,hw,h.hm,h.ha]
  field_simp
  ring

private lemma Packet.tail_upper (h : Packet q k M β N α T ℓ z v y u L) (i : ι) :
    (∑ j,ip (u i) (u j)^2) ≤ α*levers u i := by
  have hp : 0 ≤ levers u i := by
    unfold levers ip
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  calc
    _ ≤ ∑ j, levers u i * ip (u j) (u j) := by
      refine sum_le_sum fun j _ => ?_
      simpa only [ip,levers,sq] using sum_mul_sq_le_sq_mul_sq univ (u i) (u j)
    _ = levers u i * z := by rw [← mul_sum,h.hzt]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h.hza hp

private lemma Packet.cost_head (h : Packet q k M β N α T ℓ z v y u L) (i : ι) :
    value (cost q β α L) (y i) ≤ q*k/β := by
  obtain ⟨hq,_,hb,_⟩ := h.toParameters.sizes
  rw [packet_cost,h.head_norm]
  apply div_le_div_of_nonneg_right _ hb.le
  apply mul_le_mul_of_nonneg_left _ hq.le
  have he : T = q*α-k := by rw [h.hB,h.hn,h.hm,h.ha]; ring
  linarith only [he,h.hw i,h.tail_upper i]

theorem Packet.test_cost (h : Packet q k M β N α T ℓ z v y u L)
    (w : Vec r) (hw : ip w w=1) :
    (1+k/β)*value (cost q β α L) w + q*z/(2*β) ≤
    ∑ a, cost q β α L a * test β y (basisVector a) w := by
  have hb := h.toParameters.sizes.2.2.1
  have he : (∑ i, value (cost q β α L) (y i) * ip (y i) w^2) ≤ (q*k/β)*value L w := by
    rw [← h.value_L,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.cost_head i) (sq_nonneg _)
  rw [packet_test _ w hw,h.trace_cost]
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_right he hb.le) _)
  apply le_of_eq
  rw [packet_cost,hw,h.ha]
  field_simp
  ring

theorem Packet.trace_lower (h : Packet q k M β N α T ℓ z v y u L)
    (w : Vec r) (hw : ip w w=1)
    (hpos : ∀ a,test β y (basisVector a) w+adjust q β y u (basisVector a) w ≥ 0) :
    let D := radius q (M-k) z
    let f := cost q β α L
    q*z/(2*β) ≤ (D-1-k/β)*value f w +
      D/β*(∑ i,levers u i*ip (y i) w^2) +
      2/(q*β^2)*(∑ a,L a*(D-f a)*w a*
        (∑ i,levers u i*y i a*ip (y i) w))
    := by
  intro D f
  have hc (a : Fin r) : 0 ≤ D - f a := sub_nonneg.mpr
    ((le_abs_self _).trans (h.hcost a))
  have hp : 0 ≤ D * (∑ a, test β y (basisVector a) w) -
      (∑ a, f a * test β y (basisVector a) w) +
      ∑ a, (D-f a)*adjust q β y u (basisVector a) w := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro a _
    rw [← sub_mul,← mul_add]
    exact mul_nonneg (hc a) (hpos a)
  rw [h.test_identity w hw,h.adjust_sum] at hp
  have ht := h.test_cost w hw
  unfold f
  unfold f at hp
  linear_combination ht + hp

end Gerzon.SpanBounds
end
