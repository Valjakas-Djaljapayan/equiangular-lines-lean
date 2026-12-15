import SpanCost
noncomputable section
namespace Gerzon.SpanBounds
open Matrix Finset Gerzon.Geometry
variable {ι : Type} [Fintype ι] {d r t n : ℕ} {q k M β N α T ℓ z : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}

def scoreQ (y : ι → Vec r) (u : ι → Vec t) (W : Matrix (Fin r) (Fin n) ℝ) :=
  ∑ j,∑ i,levers u i*ip (y i) (W.col j)^2

def scoreJ (y : ι → Vec r) (u : ι → Vec t) (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Fin r → ℝ) (D : ℝ) (f : Fin r → ℝ) :=
  ∑ j,∑ a,L a*(D-f a)*W a j*
        (∑ i,levers u i*y i a*ip (y i) (W.col j))

set_option maxHeartbeats 600000
namespace Scoring
variable (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1)
lemma pos (x : Vec r) : 0 ≤ ip x x := sum_nonneg fun _ _ => mul_self_nonneg _
lemma swap (x b : Vec r) : ip x b = ip b x := by simp only [ip,mul_comm]
lemma sub (x b c : Vec r) : ip x (b-c)=ip x b-ip x c := by
  simp only [ip,Pi.sub_apply,mul_sub,sum_sub_distrib]
include hw in
lemma orth (i j : Fin n) : ip (W.col i) (W.col j)=if i=j then 1 else 0 := by
  change (Wᵀ*W) i j = _
  rw [hw,Matrix.one_apply]
include hw in
lemma bessel (x : Vec r) : (∑ j,ip x (W.col j)^2) ≤ ip x x := by
  let w : Vec r := ∑ j, ip x (W.col j) • W.col j
  have hx (b : Vec r) : ip w b = ∑ j,ip x (W.col j)*ip (W.col j) b :=
    Gerzon.Hole.ip_sum _ _ _
  have hp (l : Fin n) : ip w (W.col l) = ip x (W.col l) := by
    rw [hx]; simp [orth W hw]
  have hwx : ip w x = ∑ j, ip x (W.col j)^2 := by
    rw [hx]; exact sum_congr rfl fun j _ => by rw [swap (W.col j),sq]
  have hww : ip w w = ip w x := by
    rw [hx,hwx]; exact sum_congr rfl fun j _ => by rw [swap _ w,hp,sq]
  have h₀ := pos (x-w)
  rw [sub,swap (x-w) x,swap (x-w) w,sub,sub,swap x w,hww,hwx] at h₀
  linarith only [h₀]

lemma cs {κ : Type} [Fintype κ] (b c : κ → ℝ) {X Y Z : ℝ}
    (hb : (∑ i,b i^2) ≤ X) (hc : (∑ i,c i^2) ≤ Y) (hz : 0 ≤ Z) (hp : X*Y ≤ Z^2) :
    |∑ i,b i*c i| ≤ Z := by
  rw [← Real.sqrt_sq_eq_abs]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hz,(sum_mul_sq_le_sq_mul_sq univ b c).trans
    ((mul_le_mul hb hc (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hb)).trans hp)⟩

def weighted (g : Vec r) (x : Vec r) : Vec r := fun a => g a*x a
lemma wt {C : ℝ} (g : Vec r) (h : ∀ a,|g a| ≤ C) (x : Vec r) :
    ip (weighted g x) (weighted g x) ≤ C^2 * ip x x := by
  rw [ip,ip,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hs : (g a)^2 ≤ C^2 := by
    rw [← sq_abs (g a)]; exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2
  unfold weighted
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (x a))]

def U (y : ι → Vec r) (u : ι → Vec t) (j : Fin n) (a : Fin r) :=
  ∑ i,levers u i*y i a*ip (y i) (W.col j)
def S (y : ι → Vec r) (u : ι → Vec t) (g : Vec r) :=
  ∑ j,∑ a,g a*W a j*U W y u j a
lemma expand (g : Vec r) : S W y u g =
    ∑ i, levers u i * ∑ j,ip (weighted g (y i)) (W.col j)*ip (y i) (W.col j) := by
  unfold S U
  simp only [mul_sum]
  rw [← sum_turn (fun i j a => g a*W a j*(levers u i*y i a*ip (y i) (W.col j)))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_rhs => rhs; lhs; unfold ip
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change _ = levers u i * (g a*y i a*W a j*_)
  ring

lemma unity : scoreQ y u W = S W y u (fun _ => 1) := by
  rw [scoreQ,expand,sum_comm]
  simp only [ip,weighted,one_mul,mul_sum,sq]

include hw in
lemma small (h : Packet q k M β N α T ℓ z v y u L)
    (g : Vec r) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ a, |g a| ≤ C) :
    |S W y u g| ≤ C*q*z := by
  rw [expand,← h.hzt,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => ?_
  have hn : ip (y i) (y i) ≤ q := by linarith only [h.hs i i,h.norm i,pos (u i)]
  rw [abs_mul,levers,abs_of_nonneg (pos (u i)),mul_comm (C*q)]
  apply mul_le_mul_of_nonneg_left _ (pos (u i))
  have hq := h.toFrame.toParameters.sizes.1
  exact cs (fun j => ip (weighted g (y i)) (W.col j)) (fun j => ip (y i) (W.col j))
    ((bessel W hw _).trans ((wt g hg _).trans (mul_le_mul_of_nonneg_left hn (sq_nonneg C))))
    ((bessel W hw _).trans hn) (by positivity) (by ring_nf; exact le_rfl)

include hw in
lemma large (h : Packet q k M β N α T ℓ z v y u L)
    (hz : q < z) (g : Vec r) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ a, |g a| ≤ C) :
    |S W y u g| ≤ 10*C*Real.sqrt n*z := by
  have hq := h.toFrame.toParameters.sizes.1
  have hz0 := h.hz
  let A : Fin r → Vec r := fun a b => ∑ i, levers u i*(y i a*y i b)
  have he (j : Fin n) (a : Fin r) : U W y u j a = ip (A a) (W.col j) := by
    simp only [U,ip,A,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  have hs : (∑ j,∑ a,U W y u j a^2) ≤ 17*z^2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ a,ip (A a) (A a) := sum_le_sum fun a _ => by
        simp_rw [he]; exact bessel W hw (A a)
      _ = tensor_size (levers u) y y := by rw [tensor_size_eq]; simp only [ip,A,sq]
      _ ≤ β*(∑ i,levers u i^2)+(∑ i,levers u i)^2 := h.toFrame.compress h.hs _
      _ ≤ 17*z^2 := by
        rw [show (∑ i,levers u i)=z from h.hzt]
        have hu : β*(∑ i,levers u i^2) ≤ q^2*(16*z/q) :=
          mul_le_mul (by linarith only [h.hb]) h.hp2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg q)
        rw [show q^2*(16*z/q)=16*q*z by field_simp; ring] at hu
        linarith only [hu,mul_le_mul_of_nonneg_right hz.le hz0.le]
  have ht : (∑ j, ∑ a, (g a*W a j)^2) ≤ C^2*(n:ℝ) := by
    have aux (j : Fin n) : (∑ a, (g a*W a j)^2) ≤ C^2 := by
      have hh := wt g hg (W.col j)
      rw [orth W hw j j,if_pos rfl,mul_one] at hh
      simpa only [ip,weighted,Matrix.col,sq] using hh
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)]
      using (sum_le_sum (s := univ) fun j _ => aux j)
  have hc := sum_mul_sq_le_sq_mul_sq univ
    (fun k : Fin n × Fin r => g k.2*W k.2 k.1) (fun k => U W y u k.1 k.2)
  simp only [Fintype.sum_prod_type] at hc
  rw [← Real.sqrt_sq_eq_abs]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,hc.trans
    ((mul_le_mul ht hs (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans ?_)⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [show 0 ≤ C^2*(n:ℝ)*z^2 by positivity]
end Scoring

theorem Packet.scores (h : Packet q k M β N α T ℓ z v y u L)
    (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) :
    let D := radius q (M-k) z
    let f := cost q β α L
    let Q := scoreQ y u W
    let J := |scoreJ y u W L D f|
    0 ≤ Q ∧ Q ≤ q*z ∧ J ≤ 4*(D+1)*q^4*z ∧
      (q<z → Q ≤ 10*Real.sqrt n*z ∧ J ≤ 40*(D+1)*q^3*Real.sqrt n*z)
    := by
  intro D f Q J
  have hq := h.toFrame.toParameters.sizes.1
  have hz := h.hz
  have hd : 0 ≤ D := (h.toFrame.toParameters.radius_data h.hr z).1
  let g := fun a => L a*(D-f a)
  let C := 2*(D+1)*q^3
  have hC : 0 ≤ C := by unfold C; positivity
  have hg (a : Fin r) : |g a| ≤ C := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hau,_⟩ := h.toFrame.toParameters.sizes
    have hu := (h.toFrame.toParameters.ceiling h.hl).2.1
    have hq' := h.lower
    have hh : 2*q ≤ q^3 := by
      have hqq : 2 ≤ q^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hqq hq.le]
    have h₁ : L a ≤ q^3 := by linarith only [hu,hau,hh,h.hLu a,
      show 8/q ≤ q from (div_le_iff₀ hq).mpr (by nlinarith)]
    have h₂ : |D-f a| ≤ 2*(D+1) := by
      obtain ⟨h₁',h₂'⟩ := abs_le.mp (show |f a| ≤ D from h.hcost a)
      exact abs_le.mpr ⟨by linarith only [h₁',h₂',hd],by linarith only [h₁',hd]⟩
    unfold g C
    rw [abs_mul,abs_of_nonneg (h.hL0 a),mul_comm (L a)]
    exact mul_le_mul h₂ h₁ (h.hL0 a) (by positivity)
  have ho : ∀ _ : Fin r, |(1:ℝ)| ≤ 1 := by simp
  have hQ : Q = Scoring.S W y u (fun _ => 1) := Scoring.unity W
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun i _ =>
    mul_nonneg (Scoring.pos (u i)) (sq_nonneg _),?_,?_,?_⟩
  · rw [hQ]
    simpa only [one_mul] using (le_abs_self _).trans (Scoring.small W hw h _ zero_le_one ho)
  · apply (Scoring.small W hw h g hC hg).trans
    unfold C
    linarith only [show 0 ≤ (D+1)*q^4*z by positivity]
  intro hlarge
  constructor
  · rw [hQ]
    simpa only [mul_one] using (le_abs_self _).trans (Scoring.large W hw h hlarge _ zero_le_one ho)
  apply (Scoring.large W hw h hlarge g hC hg).trans
  unfold C
  linarith only [show 0 ≤ (D+1)*q^3*Real.sqrt n*z by positivity]
end Gerzon.SpanBounds
end
