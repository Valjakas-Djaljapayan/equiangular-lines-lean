import Std

/-!
Arithmetic associated with §§5–9 of "Completion of equiangular line
systems near the Gerzon bound". All geometry and spectral hypotheses of
the implications below are explicit. All natural-number subtractions
used for the stated bounds are controlled by lower bounds.
-/
namespace Gerzon.Bounds

def d (q : Nat) := q*q - 2
def cap (m : Nat) := m*(m+1)/2
def D (q : Nat) := cap (d q)
def R (q : Nat) := (q+2)*(q+2)-3
def eps (q : Nat) := if q%3 = 0 then 0 else 1
def L (q : Nat) :=
  if q < 101 then (q*q+1)/2 + eps q else 503*(q*q)/1000

theorem sq_mono {x y : Nat} (h : x ≤ y) : x*x ≤ y*y := Nat.mul_le_mul h h

theorem cap_mono {x y : Nat} (h : x ≤ y) : cap x ≤ cap y :=
  by
    have := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
    unfold cap
    omega

theorem D_mono {x y : Nat} (h : x ≤ y) : D x ≤ D y :=
  cap_mono (Nat.sub_le_sub_right (sq_mono h) 2)

theorem cap_expand (d : Nat) : cap d = (d*d + d)/2 := by
  simp only [cap, Nat.mul_add, Nat.mul_one]

theorem cap_prev (d : Nat) : cap (d-1) = (d*d-d)/2 := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [Nat.add_one_sub_one, cap]
    rw [Nat.add_mul d 1, Nat.one_mul, Nat.add_sub_cancel]

theorem square_odd {q : Nat} (ho : q%2 = 1) : q*q%2 = 1 := by
  rw [Nat.mul_mod, ho]

theorem L_bounds {q : Nat} (hq : 3 ≤ q) (ho : q%2 = 1) :
    q*q+1+2*eps q ≤ 2*L q ∧ L q < d q := by
  have hs : 9 ≤ q*q := sq_mono hq
  have he : eps q ≤ 1 := by unfold eps; split <;> omega
  have hodd := square_odd ho
  unfold L d
  split
  · omega
  · have : 10201 ≤ q*q := sq_mono (by omega : 101 ≤ q)
    omega

theorem L_lt_d {q : Nat} (hq : 3 ≤ q) : L q < d q := by
  have hs : 9 ≤ q*q := sq_mono hq
  have he : eps q ≤ 1 := by unfold eps; split <;> omega
  unfold L d
  split <;> omega

/- §6. These are exactly the numerical inputs of Balla's upper bound
and the relative bound at angle 1/p, with denominators cleared. -/
def balla (n m p : Nat) : Prop := n ≤ D p ∨ n ≤ 2*m
def relative (n m p : Nat) : Prop := m < p*p → n*(p*p-m) ≤ m*(p*p-1)

/-- Monotonicity in both the squared reciprocal angle and the dimension. -/
theorem relative_at {n m p a b : Nat}
    (hr : relative n m p) (hm : m ≤ b) (hab : b < a)
    (hp : a ≤ p*p) (hn : b ≤ n) : n*(a-b) ≤ b*(a-1) := by
  let t := p*p-a
  have hp' : p*p = a+t := by unfold t; omega
  have hh := hr (by omega)
  have hl : a+t-m = (a-b)+t+(b-m) := by omega
  have hright : a+t-1 = a-1+t := by omega
  rw [hp', hl, hright, Nat.mul_add n, Nat.mul_add n, Nat.mul_add m] at hh
  have h₁ := Nat.mul_le_mul_right (a-1) hm
  have h₂ := Nat.mul_le_mul_right t (Nat.le_trans hm hn)
  omega

theorem relative_third {n m p : Nat} (hr : relative n m p)
    (hp : m+3 ≤ p*p) (hn : m ≤ n) : 3*n ≤ m*(m+2) := by
  have h := relative_at hr (Nat.le_refl m) (by omega : m < m+3) hp hn
  rw [show m+3-m = 3 by omega, show m+3-1 = m+2 by omega, Nat.mul_comm n] at h
  exact h

theorem full_span {n m s : Nat} (hs : s ≤ m)
    (hg : n ≤ cap s) (hn : cap (m-1) < n) : s = m := by
  by_cases h : s ≤ m-1
  · have := cap_mono h
    omega
  · omega

theorem angle_localization {n m p : Nat} (hm : 7 ≤ m)
    (hn : cap (m-1) < n) (hb : balla n m p) (hr : relative n m p) :
    p*p = m+2 := by
  have hm2 : 7*m ≤ m*m := Nat.mul_le_mul_right m hm
  rw [cap_prev] at hn
  have hn' : 2*m < n := by omega
  have hsmall : m+2 ≤ p*p := by
    by_cases h : p*p-2 ≤ m-1
    · have hu : D p ≤ cap (m-1) := cap_mono h
      rw [cap_prev] at hu
      unfold balla at hb
      omega
    · omega
  by_cases hlarge : m+3 ≤ p*p
  · have h := relative_third hr hlarge (by omega)
    rw [Nat.mul_add, Nat.mul_comm m 2] at h
    omega
  · omega

/-- The numerical implication of maximality, assuming the extension
theorem has already ruled out a deficiency at most L q. -/
theorem critical_gap {q n : Nat} (hq : 3 ≤ q) (ho : q%2 = 1)
    (h : L q < D q - n) :
    n ≤ D q - L q - 1 ∧ 2*n + 2*eps q ≤ d q * d q - 5 := by
  have hL := (L_bounds hq ho).1
  have hd : d q+2 = q*q := by
    have : 9 ≤ q*q := sq_mono hq
    unfold d
    omega
  unfold D at *
  rw [cap_expand] at h ⊢
  omega

theorem global_gap {n m : Nat} (hm : 7 ≤ m)
    (h : n ≤ cap (m-1) ∨ ∃ q : Nat, 3 ≤ q ∧ q%2=1 ∧
        m = d q ∧ L q < D q - n) :
    n ≤ (m*m-5)/2 := by
  rcases h with h | ⟨q,hq,ho,rfl,h⟩
  · rw [cap_prev] at h
    omega
  · have := (critical_gap hq ho h).2
    omega

theorem two_distance_count {q : Nat} (hq : 3 ≤ q) :
    let r := q*q-3
    D q = r*(r+3)/2+1 := by
  intro r
  have : 9 ≤ q*q := sq_mono hq
  have hd : d q = r+1 := by unfold d r; omega
  unfold D cap
  rw [hd, Nat.add_mul r 1, Nat.one_mul, Nat.mul_add, Nat.mul_one,
    Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm r 3]
  omega

/- §8. The interval argument. -/
theorem R_expand (q : Nat) : R q = q*q + 4*q + 1 := by
  unfold R
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q 2]
  omega

theorem R_upper {q : Nat} (hq : 5 ≤ q) : R q ≤ 2*(q*q) := by
  have := Nat.mul_le_mul_right q hq
  rw [R_expand]
  omega

theorem D_expand {q : Nat} (hq : 3 ≤ q) :
    D q = (q*q*(q*q)+2-3*(q*q))/2 := by
  have hs : 9 ≤ q*q := sq_mono hq
  unfold D cap d
  have hsq : q*q*(q*q) = (q*q-2+2)*(q*q-2+2) := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ q*q)]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at hsq
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem R_product (q : Nat) :
    R q*(R q+2) = q*q*(q*q) + 8*(q*q*q) + 20*(q*q) + 16*q + 3 := by
  rw [R_expand]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [show q*(q*(q*4)) = 4*(q*q*q) by ac_rfl,
      show q*(q*(4*4)) = 16*(q*q) by rw [show 4*4 = 16 by rfl]; ac_rfl,
      show q*(q*2) = 2*(q*q) by ac_rfl,
      show q*(q*(q*8)) = 8*(q*q*q) by ac_rfl,
      show q*(q*20) = 20*(q*q) by ac_rfl]
  omega

theorem interval_cubic {q : Nat} (hq : 19 ≤ q) :
    16*(q*q*q)+55*(q*q)+32*q+3 < q*q*(q*q) := by
  have h1 := Nat.mul_le_mul_right q hq
  have h2 : 16*q + 57 ≤ q*q := by omega
  have h3 := Nat.mul_le_mul_right (q*q) h2
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q (q*q)] at h3
  omega

theorem predecessor_bound {q : Nat} (hq : 5 ≤ q) :
    D (q-2) + q*q < D q := by
  have hq2 : 25 ≤ q*q := sq_mono hq
  have hq' : 9 ≤ (q-2)*(q-2) := sq_mono (by omega : 3 ≤ q-2)
  have h : q*q = (q-2+2)*(q-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ q)]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at h
  have hd : d (q-2) ≤ d q-2 := by unfold d; omega
  have hcap := cap_mono hd
  have hd' : d q + 2 = q*q := by unfold d; omega
  have hsq : d q*d q = (d q-2+2)*(d q-2+2) := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ d q)]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at hsq
  unfold D
  rw [cap_expand (d q-2)] at hcap
  rw [cap_expand (d q)]
  omega

theorem interval_bounds {q : Nat} (hq : 19 ≤ q) :
    2*R q+q*q < D q ∧ D (q-2)+q*q < D q ∧
    R q*(R q+2)+3*(q*q) < 3*D q := by
  have hc := interval_cubic hq
  have hp := predecessor_bound (by omega : 5 ≤ q)
  have hsq : 361 ≤ q*q := sq_mono hq
  have hcu : 19*(q*q) ≤ q*q*q := by
    rw [Nat.mul_comm 19]
    exact Nat.mul_le_mul_left _ hq
  rw [R_product, R_expand, D_expand (by omega : 3 ≤ q)]
  rw [D_expand (by omega : 3 ≤ q)] at hp
  omega

/-- Numeric hypotheses for ambient dimension at most b and line count ≥ N. -/
def interval_data (q b N : Nat) : Prop :=
  2*b < N ∧ D (q-2) < N ∧ b < (q+2)*(q+2) ∧
  b*((q+2)*(q+2)-1) < N*((q+2)*(q+2)-b)

theorem interval_data_large {q : Nat} (hq : 19 ≤ q) :
    interval_data q (R q) (D q-L q) := by
  obtain ⟨h₁,h₂,h₃⟩ := interval_bounds hq
  have hL := L_lt_d (by omega : 3 ≤ q)
  unfold d at hL
  have hsq : 441 ≤ (q+2)*(q+2) := sq_mono (by omega : 21 ≤ q+2)
  have ha : (q+2)*(q+2) = R q+3 := by unfold R; omega
  unfold interval_data
  rw [ha, show R q+3-1 = R q+2 by omega, show R q+3-R q = 3 by omega,
      Nat.mul_comm (D q-L q) 3]
  omega

theorem interval_data_small :
    interval_data 7 75 (D 7-1) ∧ interval_data 9 116 (D 9-1) ∧
    interval_data 13 221 (D 13-1) := by
  unfold interval_data
  decide

theorem interval_localization {n m p q b N : Nat}
    (h : interval_data q b N) (hm : m ≤ b) (hn : N ≤ n)
    (hp : p%2 = 1) (hq : q%2 = 1)
    (hb : balla n m p) (hr : relative n m p) :
    p = q ∧ n ≤ D q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hballa : n ≤ D p := by unfold balla at hb; omega
  have hpq : p = q := by
    by_cases hsmall : p ≤ q-2
    · have := D_mono hsmall
      omega
    by_cases hlarge : q+2 ≤ p
    · have hu := relative_at hr hm h₃ (sq_mono hlarge) (by omega)
      have hl := Nat.mul_le_mul_right ((q+2)*(q+2)-b) hn
      omega
    omega
  exact ⟨hpq, hpq ▸ hballa⟩

theorem interval_large {n m p q : Nat} (hq : 19 ≤ q)
    (hm : m ≤ R q) (hn : D q-L q ≤ n) (hp : p%2=1) (ho : q%2=1)
    (hb : balla n m p) (hr : relative n m p) : p = q ∧ n ≤ D q :=
  interval_localization (interval_data_large hq) hm hn hp ho hb hr

/-- For any fixed natural upper bound C on the constant of the span
theorem, q ≥ 3 C + 101 suffices for its deficiency condition. -/
theorem span_threshold {q C : Nat} (hq : 3*C+101 ≤ q) :
    R q ≤ 2*(q*q) ∧ L q + C*q ≤ q*q := by
  refine ⟨R_upper (by omega), ?_⟩
  have h := Nat.mul_le_mul_right q (by omega : 3*C ≤ q)
  rw [Nat.mul_assoc] at h
  unfold L
  split <;> omega

/-- Last comparison of §8 for positive z after clearing denominators. -/
theorem final_trace_bound {r q z C : Nat} (hz : 0 < z) (hq : 0 < q)
    (h : (r-3)*q*z ≤ 2*(q*q-1)*(C*z)) : r ≤ 2*q*C+3 := by
  have hu := Nat.mul_le_mul_right (C*z) (Nat.mul_le_mul_left 2
      (by omega : q*q-1 ≤ q*q))
  have h' := Nat.le_trans h hu
  rw [← Nat.mul_assoc _ C z] at h'
  have h'' := Nat.le_of_mul_le_mul_right h' hz
  rw [← Nat.mul_assoc 2, Nat.mul_assoc (2*q), Nat.mul_comm q C,
    ← Nat.mul_assoc (2*q)] at h''
  have := Nat.le_of_mul_le_mul_right h'' hq
  omega
/- §7. Integer consequences of the principal minors of B+I. -/
theorem odd_sign {x : Int} (ho : x%2 = 1) (h : x*x < 4) :
    x = 1 ∨ x = -1 := by
  by_cases hx : 2 ≤ x
  · have h' := Int.mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ x)
    omega
  by_cases hx' : 2 ≤ -x
  · have h' := Int.mul_le_mul_of_nonneg_right hx' (by omega : 0 ≤ -x)
    rw [Int.neg_mul_neg] at h'
    omega
  omega

theorem sign_product {x y z : Int}
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hz : z=1 ∨ z= -1)
    (hp : 0 < 2+2*x*y*z) : x = y*z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> omega

/-- The index type need not be finite. The hypotheses h2 and h3 are the
strict inequalities for the 2×2 and 3×3 principal minors after expansion. -/
theorem sign_outer_product {ι : Type} (B : ι → ι → Int) (base : ι)
    (hsym : ∀ i j, B i j = B j i)
    (hdiag : ∀ i, B i i = 1)
    (ho : ∀ i j, i ≠ j → B i j % 2 = 1)
    (h2 : ∀ i j, i ≠ j → B i j * B i j < 4)
    (h3 : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
       0 < 2 + 2 * B i j * B j k * B k i) :
    ∃ e : ι → Int, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ i j, B i j = e i * e j := by
  have hb (i j : ι) : B i j = 1 ∨ B i j = -1 := by
    by_cases hij : i=j
    · exact Or.inl (hij ▸ hdiag j)
    · exact odd_sign (ho i j hij) (h2 i j hij)
  refine ⟨fun i => B i base, fun i => hb i base, ?_⟩
  intro i j
  change B i j = B i base * B j base
  by_cases hij : i=j
  · subst j
    rw [hdiag]
    rcases hb i base with h | h <;> rw [h] <;> decide
  by_cases hj : j=base
  · subst j
    rw [hdiag, Int.mul_one]
  by_cases hi : base=i
  · subst i
    rw [hdiag, Int.one_mul, hsym]
  have he := sign_product (hb i j) (hb j base) (hb base i)
    (h3 i j base hij hj hi)
  rw [hsym base i, Int.mul_comm] at he
  exact he

theorem odd_square_mod_eight {q : Nat} (ho : q%2 = 1) : q*q % 8 = 1 := by
  rw [Nat.mul_mod]
  have h : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
  rcases h with h | h | h | h <;> rw [h]

theorem hole_parity {q n c : Nat} (ho : q%2 = 1)
    (hc : 2*c+1=q*q) (hn : n+1=(q*q-2)*c) :
    (q*c)%2 = 0 ∧ n%2 = 1 := by
  have hs := odd_square_mod_eight ho
  have hc' : c%2 = 0 := by omega
  have he : (q*q-2)*c%2 = 0 := by rw [Nat.mul_mod, hc', Nat.mul_zero]
  constructor
  · rw [Nat.mul_mod, hc', Nat.mul_zero]
  · omega

/-- q n = η + q c t. Eliminating the two possibilities for η gives
the rank t+1, where t is the multiplicity of the eigenvalue q c. -/
theorem hole_multiplicity {q n c t η : Nat} (hq : 5 ≤ q)
    (hc : 2*c+1=q*q) (hn : n+1=(q*q-2)*c)
    (heta : η=q ∨ η+q=q*c) (ht : q*n=η+q*c*t) :
    η + q = q*c ∧ t+1=q*q-2 := by
  have hsq : 25 ≤ q*q := Nat.mul_le_mul hq hq
  have hc' : 2 < c := by omega
  rw [Nat.mul_assoc] at ht
  rcases heta with h | h
  · rw [h] at ht
    have he : q*n=q*(1+c*t) := by rw [Nat.mul_add, Nat.mul_one, ht]
    have hh := Nat.mul_left_cancel (by omega : 0 < q) he
    have hprod : c*(q*q-2) = c*t+2 := by rw [Nat.mul_comm c (q*q-2)]; omega
    have hlt : c*t < c*(q*q-2) := by omega
    have hle : t+1 ≤ q*q-2 := Nat.lt_of_mul_lt_mul_left hlt
    have hl := Nat.mul_le_mul_left c hle
    rw [Nat.mul_add, Nat.mul_one] at hl
    omega
  · have he : q*(n+1)=q*(c*(t+1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add c t, Nat.mul_one, Nat.mul_add q]
      omega
    have hh := Nat.mul_left_cancel (by omega : 0 < q) he
    rw [hn, Nat.mul_comm (q*q-2)] at hh
    exact ⟨h, (Nat.mul_left_cancel (by omega : 0 < c) hh).symm⟩

theorem hole_parameters {q : Nat} (hq : 5 ≤ q) (ho : q%2=1) :
    let n := D q-1
    let c := (q*q-1)/2
    2*c+1 = q*q ∧ n+1 = (q*q-2)*c ∧ (q*c)%2 = 0 ∧ n%2 = 1 := by
  intro n c
  have hs := square_odd ho
  have hsq := sq_mono hq
  have hc : 2*c+1 = q*q := by unfold c; omega
  have hi : d q+1 = 2*c := by unfold d; omega
  have hp : 0 < (q*q-2)*c := Nat.mul_pos (by omega) (by omega)
  have hn : n+1 = (q*q-2)*c := by
    unfold n D cap
    rw [hi, Nat.mul_left_comm (d q) 2]
    unfold d
    omega
  exact ⟨hc,hn,hole_parity ho hc hn⟩

/- §9. Tables and the elementary hypotheses of the exclusion criteria.
Use 2 * 2 * 3, etc., so the displayed factorizations are checked as well. -/
def M (q : Nat) := ((q-1)/2)*((q-1)/2+1)

def row (q dim Mval ell prev gap : Nat) : Prop :=
  d q = dim ∧ M q = Mval ∧ L q = ell ∧ D q-1 = prev ∧ D q-L q-1 = gap

theorem critical_table :
    row 7 47 (2*2*3) 26 1127 1101 ∧
    row 9 79 (2*2*5) 41 3159 3118 ∧
    row 13 167 (2*3*7) 86 14027 13941 ∧
    row 21 439 (2*5*11) 221 96579 96358 ∧
    row 33 1087 (2*2*2*2*17) 545 591327 590782 ∧
    row 177 31327 (2*2*2*11*89) 15758 490706127 490690369 ∧
    row 193 37247 (2*2*2*2*2*3*97) 18736 693688127 693669391 ∧
    row 201 40399 (2*2*5*5*101) 20321 816059799 816039478 ∧
    row 337 113567 (2*2*2*3*7*13*13) 57125 6448788527 6448731402 := by
  unfold row
  decide

def relative_endpoint (q b a : Nat) : Prop :=
  b*((q+2)*(q+2)-1) = a*((q+2)*(q+2)-b) ∧ a < D q-1 ∧ b ≤ R q

theorem interval_table :
    relative_endpoint 7 75 1000 ∧ relative_endpoint 9 116 2784 ∧
    relative_endpoint 13 221 12376 ∧
    D 7-2 = 1126 ∧ D 9-2 = 3158 ∧ D 13-2 = 14026 ∧
    R 21 = 526 ∧ D 21-2 = 96578 ∧ R 33 = 1222 ∧ D 33-2 = 591326 := by
  unfold relative_endpoint
  decide

/-- The tests actually check all integers in the indicated congruence
classes (all odd ones in case 2), including every relevant prime. -/
def excluded1 (p : Nat) : Prop := 7 ≤ p ∧ p%4=3
def excluded2 (p : Nat) : Prop := 5 ≤ p ∧ p%2=1 ∧ p%12 ≠ 1
instance (p : Nat) : Decidable (excluded1 p) := by unfold excluded1; infer_instance
instance (p : Nat) : Decidable (excluded2 p) := by unfold excluded2; infer_instance

def square_test (f : Nat → Prop) [DecidablePred f] (m N : Nat) :=
  (List.range N).all (fun p => decide (f p → m%(p*p) ≠ 0))

theorem test_suffices (f : Nat → Prop) [DecidablePred f] {m N : Nat}
    (hm : 0 < m) (hb : m < N*N) (ht : square_test f m N = true) :
    ∀ p, f p → m%(p*p) ≠ 0 := by
  intro p hp
  by_cases h : p < N
  · exact of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_range.mpr h)) hp
  have := sq_mono (by omega : N ≤ p)
  rw [Nat.mod_eq_of_lt (by omega : m < p*p)]
  omega

def xu1 (q : Nat) : Prop :=
  let m := (q-1)/2
  q = 2*m+1 ∧ 0 < m ∧ m%2 = 0 ∧ M q%64 ≠ 0 ∧
  m%3 = 1 ∧ ∀ p, excluded1 p → M q%(p*p) ≠ 0

def xu2 (q : Nat) : Prop :=
  let m := (q-1)/2
  q = 2*m+1 ∧ 0 < m ∧ m%2 = 0 ∧ M q%64 ≠ 0 ∧
  m%3 = 0 ∧ M q%3=0 ∧ M q%9 ≠ 0 ∧ ∀ p, excluded2 p → M q%(p*p) ≠ 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem xu_table_conditions :
    xu1 33 ∧ xu1 177 ∧ xu1 201 ∧ xu2 193 ∧ xu2 337 := by
  unfold xu1 xu2
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩⟩
  · exact test_suffices excluded1 (N := 17) (by decide) (by decide) (by decide)
  · exact test_suffices excluded1 (N := 89) (by decide) (by decide) (by decide)
  · exact test_suffices excluded1 (N := 101) (by decide) (by decide) (by decide)
  · exact test_suffices excluded2 (N := 97) (by decide) (by decide) (by decide)
  · exact test_suffices excluded2 (N := 169) (by decide) (by decide) (by decide)
