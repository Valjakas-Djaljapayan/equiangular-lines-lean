import Std

/-!
Arithmetic parts of §§10–11 of "Completion of equiangular line systems near
the Gerzon bound". Every auxiliary geometric or analytic input is an explicit
theorem argument. All bounds involving fractions are cross multiplied.
-/

namespace Gerzon.Congruences

/-- §10.5, last step. The two independently obtained lower bounds for
the rank imply the claimed bound regardless of the intermediate rank ℓ. -/
theorem mixed_rank_floor {s t ℓ r : Nat}
    (h₁ : (s - ℓ) * (t - ℓ) ≤ r) (h₂ : ℓ * ℓ / 4 ≤ r) :
    min s t * min s t / 9 ≤ r := by
  by_cases h : 3 * ℓ ≤ 2 * min s t
  · have hs : min s t ≤ (s - ℓ) * 3 := by omega
    have ht : min s t ≤ 3 * (t - ℓ) := by omega
    have hw := Nat.mul_le_mul hs ht
    rw [Nat.mul_assoc, ← Nat.mul_assoc 3, Nat.mul_comm (s - ℓ),
      Nat.mul_assoc, Nat.mul_comm (t - ℓ) (s - ℓ)] at hw
    omega
  · have hh : 2 * min s t ≤ 3 * ℓ := by omega
    have hw := Nat.mul_le_mul hh hh
    rw [Nat.mul_assoc, ← Nat.mul_assoc (min s t), Nat.mul_comm (min s t) 2,
        Nat.mul_assoc 2, ← Nat.mul_assoc 2 2,
        Nat.mul_assoc 3, ← Nat.mul_assoc ℓ, Nat.mul_comm ℓ 3,
        Nat.mul_assoc 3, ← Nat.mul_assoc 3 3] at hw
    omega

theorem covering_reduction {d n u s t ℓ r : Nat}
    (hRadical : r + n ≤ d * (d + 1) / 2 + u + 1)
    (h₁ : (s - ℓ) * (t - ℓ) ≤ r) (h₂ : ℓ * ℓ / 4 ≤ r) :
    min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1 :=
  Nat.le_trans (Nat.add_le_add_right (mixed_rank_floor h₁ h₂) n) hRadical

/-- §10.1, dimension/support calculation. -/
theorem support_estimate {s d j b : Nat}
    (hj : j ≤ d) (h : s * (d + 2) ≤ (d - j) * (s + b)) :
    s * (j + 2) ≤ (d - j) * b := by
  rw [Nat.mul_add, Nat.mul_add (d - j), Nat.mul_comm (d - j) s] at h
  have hw : s * d = s * (d - j) + s * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  rw [Nat.mul_add]
  omega

theorem hyperplane_estimate {s d b D : Nat}
    (hd : 1 ≤ d) (hb : 0 < b) (hD : 2 * D = d * b)
    (h : s * (d + 2) ≤ (d - 1) * (s + b)) : 3 * s < 2 * D := by
  have h₁ := support_estimate hd h
  have h₂ := Nat.mul_lt_mul_of_pos_right (show d - 1 < d by omega) hb
  rw [Nat.mul_comm s] at h₁
  omega

/-- §10.2, the nonzero-diagonal branch after combining the two estimates
for the same scaled trace. -/
theorem diagonal_nonzero_gap {n D k : Nat}
    (h : n + k = D)
    (traceComparison : 2 * n * D < 45 * k * n) : 24 * n ≤ 23 * D := by
  rw [Nat.mul_assoc, Nat.mul_comm n D, ← Nat.mul_assoc] at traceComparison
  have := Nat.lt_of_mul_lt_mul_right traceComparison
  omega

/-- §10.2, the zero-diagonal branch. Here n - M < D/2 and
2M/(9D) < 2k/D are written without division. -/
theorem diagonal_zero_gap {n D k M : Nat}
    (h : n + k = D) (hM : 2 * n < D + 2 * M)
    (traceComparison : M < 9 * k) : 24 * n ≤ 23 * D := by omega

/-- §10.3, counting ordered entries. Distinct rows force a contradiction to
the 7% bound. R is the number of rows differing from the selected row and
E counts all entries different from c. -/
theorem rank_one_count {R E n : Nat}
    (hR : 8 * n < 25 * R) (hdiff : R * n < 4 * E)
    (hE : 100 * E < 7 * (n * n)) : False := by
  have hw := Nat.mul_le_mul_right n (Nat.le_of_lt hR)
  rw [Nat.mul_assoc, Nat.mul_assoc 25] at hw
  omega

/-- §10.3, the two signs occur frequently. -/
theorem sign_counts {P N n a : Nat}
    (hn : 7000 < n) (ha : 10 * a < n)
    (hs : P + N + n = n * n) (hP : P ≤ N + n * a) (hN : N ≤ P + n * a) :
    2 * (n * n) < 5 * P ∧ 2 * (n * n) < 5 * N := by
  have hsmall := Nat.mul_le_mul_left n (Nat.le_of_lt ha)
  rw [← Nat.mul_assoc, Nat.mul_comm n 10, Nat.mul_assoc] at hsmall
  have hlarge := Nat.mul_le_mul_right n (show 7000 ≤ n by omega)
  omega

/-- §10.3, (1/(30·(7/10)^2) + 1/n) < 7/100 for n > 7000,
multiplied by the common denominator. -/
theorem sparse_count {n E Eoff : Nat}
    (hn : 7000 < n) (hd : E ≤ Eoff + n) (hoff : 147 * Eoff < 10 * (n * n)) :
    100 * E < 7 * (n * n) := by
  have hlarge := Nat.mul_le_mul_right n (show 7000 ≤ n by omega)
  omega

/-! §10.3. The elementary definition below uses the prime-divisor
property on ℤ, so there is no dependence on a particular prime API. -/

def primeDivisor (p : Int) : Prop :=
  2 ≤ p ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

theorem cancel_prime_power {p a x : Int} (hp : primeDivisor p)
    (ha : ¬ p ∣ a) (e : Nat) (h : p ^ e ∣ a * x) : p ^ e ∣ x := by
  induction e generalizing x with
  | zero => rw [Int.pow_zero]; exact Int.one_dvd x
  | succ e ih =>
    rw [Int.pow_succ] at h ⊢
    have hpx := (hp.2 a x (Int.dvd_trans (Int.dvd_mul_left (p ^ e) p) h)).resolve_left ha
    obtain ⟨y, hy⟩ := hpx
    rw [hy] at h ⊢
    obtain ⟨z, hz⟩ := h
    rw [Int.mul_left_comm a, Int.mul_comm (p ^ e), Int.mul_assoc] at hz
    have hzero : p ≠ 0 := by have := hp.1; omega
    have hred := Int.eq_of_mul_eq_mul_left hzero hz
    obtain ⟨u, hu⟩ := ih (x := y) ⟨z, hred⟩
    exact ⟨u, by rw [hu, Int.mul_comm (p ^ e) p, Int.mul_assoc]⟩

theorem consecutive_prime_power {p c : Int} (hp : primeDivisor p)
    (e : Nat) (h : p ^ e ∣ c * (c + 1)) : p ^ e ∣ c ∨ p ^ e ∣ c + 1 := by
  by_cases hc : p ∣ c
  · have hne : ¬ p ∣ c + 1 := by
      intro h'
      have hd := Int.dvd_sub h' hc
      rw [show c + 1 - c = 1 by omega] at hd
      have := Int.le_of_dvd (by decide : (0 : Int) < 1) hd
      have := hp.1
      omega
    rw [Int.mul_comm] at h
    exact Or.inl (cancel_prime_power hp hne e h)
  exact Or.inr (cancel_prime_power hp hc e h)

/-- If p is an odd prime, the only square roots of unity modulo p^e are
±1, including for nonprimitive residues in the input. -/
theorem signs_mod_odd_power {p x : Int} (hp : primeDivisor p)
    (hodd : 2 < p) (e : Nat) (h : p ^ e ∣ x * x - 1) :
    p ^ e ∣ x - 1 ∨ p ^ e ∣ x + 1 := by
  have hmul : x * x - 1 = (x - 1) * (x + 1) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  rw [hmul] at h
  by_cases hx : p ∣ x - 1
  · have hne : ¬ p ∣ x + 1 := by
      intro h'
      have hd := Int.dvd_sub h' hx
      rw [show x + 1 - (x - 1) = 2 by omega] at hd
      have := Int.le_of_dvd (by decide : (0 : Int) < 2) hd
      omega
    rw [Int.mul_comm] at h
    exact Or.inl (cancel_prime_power hp hne e h)
  exact Or.inr (cancel_prime_power hp hx e h)

/-- Algebraic elimination of β and n from the rank-one eigenvalue equations.
Here λ = a - t, b = q² - 1 and c = qt - k. -/
theorem eliminate_eigenvalue {a q b k c t β n : Int}
    (hb : b = q * q - 1) (ha : 2 * a = q * b)
    (hn : 2 * n = (q * q - 2) * b - 2 * k)
    (hc : c = q * t - k)
    (hβ : β - (a - t) = q * c - 2 * t)
    (hL : β * (β - (a - t)) = c * n) :
    b * (c * (c + 1)) = t * (4 * q * c - 6 * t + b * q) := by
  have htwoβ : 2 * β = q * b + 2 * q * c - 6 * t := by
    rw [Int.mul_assoc]; omega
  have hk : k = q * t - c := by omega
  have hmain : (2 * β) * (β - (a - t)) = c * (2 * n) := by
    rw [Int.mul_assoc, hL, Int.mul_left_comm]
  rw [htwoβ, hβ, hn, hk, hb] at hmain
  rw [hb]
  have two : (2 : Int) = 1 + 1 := by decide
  have four : (4 : Int) = 2 + 2 := by decide
  have six : (6 : Int) = 4 + 2 := by decide
  simp only [six, four, two, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one,
    Int.one_mul, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm] at hmain ⊢
  omega

/-- §10.3, from the eigenvalue equations to the precise deficiency.
The condition p ∤ b is the coprimality condition for p^e with e ≥ 1.
The upper bound on t is the relaxed estimate t ≤ a/64 + m/2. -/
theorem rank_one_deficiency {a q b k c t β n p m : Int} {e : Nat}
    (hq : 11 ≤ q) (hp : primeDivisor p) (hm : m = p ^ e) (hcop : ¬ p ∣ b)
    (hb : b = q * q - 1) (ha : 2 * a = q * b)
    (hn : 2 * n = (q * q - 2) * b - 2 * k)
    (hc : c = q * t - k)
    (hβ : β - (a - t) = q * c - 2 * t)
    (hL : β * (β - (a - t)) = c * n)
    (ht : m ∣ t) (htb : 64 * t ≤ a + 32 * m)
    (hc₀ : c ≠ 0) (hc₁ : -m < 2 * c) (hc₂ : 2 * c < m) :
    c = -1 ∧ t = 0 ∧ k = 1 ∧ β = a - q := by
  have heq := eliminate_eigenvalue hb ha hn hc hβ hL
  have hdiv : p ^ e ∣ b * (c * (c + 1)) := by
    rw [← hm, heq]
    exact Int.dvd_trans ht (Int.dvd_mul_right t _)
  have hchoice := consecutive_prime_power hp e (cancel_prime_power hp hcop e hdiv)
  rw [← hm] at hchoice
  have hcneg : c = -1 := by
    cases hchoice with
    | inl h =>
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    | inr h =>
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
  rw [hcneg, show (-1 : Int) + 1 = 0 by decide, Int.mul_zero, Int.mul_zero,
      Int.mul_neg_one, Int.mul_comm b q] at heq
  have htzero : t = 0 := by
    cases Int.mul_eq_zero.mp heq.symm with
    | inl h => exact h
    | inr h =>
      have hsq := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ q by omega)
      have hbq := Int.mul_le_mul_of_nonneg_left (show 120 ≤ b by omega) (show 0 ≤ q by omega)
      have hpos : 0 < t := by omega
      have hmt := Int.le_of_dvd hpos ht
      omega
  rw [htzero, Int.mul_zero] at hc
  rw [hcneg, Int.mul_neg_one] at hβ
  omega

private theorem dvd_times {m a : Int} (h : m ∣ a) (b : Int) : m ∣ a * b :=
  Int.dvd_trans h (Int.dvd_mul_right a b)

private theorem cancel_dvd_left {p m x : Int} (hp : p ≠ 0)
    (h : p * m ∣ p * x) : m ∣ x := by
  obtain ⟨y, hy⟩ := h
  rw [Int.mul_assoc] at hy
  exact ⟨y, Int.eq_of_mul_eq_mul_left hp hy⟩

private theorem factor_sign {p a x : Int} (hp : primeDivisor p)
    (hodd : 2 < p) (ha : ¬p ∣ a) (e : Nat) (h : p ^ e ∣ x * x - a * a) :
    p ^ e ∣ x - a ∨ p ^ e ∣ x + a := by
  have hmul : x * x - a * a = (x - a) * (x + a) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a x]
    omega
  rw [hmul] at h
  by_cases hx : p ∣ x - a
  · have hne : ¬ p ∣ x + a := by
      intro h'
      have hd := Int.dvd_sub h' hx
      rw [show x + a - (x - a) = 2 * a by omega] at hd
      have htwo := (hp.2 2 a hd).resolve_right ha
      have := Int.le_of_dvd (by decide : (0 : Int) < 2) htwo
      omega
    rw [Int.mul_comm] at h
    exact Or.inl (cancel_prime_power hp hne e h)
  exact Or.inr (cancel_prime_power hp hx e h)

/-- Pivot argument at positive exponent when at least one entry is a unit. -/
private theorem switch_pivot {ι : Type} {p : Int} (hp : primeDivisor p)
    (hodd : 2 < p) (e : Nat) (A : ι → ι → Int)
    (hr : ∀ i j k l, A i j * A k l = A i l * A k j)
    (hs : ∀ i j, p ^ (e+1) ∣ A i j - A j i)
    (hd : ∀ i j, p ^ (e+1) ∣ A i i - A j j)
    (i j : ι) (hunit : ¬p ∣ A i j) :
    ∃ c : Int, ∃ s : ι → Int, (∀ u, s u = 1 ∨ s u = -1) ∧
      ∀ u v, p ^ (e+1) ∣ A u v - s u * s v * c := by
  have hpi : ¬p ∣ A i i := by
    intro h
    have hprod := dvd_times h (A j j)
    rw [hr] at hprod
    have hji := (hp.2 _ _ hprod).resolve_left hunit
    have hpow : p ∣ p ^ (e+1) := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_left _ _
    have hx := Int.dvd_add (Int.dvd_trans hpow (hs i j)) hji
    rw [Int.sub_add_cancel] at hx
    exact hunit hx
  have hsq (u : ι) : p ^ (e+1) ∣ A i u * A i u - A i i * A i i := by
    have h₁ := dvd_times (hs i u) (A i u)
    have h₂ := dvd_times (hd u i) (A i i)
    rw [Int.sub_mul, Int.mul_comm (A u i), hr i u u i] at h₁
    rw [Int.sub_mul, Int.mul_comm (A u u)] at h₂
    have h := Int.dvd_add h₁ h₂
    rw [show A i u * A i u - A i i * A u u + (A i i * A u u - A i i * A i i) =
             A i u * A i u - A i i * A i i by omega] at h
    exact h
  let s : ι → Int := fun u => if p ^ (e+1) ∣ A i u - A i i then 1 else -1
  have hsrow (u : ι) : p ^ (e+1) ∣ A i u - s u * A i i := by
    have h := factor_sign hp hodd hpi (e+1) (hsq u)
    unfold s
    split
    · rw [Int.one_mul]; assumption
    · rw [Int.neg_one_mul, Int.sub_neg]
      exact h.resolve_left (by assumption)
  refine ⟨A i i, s, fun u => ?_, fun u v => ?_⟩
  · unfold s; split <;> simp
  have hscol := Int.dvd_add (hs u i) (hsrow u)
  rw [show A u i - A i u + (A i u - s u * A i i) = A u i - s u * A i i by omega] at hscol
  apply cancel_prime_power hp hpi
  have h := Int.dvd_add (dvd_times hscol (A i v)) (dvd_times (hsrow v) (s u * A i i))
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (A i v) (s u * A i i),
      ← hr u v i i, Int.mul_comm (A u v) (A i i)] at h
  have heq : s v * A i i * (s u * A i i) = A i i * (s u * s v * A i i) := by ac_rfl
  rw [heq] at h
  rw [Int.mul_sub]
  have hx : A i i * A u v - s u * A i i * A i v +
          (s u * A i i * A i v - A i i * (s u * s v * A i i)) =
          A i i * A u v - A i i * (s u * s v * A i i) := by omega
  rw [hx] at h
  exact h

/-- §10.3. A rank-at-most-one integer array symmetric with constant
diagonal modulo an odd prime power becomes constant modulo that power
after switching signs. The low rank is expressed by zero 2×2 minors. -/
theorem switch_rank_one {ι : Type} {p : Int} (hp : primeDivisor p)
    (hodd : 2 < p) (e : Nat) (A : ι → ι → Int)
    (hr : ∀ i j k l, A i j * A k l = A i l * A k j)
    (hs : ∀ i j, p ^ e ∣ A i j - A j i)
    (hd : ∀ i j, p ^ e ∣ A i i - A j j) :
    ∃ c : Int, ∃ s : ι → Int, (∀ u, s u = 1 ∨ s u = -1) ∧
      ∀ u v, p ^ e ∣ A u v - s u * s v * c := by
  classical
  induction e generalizing A with
  | zero =>
    refine ⟨0, fun _ => 1, fun _ => Or.inl rfl, fun u v => ?_⟩
    rw [Int.pow_zero]; exact Int.one_dvd _
  | succ e ih =>
    by_cases hu : ∃ i j, ¬p ∣ A i j
    · obtain ⟨i, j, hu⟩ := hu
      exact switch_pivot hp hodd e A hr hs hd i j hu
    have hdiv (i j : ι) : p ∣ A i j := Classical.byContradiction (fun h => hu ⟨i, j, h⟩)
    let B : ι → ι → Int := fun i j => Classical.choose (hdiv i j)
    have hB (i j : ι) : A i j = p * B i j := Classical.choose_spec (hdiv i j)
    have hpn : p ≠ 0 := by omega
    have hrB (i j k l : ι) : B i j * B k l = B i l * B k j := by
      have h := hr i j k l
      simp only [hB] at h
      have hpp : p * p ≠ 0 := by
        intro h'
        exact (Int.mul_eq_zero.mp h').elim hpn hpn
      apply Int.eq_of_mul_eq_mul_left hpp
      rw [show p * p * (B i j * B k l) = p * B i j * (p * B k l) by ac_rfl,
          show p * p * (B i l * B k j) = p * B i l * (p * B k j) by ac_rfl]
      exact h
    have hsB (i j : ι) : p ^ e ∣ B i j - B j i := by
      have h := hs i j
      rw [Int.pow_succ, Int.mul_comm (p^e), hB, hB, ← Int.mul_sub] at h
      exact cancel_dvd_left hpn h
    have hdB (i j : ι) : p ^ e ∣ B i i - B j j := by
      have h := hd i j
      rw [Int.pow_succ, Int.mul_comm (p^e), hB, hB, ← Int.mul_sub] at h
      exact cancel_dvd_left hpn h
    obtain ⟨c, s, hsign, hcong⟩ := ih B hrB hsB hdB
    refine ⟨p * c, s, hsign, fun u v => ?_⟩
    obtain ⟨z, hz⟩ := hcong u v
    refine ⟨z, ?_⟩
    rw [hB, Int.mul_left_comm (s u * s v), ← Int.mul_sub, hz,
        Int.pow_succ, Int.mul_comm (p ^ e) p, Int.mul_assoc]

/-- §10.4, the arithmetic fact about two consecutive squares. -/
theorem consecutive_squares {u v : Nat} (h : u * u + 1 = v * v) :
    u = 0 ∧ v = 1 := by
  have huv : u < v := by
    apply Nat.lt_of_not_ge
    intro h'
    have hh := Nat.mul_le_mul h' h'
    omega
  have hh := Nat.mul_le_mul (show u + 1 ≤ v from huv) (show u + 1 ≤ v from huv)
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hh
  have hu : u = 0 := by omega
  have hv : v ≤ v * v := by
    simpa using Nat.mul_le_mul_left v (show 1 ≤ v by omega)
  subst u
  omega

/-! §11.1. S d n means a system with actual span d and size n exists.
C q d n restricts this to the common cosine 1/q. The definitions below
use reciprocal-integer witnesses for the positive uniform gaps. -/

def ambient (S : Nat → Nat → Prop) (d n : Nat) : Prop :=
  ∃ r, r ≤ d ∧ S r n

def globalGap (S : Nat → Nat → Prop) : Prop :=
  ∃ K d₀ : Nat, 2 ≤ K ∧ ∀ d n : Nat, d₀ ≤ d → ambient S d n →
    K * (2 * n) + d * d ≤ K * (d * d)

def windowGap (C : Nat → Nat → Nat → Prop) : Prop :=
  ∃ E q₀ : Nat, 2 ≤ E ∧ ∀ q d n : Nat, q₀ ≤ q → 3 ≤ q → q % 2 = 1 →
    C q d n → ∀ m : Nat, q * q = m + 2 → m ≤ d → E * d ≤ E * m + m →
    E * (2 * n) + m * (m + 1) ≤ E * (m * (m + 1))

private theorem expand_sq {d m E : Nat} (he : 1 ≤ E)
    (h : E * d ≤ E * m + m) : E * (d * d) ≤ E * (m * m) + 3 * (m * m) := by
  have h₁ := Nat.mul_le_mul_right d h
  have h₂ := Nat.mul_le_mul_right m h
  have hd : d ≤ m + m := by
    have hw := Nat.mul_le_mul_right m he
    rw [Nat.one_mul] at hw
    have hx : E * d ≤ E * (m + m) := by rw [Nat.mul_add]; omega
    exact Nat.le_of_mul_le_mul_left hx he
  have h₃ := Nat.mul_le_mul_left m hd
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc E m] at h₁
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d m, Nat.mul_assoc E m] at h₂
  rw [Nat.mul_add] at h₃
  omega

theorem global_to_window {S : Nat → Nat → Prop} {C : Nat → Nat → Nat → Prop}
    (restrict : ∀ q d n, C q d n → S d n)
    (hg : globalGap S) : windowGap C := by
  obtain ⟨K, d₀, hK, hall⟩ := hg
  refine ⟨8 * K, d₀ + 2, by omega, ?_⟩
  intro q d n hq h3 _hc hc m hq2 hm hd
  have hqq : q ≤ q * q := by
    simpa using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  have hs := hall d n (by omega) ⟨d, Nat.le_refl d, restrict q d n hc⟩
  have hsq := expand_sq (by omega : 1 ≤ 8 * K) hd
  have hmm := Nat.mul_le_mul hm hm
  have hKm := Nat.mul_le_mul_right m hK
  rw [Nat.mul_add m m, Nat.mul_one, Nat.mul_add (8 * K) (m * m)]
  simp only [Nat.mul_assoc] at hsq ⊢
  omega

/-- Trace inequality in the regime q² ≥ d + 3. -/
theorem trace_above {m d n : Nat}
    (h : d < m) (htr : n * (m + 2) ≤ d * (n + (m + 1))) :
    3 * n ≤ d * (d + 2) := by
  by_cases hn : d ≤ n
  · have hw := Nat.mul_le_mul_right (m - (d + 1)) hn
    have hh : m = (m - (d + 1)) + (d + 1) := by omega
    rw [hh, Nat.mul_add, Nat.mul_add d n, Nat.mul_add d _ 1,
        Nat.mul_add d _ (d + 1), Nat.mul_add n _ (d + 1),
        Nat.mul_add n d, Nat.mul_comm n d, Nat.mul_add d d, Nat.mul_one, Nat.mul_one] at htr
    rw [Nat.mul_add]
    omega
  · have hw := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
    rw [Nat.one_mul] at hw
    rw [Nat.mul_add]
    omega

private theorem reverse_gap {E d n : Nat} (hd : 2 * E ≤ d)
    (h : E * (2 * n) + d * d ≤ E * (d * d) + E * d) :
    (2 * E) * (2 * n) + d * d ≤ (2 * E) * (d * d) := by
  have hw := Nat.mul_le_mul_right d hd
  rw [Nat.mul_assoc] at hw
  rw [Nat.mul_assoc, Nat.mul_assoc 2 E]
  omega

private theorem easy_gap {E d n : Nat} (he : 2 ≤ E) (hd : 16 ≤ d)
    (h : 3 * n ≤ d * (d + 2)) :
    (2 * E) * (2 * n) + d * d ≤ (2 * E) * (d * d) := by
  have hw := Nat.mul_le_mul_right d hd
  rw [Nat.mul_add] at h
  have hx : 4 * (2 * n) ≤ 3 * (d * d) := by omega
  have hy := Nat.mul_le_mul_left (2 * E) hx
  have hz := Nat.mul_le_mul_right (d * d) he
  rw [← Nat.mul_assoc, Nat.mul_comm (2 * E) 4, Nat.mul_assoc,
      ← Nat.mul_assoc (2 * E) 3, Nat.mul_comm (2 * E) 3, Nat.mul_assoc 3,
      Nat.mul_assoc 2 E] at hy
  simp only [Nat.mul_assoc 2 E] at hy ⊢
  omega

private theorem far_gap {E m d n : Nat} (he : 2 ≤ E) (hn : 2 * n ≤ m * (m + 1))
    (h : E * m + m < E * d) (hmd : m ≤ d) :
    (2 * E) * (2 * n) + d * d ≤ (2 * E) * (d * d) := by
  have hl : m < d := by
    apply Nat.lt_of_not_ge
    intro hx
    have : d = m := by omega
    subst d
    omega
  have hw := Nat.mul_le_mul_right (d - m) he
  have hde : E * m + E * (d - m) = E * d := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hmd]
  have hbound : (2 * E) * m + d ≤ (2 * E) * d := by
    rw [Nat.mul_assoc, Nat.mul_assoc 2 E]
    omega
  have h₁ := Nat.mul_le_mul_right d hbound
  rw [Nat.add_mul, Nat.mul_assoc (2 * E), Nat.mul_assoc (2 * E) d] at h₁
  have h₂ := Nat.mul_le_mul_left (2 * E)
    (Nat.le_trans hn (Nat.mul_le_mul_left m (show m + 1 ≤ d by omega)))
  omega

theorem window_to_global {S : Nat → Nat → Prop} {C : Nat → Nat → Nat → Prop}
    (neumann : ∀ d n, S d n → 2 * d < n → ∃ q, 3 ≤ q ∧ q % 2 = 1 ∧ C q d n)
    (balla : ∀ q d n m : Nat, 3 ≤ q → q % 2 = 1 → C q d n →
      q * q = m + 2 → 2 * d < n → 2 * n ≤ m * (m + 1))
    (relative : ∀ q d n : Nat, 3 ≤ q → q % 2 = 1 → C q d n →
      n * (q * q) ≤ d * (n + (q * q - 1)))
    (hw : windowGap C) : globalGap S := by
  obtain ⟨E, q₀, he, hall⟩ := hw
  refine ⟨2 * E, 16 + 2 * E + 2 * (q₀ * q₀), by omega, ?_⟩
  rintro d n hd ⟨r, hrd, hs⟩
  by_cases hn : n ≤ 2 * d
  · apply easy_gap he (by omega)
    have hlarge := Nat.mul_le_mul_right d (show 16 ≤ d by omega)
    rw [Nat.mul_add]
    omega
  obtain ⟨q, hq, hodd, hc⟩ := neumann r n hs (by omega)
  have hq2 := Nat.mul_le_mul hq hq
  let m := q * q - 2
  have hqm : q * q = m + 2 := by unfold m; omega
  have hballa := balla q r n m hq hodd hc hqm (by omega)
  by_cases hm : m ≤ r
  · by_cases hsml : q < q₀
    · have hqq := Nat.mul_le_mul (Nat.le_of_lt hsml) (Nat.le_of_lt hsml)
      have h₁ := Nat.mul_le_mul_left E (show 2 * m ≤ d by omega)
      have h₂ := Nat.mul_le_mul_right m he
      rw [← Nat.mul_assoc, Nat.mul_comm E 2, Nat.mul_assoc] at h₁
      exact far_gap he hballa (by omega) (by omega)
    by_cases hwindow : E * r ≤ E * m + m
    · have hwin := hall q r n (by omega) hq hodd hc m hqm hm hwindow
      have hcmp := Nat.mul_le_mul (show m ≤ d by omega) (show m + 1 ≤ d + 1 by omega)
      have hmul := Nat.mul_le_mul_left (E - 1) hcmp
      rw [Nat.sub_mul E 1, Nat.sub_mul E 1, Nat.one_mul, Nat.one_mul] at hmul
      have h₁ := Nat.mul_le_mul_right (m * (m + 1)) he
      have h₂ := Nat.mul_le_mul_right (d * (d + 1)) he
      apply reverse_gap (by omega)
      have hmain : E * (2 * n) + d * (d + 1) ≤ E * (d * (d + 1)) := by omega
      rw [Nat.mul_add d, Nat.mul_one, Nat.mul_add E (d * d)] at hmain
      omega
    · have hcmp := Nat.mul_le_mul_left E hrd
      exact far_gap he hballa (by omega) (by omega)
  · have htr := relative q r n hq hodd hc
    rw [hqm, show m + 2 - 1 = m + 1 by omega] at htr
    have hnear := trace_above (show r < m by omega) htr
    apply easy_gap he (by omega)
    exact Nat.le_trans hnear (Nat.mul_le_mul hrd (by omega))

/-- §11, Proposition "window". This reduction uses arbitrary realization
predicates satisfying exactly the indicated inputs from §6. GlobalGap
uses ε = 1/(2K), and windowGap uses η = 1/E. -/
theorem window_equivalence {S : Nat → Nat → Prop} {C : Nat → Nat → Nat → Prop}
    (restrict : ∀ q d n, C q d n → S d n)
    (neumann : ∀ d n, S d n → 2 * d < n → ∃ q, 3 ≤ q ∧ q % 2 = 1 ∧ C q d n)
    (balla : ∀ q d n m : Nat, 3 ≤ q → q % 2 = 1 → C q d n →
      q * q = m + 2 → 2 * d < n → 2 * n ≤ m * (m + 1))
    (relative : ∀ q d n : Nat, 3 ≤ q → q % 2 = 1 → C q d n →
      n * (q * q) ≤ d * (n + (q * q - 1))) :
    globalGap S ↔ windowGap C :=
  ⟨global_to_window restrict, window_to_global neumann balla relative⟩

end Gerzon.Congruences
