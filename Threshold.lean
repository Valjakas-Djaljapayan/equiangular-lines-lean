import Std

/-!
Arithmetic and induction used in sections 2–4.
The objects in the last section are abstract states. Their geometric
properties have to be proved separately before specializing to line systems.
All decimal thresholds below are exact integers after clearing denominators.
-/

namespace Gerzon.Threshold

/-! ## Section 2: dimension inequalities -/

/-- The dimension data from the branches of the pairing-rank proof.
The geometric construction of a branch is separate from its arithmetic. -/
inductive PairData : Nat → Nat → Nat → Prop where
  | zero (p) : PairData 0 0 p
  | split {a₀ a₁ c₀ c₁ p₀ p₁ p}
      (left : PairData a₀ c₁ p₀) (right : PairData a₁ c₀ p₁)
      (rank : p₀ + p₁ ≤ p) : PairData (a₀+a₁) (c₀+c₁) p
  | large {a c p} (size : 4 ≤ a + c)
      (image : a + c ≤ p + 1) : PairData a c p
  | lines {p} (rank : 2 ≤ p) : PairData 1 1 p
  | plane {a c p} (size : a+c = 3) (rank : 3 ≤ p) : PairData a c p

theorem pairingRank {a c p : Nat} (h : PairData a c p) :
    3 * (a + c) ≤ 4 * p := by
  induction h <;> omega

theorem flatRank {s k : Nat} (h : PairData s s k) : 3*s ≤ 2*k := by
  have := pairingRank h
  omega

/-- After removing j independent rank-one directions, the effective
source has dimension m and the residual target dimension is k-j. -/
theorem extraction {s k j m : Nat}
    (hj : j ≤ k) (hm : s ≤ m+j) (residual : PairData m m (k-j)) :
    3*s ≤ 2*k+j ∧ ∀ e : Nat, k = s+e → k-j ≤ 3*e := by
  have := flatRank residual
  constructor
  · omega
  · intro e he
    omega

/-! ## Section 3: integral rank obstruction -/

def firstLimit (q : Nat) : Nat :=
  (q*q+1)/2 + (if q%3 = 0 then 0 else 1)

def limit (q : Nat) : Nat :=
  if q < 101 then firstLimit q else (503*(q*q))/1000

theorem squareLower {q : Nat} (hq : 3 ≤ q) : 9 ≤ q*q :=
  Nat.mul_le_mul hq hq

theorem squareOdd {q : Nat} (hodd : q%2 = 1) : q*q%2 = 1 := by
  rw [Nat.mul_mod, hodd]

theorem squareModThree {q : Nat} (h : q%3 ≠ 0) : q*q%3 = 1 := by
  have hm : q%3 = 1 ∨ q%3 = 2 := by omega
  rcases hm with h1 | h2
  · rw [Nat.mul_mod, h1]
  · rw [Nat.mul_mod, h2]

/-- Rank estimates with the denominators cleared. -/
structure RankBounds (Q k s : Nat) : Prop where
  lower : Q*k ≤ s*(Q-1+k)
  upper : 3*s ≤ 2*k

theorem scaledRanks {Q k s : Nat} (h : RankBounds Q k s) :
    (3*Q)*k ≤ (3*s)*(Q-1+k) ∧ (3*s)*(Q-1+k) ≤ (2*(Q-1+k))*k := by
  constructor
  · rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 h.lower
  · rw [Nat.mul_right_comm 2 (Q-1+k) k]
    exact Nat.mul_le_mul_right _ h.upper

theorem lowerDeficiency {Q k s : Nat} (hQ : 1 ≤ Q) (hk : 0 < k)
    (h : RankBounds Q k s) : Q+2 ≤ 2*k := by
  have hmul := Nat.le_trans (scaledRanks h).1 (scaledRanks h).2
  have := Nat.le_of_mul_le_mul_right hmul hk
  omega

/-- At equality 2k=Q+3, the interval of real-valued admissible ranks
has width strictly less than 1/3. Hence 3 must divide 2k. -/
theorem boundaryRank {Q k s : Nat} (hQ : 2 ≤ Q)
    (h : RankBounds Q k s) (eq : 2*k = Q+3) : 3*s = 2*k := by
  have up := h.upper
  apply Nat.le_antisymm up
  apply Classical.byContradiction
  intro hn
  have hstep := Nat.mul_le_mul_right (Q-1+k) (show 3*s+1 ≤ 2*k by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 2 k,
      show 2*(Q-1+k) = 3*Q+1 by omega, Nat.add_mul, Nat.one_mul] at hstep
  have low := (scaledRanks h).1
  omega

theorem integerObstruction {q k s : Nat}
    (hq : 3 ≤ q) (hodd : q%2 = 1) (hk : 0 < k)
    (h : RankBounds (q*q) k s) :
    (q*q+3)/2 + (if q%3 = 0 then 0 else 1) ≤ k := by
  have Qbig := squareLower hq
  have Qodd := squareOdd hodd
  have low := lowerDeficiency (by omega) hk h
  split
  · omega
  · rename_i h3
    have Qmod := squareModThree h3
    by_cases eq : 2*k = q*q+3
    · have := boundaryRank (by omega) h eq
      omega
    · omega

theorem firstExclusion {q k s : Nat} (hq : 3 ≤ q) (hodd : q%2 = 1)
    (hk : 0 < k) (h : RankBounds (q*q) k s) : firstLimit q < k := by
  have := integerObstruction hq hodd hk h
  unfold firstLimit
  omega

/-- The two integer rank inequalities are equivalent to the rounded
bounds in the manuscript. The ceiling is encoded as (a+b-1)/b. -/
theorem roundedRanks {Q k s : Nat} (hQ : 2 ≤ Q) :
    RankBounds Q k s ↔
    (Q*k + (Q-1+k) - 1)/(Q-1+k) ≤ s ∧ s ≤ 2*k/3 := by
  have hd : 0 < Q-1+k := by omega
  rw [Nat.div_le_iff_le_mul hd, Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  rw [Nat.mul_comm s 3]
  constructor
  · intro h
    have := h.lower
    have := h.upper
    omega
  · intro h
    constructor <;> omega

/-- Product-rank and Gram-trace bounds for a linear combination
supported on l columns, with resulting rank r. -/
structure SupportRanks (Q l r : Nat) : Prop where
  colRank : ∃ y : Nat, 2*y ≤ r+l ∧ Q*l ≤ y*(Q+l-1)

theorem supportRank {Q l r : Nat} (hsmall : l+2 ≤ Q) (hl : 2 ≤ l)
    (h : SupportRanks Q l r) : 2 ≤ r := by
  obtain ⟨y, hr, hy⟩ := h.colRank
  apply Classical.byContradiction
  intro hn
  have hbound := Nat.mul_le_mul_right (Q+l-1) (show 2*y ≤ 1+l by omega)
  have hlow := Nat.mul_le_mul_left 2 hy
  rw [Nat.mul_assoc 2 y, show Q+l-1 = Q+(l-1) by omega,
      Nat.mul_add (1+l), Nat.add_mul 1 l Q, Nat.one_mul, Nat.mul_comm l Q] at hbound
  rw [show Q+l-1 = Q+(l-1) by omega] at hlow
  have hstrict := Nat.mul_lt_mul_of_pos_right
    (show 1+l < Q by omega) (show 0 < l-1 by omega)
  have heq : Q*(l-1) + Q = Q*l := by
    rw [← Nat.mul_succ, show (l-1).succ = l by omega]
  omega

theorem limitSmall {q : Nat} (hq : 3 ≤ q) : limit q + 2 ≤ q*q := by
  have := squareLower hq
  unfold limit firstLimit
  split
  · split <;> omega
  · omega

/-! ## Section 4: dimensions of the annihilator chain -/

/-- A consecutive pair in the maximal chain satisfying the three
dimension estimates, with rho=4r=4k-6s, has t(A') ≤ 3v+4r.
There is room for v dimensions on the reversed chain as well. -/
theorem chainStep {s k u t a b v rho : Nat}
    (hr : 4*k = 6*s+rho) (hv : 4*v+rho ≤ s)
    (hu : u < v) (ha : 1 ≤ a)
    (hspace : u+a+t+b ≤ 2*s)
    (hrank : 4*t+4*(a+b-1)+3*(2*s-u-a-t-b) ≤ 4*k) :
    t+b ≤ 3*u+rho+4-a ∧ t+b ≤ 3*v+rho ∧ v+t+b ≤ s := by
  omega


/-! ## Completion by induction, with explicit hypotheses -/

universe u
variable {S : Type u}

/-- Extend repeatedly while the deficiency is positive. -/
theorem finish {k : S → Nat} {extendsState : S → S → Prop} {L : Nat}
    (id : ∀ A, extendsState A A)
    (compose : ∀ {A B C}, extendsState A B → extendsState B C → extendsState A C)
    (step : ∀ A, 0 < k A → k A ≤ L →
      ∃ B, extendsState A B ∧ k B + 1 = k A) (A : S) (h : k A ≤ L) :
    ∃ B, extendsState A B ∧ k B = 0 := by
  suffices ∀ n : Nat, ∀ X, k X = n → n ≤ L → ∃ B, extendsState X B ∧ k B = 0 from
    this _ A rfl h
  intro n
  induction n with
  | zero =>
    intro X heq _
    exact ⟨X, id X, heq⟩
  | succ n ih =>
    intro X heq hL
    obtain ⟨Y, hXY, hY⟩ := step X (by omega) (by omega)
    obtain ⟨Z, hYZ, hz⟩ := ih Y (by omega) (by omega)
    exact ⟨Z, compose hXY hYZ, hz⟩

/-- Completion follows from the geometric obstructions to a terminal
state and to the existence of two different completions. The last
hypothesis applies only in the larger range q ≥ 101. -/
theorem conditionalCompletion {k : S → Nat} {extendsState : S → S → Prop}
    {q : Nat} (hq : 3 ≤ q) (hodd : q%2 = 1)
    (id : ∀ A, extendsState A A)
    (compose : ∀ {A B C}, extendsState A B → extendsState B C → extendsState A C)
    (terminal : ∀ A, 0 < k A →
      (¬ ∃ B, extendsState A B ∧ k B + 1 = k A) →
      ∃ s, RankBounds (q*q) (k A) s)
    (difference : ∀ A B C, extendsState A B → extendsState A C →
      k B = 0 → k C = 0 → B ≠ C →
      ∃ l, 2 ≤ l ∧ l ≤ k A ∧ SupportRanks (q*q) l 1)
    (refined : 101 ≤ q → ∀ A, 0 < k A → 1000*k A ≤ 503*(q*q) →
      ∃ B, extendsState A B ∧ k B + 1 = k A)
    (A : S) (hA : k A ≤ limit q) :
    ∃ B, extendsState A B ∧ k B = 0 ∧
      ∀ C, extendsState A C → k C = 0 → B = C := by
  have step : ∀ X, 0 < k X → k X ≤ limit q →
      ∃ Y, extendsState X Y ∧ k Y + 1 = k X := by
    intro X hk hx
    unfold limit at hx
    split at hx
    · apply Classical.byContradiction
      intro hstop
      obtain ⟨s, hs⟩ := terminal X hk hstop
      have := firstExclusion hq hodd hk hs
      omega
    · exact refined (by omega) X hk (by omega)
  obtain ⟨B, hb, zb⟩ := finish id compose step A hA
  refine ⟨B, hb, zb, ?_⟩
  intro C hc zc
  apply Classical.byContradiction
  intro hne
  obtain ⟨l, hl, hsmall, hr⟩ := difference A B C hb hc zb zc hne
  have bound := limitSmall hq
  have := supportRank (by omega) hl hr
  omega

end Gerzon.Threshold
