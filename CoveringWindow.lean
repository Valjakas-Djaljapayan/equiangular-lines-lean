import Congruences
import Geometry
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Nat.Find


/-! §10.5, rank arguments over an abstract residue ring and its fraction field.
The p-adic basis and pairing constructions are separate inputs. -/
namespace Gerzon.Congruences.Covering
open Matrix

variable {K R k : Type} [Field K] [CommRing R] [Field k]
variable {N t : ℕ}

/-- The first column is the reference projector. Differences with it are
independent, as witnessed by a left inverse read off from the evaluations. -/
theorem radical_upper {b : K} (hb : b ≠ 0)
    (B : Matrix (Fin N) (Fin N) K)
    (U : Matrix (Fin N) (Fin (t + 1)) K)
    (E : Matrix (Fin (t + 1)) (Fin N) K)
    (he : ∀ i j, (E * U) i j = (if i = j then b else 0) + 1)
    (hc : ∀ i j, (B * U) i j = (B * U) i 0) :
    B.rank + t ≤ N := by
  let D : Matrix (Fin N) (Fin t) K := Matrix.of (fun i j => U i j.succ - U i 0)
  let H : Matrix (Fin t) (Fin N) K := Matrix.of (fun i j => b⁻¹ * E i.succ j)
  have hd : B * D = 0 := by
    ext i j
    have hh := hc i j.succ
    simp only [mul_apply, D, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, Matrix.zero_apply] at hh ⊢
    exact sub_eq_zero.mpr hh
  have hleft : H * D = 1 := by
    ext i j
    calc
      _ = b⁻¹ * ((E * U) i.succ j.succ - (E * U) i.succ 0) := by
        simp only [mul_apply, H, D, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
          ← Finset.mul_sum, mul_assoc]
      _ = _ := by
        rw [he, he, if_neg (Fin.succ_ne_zero _), Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, hb]
  have hr := Matrix.rank_mul_le_right H D
  rw [hleft, Matrix.rank_one, Fintype.card_fin] at hr
  have hu := Matrix.rank_add_rank_le_card_of_mul_eq_zero hd
  rw [Fintype.card_fin] at hu
  omega

/-- An integral pairing matrix reducing to the identity has full rank in
the fraction field. The restriction to the chosen test vectors cannot
increase the rank of the original pairing B. -/
theorem rank_from_reduction (ι : R →+* K) (hi : Function.Injective ι)
    (π : R →+* k) (B : Matrix (Fin N) (Fin N) K)
    (X : Matrix (Fin t) (Fin N) K) (Y : Matrix (Fin N) (Fin t) K)
    (A : Matrix (Fin t) (Fin t) R)
    (he : X * B * Y = ι.mapMatrix A) (hr : π.mapMatrix A = 1) :
    t ≤ B.rank := by
  have hd : A.det ≠ 0 := by
    intro hz
    have hmap := π.map_det A
    rw [hz, map_zero, hr, Matrix.det_one] at hmap
    exact zero_ne_one hmap
  have hdet : (ι.mapMatrix A).det ≠ 0 := by
    rw [← ι.map_det]
    exact fun h0 => hd (hi (h0.trans (map_zero ι).symm))
  have hrank := Matrix.rank_of_isUnit (ι.mapMatrix A)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Fintype.card_fin, ← he] at hrank
  have he₁ := Matrix.rank_mul_le_left (X * B) Y
  have he₂ := Matrix.rank_mul_le_right X B
  omega

/-- The closing rank comparison of Theorem 10.5. Inputs include the two
mixed-product pairing matrices lifting identity reductions and the evaluation
identities for the covered vectors. -/
theorem covering_from_pairings {d s u n ℓ m r : ℕ} {b : K} (hb : b ≠ 0)
    (ι : R →+* K) (hi : Function.Injective ι) (π : R →+* k)
    (hN : N = d * (d + 1) / 2) (hcN : n ≤ r + 1 + u)
    (hm : m = (s - ℓ) * (t - ℓ))
    (B : Matrix (Fin N) (Fin N) K)
    (U : Matrix (Fin N) (Fin (r + 1)) K)
    (E : Matrix (Fin (r + 1)) (Fin N) K)
    (he : ∀ i j, (E * U) i j = (if i = j then b else 0) + 1)
    (hc : ∀ i j, (B * U) i j = (B * U) i 0)
    (mixed : ∀ f : ℕ, f = m ∨ f = ℓ * ℓ / 4 →
      ∃ (X : Matrix (Fin f) (Fin N) K) (Y : Matrix (Fin N) (Fin f) K)
        (A : Matrix (Fin f) (Fin f) R), X * B * Y = ι.mapMatrix A ∧ π.mapMatrix A = 1) :
    min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1 := by
  have hupper := radical_upper hb B U E he hc
  have hlower (f : ℕ) (hf : f = m ∨ f = ℓ * ℓ / 4) : f ≤ B.rank := by
    obtain ⟨X, Y, A, hX, hA⟩ := mixed f hf
    exact rank_from_reduction ι hi π B X Y A hX hA
  exact covering_reduction (r := B.rank) (ℓ := ℓ) (by omega)
    (hlower _ (Or.inl hm.symm)) (hlower _ (Or.inr rfl))

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix

/-- No covered vectors. This case needs no reference column for the radical. -/
theorem empty_cover {s t d n u : ℕ} (hd : s + t = d) (hn : n ≤ u) :
    min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1 := by
  have h₁ : min s t ≤ d := by omega
  have h₂ : min s t ≤ d + 1 := by omega
  have hs := Nat.mul_le_mul h₁ h₂
  omega

/-- A pairing whose entries reduce to two Kronecker deltas multiplied
together plus terms in the residue kernel reduces to the identity. -/
theorem mixed_identity {R k : Type} [CommRing R] [Field k] {a b : ℕ}
    (π : R →+* k)
    (A : Matrix (Fin a × Fin b) (Fin a × Fin b) R)
    (h : ∀ i j, ∃ u v e : R,
      A i j = (if i.1 = j.1 then 1 else 0) * (if i.2 = j.2 then 1 else 0) + u * v + e ∧
      (π u = 0 ∨ π v = 0) ∧ π e = 0) :
    π.mapMatrix A = 1 := by
  ext i j
  obtain ⟨u, v, e, he, huv, he₀⟩ := h i j
  change π (A i j) = _
  have hzero : π (u * v) = 0 := by
    rw [map_mul]
    rcases huv with hu | hv
    · rw [hu, zero_mul]
    · rw [hv, mul_zero]
  rw [he, map_add, map_add, hzero, he₀, add_zero, add_zero, Matrix.one_apply]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering

/-- The balanced-cover corollary, with an explicit remainder before taking a
limit. If r = o(d) and u = o(d²) the leading coefficient is 17/36. -/
theorem balanced_cover {s t d n u r : ℕ} (hs : d ≤ 2 * s + r) (ht : d ≤ 2 * t + r)
    (h : min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1) :
    36 * n ≤ 17 * (d * d) + 18 * d + 36 * u + 72 + 2 * (d * r) := by
  let x := min s t
  have hx : d ≤ 2 * x + r := by unfold x; omega
  have hsq : d * d + r * r ≤ 4 * (x * x) + 2 * (d * r) ∨ d ≤ r := by
    by_cases hdr : d ≤ r
    · exact Or.inr hdr
    left
    have hu : (d : ℤ) - r ≤ 2 * (x : ℤ) := by omega
    have hp : 0 ≤ (d : ℤ) - r := by omega
    have hh := pow_le_pow_left₀ hp hu 2
    have hb : (d : ℤ) * d + r * (r : ℤ) ≤ 4 * (x * (x : ℤ)) + 2 * (d * (r : ℤ)) := by
      linarith only [hh]
    exact_mod_cast hb
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold x at hsq
  rcases hsq with hsq | hdr
  · omega
  · have hh := Nat.mul_le_mul_left d hdr
    omega

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering

open Matrix
variable {K R k : Type} [Field K] [CommRing R] [Field k]

/-- An entry of the fraction field has an integral lift with prescribed residue. -/
def reduces (ι : R →+* K) (π : R →+* k) (x : K) (r : k) : Prop :=
  ∃ u : R, ι u = x ∧ π u = r

variable {ι : R →+* K} {π : R →+* k} {x y : K} {r s : k}

lemma reduces.add (hx : reduces ι π x r) (hy : reduces ι π y s) :
    reduces ι π (x + y) (r + s) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  exact ⟨a + b, by rw [map_add, ha, hb], by rw [map_add, ha', hb']⟩

lemma reduces.sub (hx : reduces ι π x r) (hy : reduces ι π y s) :
    reduces ι π (x - y) (r - s) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  exact ⟨a - b, by rw [map_sub, ha, hb], by rw [map_sub, ha', hb']⟩

lemma reduces.mul (hx : reduces ι π x r) (hy : reduces ι π y s) :
    reduces ι π (x * y) (r * s) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  exact ⟨a * b, by rw [map_mul, ha, hb], by rw [map_mul, ha', hb']⟩

/-- If a row of R vanishes modulo p, the corresponding block of g in
H·g=I is a right inverse modulo p for that row of P. Individual entries
of P are allowed to have denominators. -/
lemma block_inverse_mod {s' t' : ℕ} (P : Fin s' → K) (off : Fin t' → K)
    (z : Fin s' → R) (w : Fin t' → R)
    (hzero : ∀ i, reduces ι π (off i) 0)
    (h : (∑ i, P i * ι (z i)) + (∑ j, off j * ι (w j)) = ι 1) :
    reduces ι π (∑ i, P i * ι (z i)) 1 := by
  have hδ (j : Fin t') : reduces ι π (off j * ι (w j)) 0 := by
    have hw : reduces ι π (ι (w j)) (π (w j)) := ⟨_, rfl, rfl⟩
    simpa only [zero_mul] using (hzero j).mul hw
  have he (S : Finset (Fin t')) : reduces ι π (∑ j ∈ S, off j * ι (w j)) 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      simpa only [add_zero] using (hδ j).add ih
  have h1 : reduces ι π (ι 1) 1 := ⟨1, rfl, map_one π⟩
  rw [eq_sub_of_add_eq h]
  simpa only [sub_zero] using h1.sub (he Finset.univ)

/-- Both rectangular tests in the mixed-product proof have this shape.
The first two factors give the desired Kronecker deltas. The last term
may be a product of entries with denominators, provided it vanishes
identically, or may be a product that is zero modulo p. -/
theorem mixed_lower {a b N : ℕ} (hi : Function.Injective ι)
    (B : Matrix (Fin N) (Fin N) K)
    (X : Matrix (Fin (a * b)) (Fin N) K) (Y : Matrix (Fin N) (Fin (a * b)) K)
    (e : Fin (a * b) ≃ Fin a × Fin b)
    (hm : ∀ i j, ∃ P T F G : K,
       (X * B * Y) i j = P * T + F + G ∧
       reduces ι π P (if (e i).1 = (e j).1 then 1 else 0) ∧
       reduces ι π T (if (e i).2 = (e j).2 then 1 else 0) ∧
       reduces ι π F 0 ∧ reduces ι π G 0) :
    a * b ≤ B.rank := by
  have hentry (i j) : reduces ι π ((X * B * Y) i j) (if i = j then 1 else 0) := by
    obtain ⟨P, T, F, G, hentry, hP, hT, hF, hG⟩ := hm i j
    rw [hentry]
    have hprod := ((hP.mul hT).add hF).add hG
    by_cases hij : i = j
    · simpa [hij] using hprod
    have hne : (e i).1 ≠ (e j).1 ∨ (e i).2 ≠ (e j).2 := by
      by_contra! heq
      exact hij (e.injective (Prod.ext heq.1 heq.2))
    rcases hne with hx | hx <;> simpa [hij, hx] using hprod
  unfold reduces at hentry
  choose u hu hu' using hentry
  refine rank_from_reduction ι hi π B X Y (Matrix.of u) ?_ ?_
  · ext i j; exact (hu i j).symm
  · ext i j; rw [Matrix.one_apply]; exact hu' i j

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
variable {K R k : Type} [Field K] [CommRing R] [Field k]

/-- The mixed correction is zero in the residue field. Here h is the
valuation of b, g the valuation of 2, u is the inverse of the unit part
of b, and t is the unit part of 2. The argument includes p = 2. -/
theorem mixed_correction {ι : R →+* K} {π : R →+* k}
    {p b b₀ t u : R} {h g e n : ℕ}
    (hp : π p = 0) (hb : b = p ^ h * b₀) (hb₀ : b₀ * u = 1)
    (ht : (2 : R) = p ^ g * t) (hbn : ι b ≠ 0)
    (hexp : h < 2 * e + g)
    (x y : Fin n → R)
    (hx : ∀ i, p ^ e ∣ x i) (hy : ∀ i, p ^ e ∣ y i) :
    reduces ι π (2 / ι b * ∑ i, ι (x i) * ι (y i)) 0 := by
  let r := 2 * e + g - h
  have hr : 0 < r := by unfold r; omega
  have hpwr : p ^ h * p ^ r = p ^ g * (p ^ e * p ^ e) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    unfold r; omega
  have hterm (i : Fin n) : ∃ z : R, b * z = 2 * (x i * y i) ∧ π z = 0 := by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨c, hc⟩ := hy i
    refine ⟨p ^ r * (t * u * a * c), ?_, ?_⟩
    · rw [hb, ht, ha, hc]
      calc
        _ = p ^ h * p ^ r * (b₀ * u) * (t * a * c) := by ring
        _ = _ := by rw [hb₀, hpwr]; ring
    · rw [map_mul, map_pow, hp, zero_pow hr.ne', zero_mul]
  choose z hz hz' using hterm
  refine ⟨∑ i, z i, ?_, ?_⟩
  · have he : b * ∑ i, z i = 2 * ∑ i, x i * y i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hz i
    have hcast := congrArg ι he
    simp only [map_mul, map_sum, map_ofNat] at hcast
    apply mul_left_cancel₀ hbn
    rw [map_sum, hcast]
    field_simp
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hz' i

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
variable {K R k : Type} [Field K] [CommRing R] [Field k]

/-- The mixed-product input after choosing the two test families. For the
large block the P-term is identically zero. For the small block the R-term
is a product of elements of the residue kernel. -/
def mixedTest {N : ℕ} (ι : R →+* K) (π : R →+* k)
    (B : Matrix (Fin N) (Fin N) K) (a b : ℕ) : Prop :=
  ∃ (X : Matrix (Fin (a * b)) (Fin N) K) (Y : Matrix (Fin N) (Fin (a * b)) K)
    (e : Fin (a * b) ≃ Fin a × Fin b),
    ∀ i j, ∃ P T F G : K,
       (X * B * Y) i j = P * T + F + G ∧
       reduces ι π P (if (e i).1 = (e j).1 then 1 else 0) ∧
       reduces ι π T (if (e i).2 = (e j).2 then 1 else 0) ∧
       reduces ι π F 0 ∧ reduces ι π G 0

lemma half_rectangle (ℓ : ℕ) :
    ℓ / 2 * (ℓ - ℓ / 2) = ℓ * ℓ / 4 := by
  let x := ℓ / 2
  change x * (ℓ - x) = _
  by_cases h : ℓ = 2 * x
  · have hprod : ℓ * ℓ = 4 * (x * (ℓ - x)) := by
      rw [show ℓ - x = x by omega]
      rw [h]; ring
    omega
  · have hl : ℓ = 2 * x + 1 := by unfold x at *; omega
    have hprod : ℓ * ℓ = 4 * (x * (ℓ - x)) + 1 := by
      rw [show ℓ - x = x + 1 by omega, hl]; ring
    omega

theorem covering_from_mixed_products {N d s t u n ℓ r : ℕ} {b : K} (hb : b ≠ 0)
    {ι : R →+* K} (hi : Function.Injective ι) {π : R →+* k}
    (hN : N = d * (d + 1) / 2) (hcN : n ≤ r + 1 + u)
    (B : Matrix (Fin N) (Fin N) K)
    (U : Matrix (Fin N) (Fin (r + 1)) K)
    (E : Matrix (Fin (r + 1)) (Fin N) K)
    (he : ∀ i j, (E * U) i j = (if i = j then b else 0) + 1)
    (hc : ∀ i j, (B * U) i j = (B * U) i 0)
    (hsmall : mixedTest ι π B (s - ℓ) (t - ℓ))
    (hlarge : mixedTest ι π B (ℓ / 2) (ℓ - ℓ / 2)) :
    min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1 := by
  have hu := radical_upper hb B U E he hc
  obtain ⟨X, Y, e, hX⟩ := hsmall
  have hl := mixed_lower hi B X Y e hX
  obtain ⟨W, Z, e', hW⟩ := hlarge
  have hh := mixed_lower hi B W Z e' hW
  rw [half_rectangle] at hh
  exact covering_reduction (by omega) hl hh

end Gerzon.Congruences.Covering


namespace Gerzon.Congruences
open Gerzon.Geometry

def actualSystem (d n : ℕ) : Prop :=
  ∃ (x : Fin n → Vec d) (α : ℝ), System x α ∧ Submodule.span ℝ (Set.range x) = ⊤

def prescribedSystem (q d n : ℕ) : Prop :=
  ∃ x : Fin n → Vec d, System x (1 / (q : ℝ)) ∧ Submodule.span ℝ (Set.range x) = ⊤

def realGlobalGap (S : ℕ → ℕ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ d₀ : ℕ, ∀ d n, d₀ ≤ d → ambient S d n →
    (n : ℝ) ≤ (1 / 2 - ε) * (d : ℝ) ^ 2

def realWindowGap (C : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ q₀ : ℕ, ∀ q d n,
    q₀ ≤ q → 3 ≤ q → q % 2 = 1 → C q d n →
    ∀ m : ℕ, q * q = m + 2 → m ≤ d → (d : ℝ) ≤ (1 + η) * m →
    (n : ℝ) ≤ (1 - η) * (m * ((m : ℝ) + 1) / 2)

lemma reciprocal_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ (1 : ℝ) ≤ ε * K := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (1 : ℝ) (1 / ε))
  have hh := lt_of_le_of_lt (le_max_left _ _) hK
  have hhk : (1 : ℕ) < K := by exact_mod_cast hh
  refine ⟨K, by omega, ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hK)).le

theorem global_real_iff (S : ℕ → ℕ → Prop) : realGlobalGap S ↔ globalGap S := by
  constructor
  · rintro ⟨ε, hε, d₀, hall⟩
    obtain ⟨K, hK, he⟩ := reciprocal_witness hε
    refine ⟨K, d₀, hK, fun d n hd hn => ?_⟩
    have hs := hall d n hd hn
    have hcast : (K : ℝ) * (2 * n) + (d : ℝ) * d ≤ (K : ℝ) * (d * (d : ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) K),
        mul_le_mul_of_nonneg_right he (sq_nonneg (d : ℝ)), sq_nonneg (d : ℝ)]
    exact_mod_cast hcast
  · rintro ⟨K, d₀, hK, hall⟩
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hp : 0 < (K : ℝ) := by linarith
    refine ⟨1 / (2 * K), by positivity, d₀, fun d n hd hn => ?_⟩
    have hs : (K : ℝ) * (2 * n) + (d : ℝ) * d ≤ (K : ℝ) * (d * (d : ℝ)) := by
      exact_mod_cast hall d n hd hn
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hs]

theorem window_real_iff (C : ℕ → ℕ → ℕ → Prop) : realWindowGap C ↔ windowGap C := by
  constructor
  · rintro ⟨η, hη, _, q₀, hall⟩
    obtain ⟨E, hE, he⟩ := reciprocal_witness hη
    have hp : 0 < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
    refine ⟨E, q₀, hE, ?_⟩
    intro q d n hq h3 ho hc m hm hmd hd
    have hx : (d : ℝ) ≤ (1 + η) * m := by
      apply le_of_mul_le_mul_left _ hp
      have hd' : (E : ℝ) * d ≤ (E : ℝ) * m + m := by exact_mod_cast hd
      linarith only [hd', mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]
    have hs := hall q d n hq h3 ho hc m hm hmd hx
    have hcast : (E : ℝ) * (2 * n) + m * ((m : ℝ) + 1) ≤ (E : ℝ) * (m * ((m : ℝ) + 1)) := by
      linarith only [mul_le_mul_of_nonneg_left hs hp.le,
        mul_le_mul_of_nonneg_right he (show 0 ≤ m * ((m : ℝ) + 1) by positivity)]
    exact_mod_cast hcast
  · rintro ⟨E, q₀, hE, hall⟩
    have hE' : (2 : ℝ) ≤ E := by exact_mod_cast hE
    have hp : 0 < (E : ℝ) := by linarith
    refine ⟨1 / E, by positivity, (div_lt_one hp).mpr (by linarith), q₀, ?_⟩
    intro q d n hq h3 ho hc m hm hmd hd
    have hx : E * d ≤ E * m + m := by
      field_simp at hd
      rw [le_div_iff₀ hp] at hd
      have hcast : (E : ℝ) * d ≤ (E : ℝ) * m + m := by linarith only [hd]
      exact_mod_cast hcast
    have hs : (E : ℝ) * (2 * n) + m * ((m : ℝ) + 1) ≤ (E : ℝ) * (m * ((m : ℝ) + 1)) := by
      exact_mod_cast hall q d n hq h3 ho hc m hm hmd hx
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hs]

theorem prescribed_trace (q d n : ℕ) (hq : 3 ≤ q) (hc : prescribedSystem q d n) :
    n * (q * q) ≤ d * (n + (q * q - 1)) := by
  obtain ⟨x, h, _⟩ := hc
  by_cases hn : n = 0
  · simp [hn]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : 1 ≤ q * q := by nlinarith
  have hf := h.frame
  rw [Fintype.card_fin] at hf
  field_simp at hf
  rw [le_div_iff₀ (by positivity)] at hf
  have ht : (n : ℝ) * (q * (q : ℝ)) ≤ (d : ℝ) * (n + (q * (q : ℝ) - 1)) := by
    apply le_of_mul_le_mul_left _ hn0
    linarith only [hf]
  have hc' : (n : ℝ) * ↑(q * q : ℕ) ≤ (d : ℝ) * (n + ↑(q * q - 1 : ℕ)) := by
    rw [Nat.cast_sub hq1, Nat.cast_one, Nat.cast_mul]
    exact ht
  exact_mod_cast hc'

/-- Proposition 11.2 for real lines in their actual spans and arbitrary
real positive gap parameters, conditional on the two cited angle theorems. -/
theorem real_lines_window
    (neumann : ∀ d n, actualSystem d n → 2 * d < n →
      ∃ q, 3 ≤ q ∧ q % 2 = 1 ∧ prescribedSystem q d n)
    (balla : ∀ q d n m : ℕ, 3 ≤ q → q % 2 = 1 → prescribedSystem q d n →
      q * q = m + 2 → 2 * d < n → 2 * n ≤ m * (m + 1)) :
    realGlobalGap actualSystem ↔ realWindowGap prescribedSystem := by
  rw [global_real_iff, window_real_iff]
  refine window_equivalence ?_ neumann balla (fun q d n hq _ hc => prescribed_trace q d n hq hc)
  rintro q d n ⟨x, h, hs⟩
  exact ⟨x, _, h, hs⟩

end Gerzon.Congruences

namespace Gerzon.Congruences
open Filter Gerzon.Geometry

/-- If N is the attained maximum in every ambient dimension, the direct
ε bound of Conjecture 11.1 is equivalent to the limsup formulation.
Neither side of this equivalence is being assumed or proved outright. -/
theorem limsup_iff_global (N : ℕ → ℕ)
    (hattain : ∀ d, ambient actualSystem d (N d))
    (hmax : ∀ d n, ambient actualSystem d n → n ≤ N d) :
    (limsup (fun d : ℕ => (N d : ℝ) / (d : ℝ) ^ 2) atTop < 1 / 2) ↔
      realGlobalGap actualSystem := by
  let f : ℕ → ℝ := fun d => (N d : ℝ) / (d : ℝ) ^ 2
  have hupper : IsBoundedUnder (· ≤ ·) atTop f := by
    refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    apply eventually_atTop.2
    refine ⟨1, fun d hd => ?_⟩
    obtain ⟨r, hr, x, α, hs, _⟩ := hattain d
    have hx := hs.absolute
    rw [Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel] at hx
    have hcmp := Nat.mul_le_mul (show r + 1 ≤ 2 * d by omega) hr
    rw [Nat.mul_assoc] at hcmp
    have hb : N d ≤ d ^ 2 := by rw [sq]; omega
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    apply (div_le_iff₀ (show 0 < (d : ℝ) ^ 2 by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hb
  have hlower : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le _ (x := (0 : ℝ)) (by intro i; unfold f; positivity)
  change (limsup f atTop < 1 / 2) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ := exists_between h
    obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc hupper)
    refine ⟨1 / 2 - c, by linarith, max d₀ 1, ?_⟩
    intro d n hd hn
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hratio : (N d : ℝ) / (d : ℝ) ^ 2 < c := hd₀ d (by omega)
    have hreal : (n : ℝ) ≤ N d := by exact_mod_cast hmax d n hn
    rw [sub_sub_cancel]
    exact hreal.trans ((div_lt_iff₀ (by positivity)).mp hratio).le
  · rintro ⟨ε, hε, d₀, hall⟩
    have he : ∀ᶠ d : ℕ in atTop, f d ≤ 1 / 2 - ε := by
      apply eventually_atTop.2
      refine ⟨max d₀ 1, fun d hd => ?_⟩
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      exact (div_le_iff₀ (by positivity)).mpr (hall d _ (by omega) (hattain d))
    exact lt_of_le_of_lt (limsup_le_of_le hlower he) (by linarith)

end Gerzon.Congruences

namespace Gerzon.Congruences
open Filter Gerzon.Geometry

lemma empty_system (d : ℕ) : ambient actualSystem d 0 := by
  refine ⟨0, Nat.zero_le d, (fun _ => 0), 0, ?_, ?_⟩
  · exact ⟨⟨le_rfl, zero_lt_one⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · apply top_unique
    intro x _
    have hx : x = 0 := by funext i; exact Fin.elim0 i
    rw [hx]
    exact Submodule.zero_mem _

lemma ambient_square_bound {d n : ℕ} (h : ambient actualSystem d n) : n ≤ d ^ 2 := by
  obtain ⟨r, hr, x, α, hs, _⟩ := h
  have hx := hs.absolute
  rw [Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel] at hx
  by_cases hd : d = 0
  · have : r = 0 := by omega
    subst r; simp at hx; omega
  have hcmp := Nat.mul_le_mul (show r + 1 ≤ 2 * d by omega) hr
  rw [Nat.mul_assoc] at hcmp
  rw [sq]; omega

noncomputable def largestFamily (d : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (ambient actualSystem d) (d ^ 2)

lemma largest_attained (d : ℕ) : ambient actualSystem d (largestFamily d) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (empty_system d)

lemma largest_bound (d n : ℕ) (h : ambient actualSystem d n) : n ≤ largestFamily d := by
  classical
  exact Nat.le_findGreatest (ambient_square_bound h) h

theorem conjecture_limsup_equivalence :
    (limsup (fun d : ℕ => (largestFamily d : ℝ) / (d : ℝ) ^ 2) atTop < 1 / 2) ↔
      realGlobalGap actualSystem :=
  limsup_iff_global largestFamily largest_attained largest_bound

end Gerzon.Congruences
