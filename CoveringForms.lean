import CoveringWindow

/-! The symmetric pairing in §10.5, over the fraction field of the chosen
integral coefficient ring. Coordinates are the entries indexed by unordered
pairs. The identities are valid irrespective of denominators in H. -/
noncomputable section
namespace Gerzon.Congruences.Covering
open Matrix
open scoped Classical

variable {K R k : Type} [Field K] [CharZero K] [CommRing R] [Field k]
variable {d r N : ℕ}

abbrev Mat (d : ℕ) (K : Type) := Matrix (Fin d) (Fin d) K
abbrev VectorD (d : ℕ) (K : Type) := Fin d → K

def valAt (A : Mat d K) (x : VectorD d K) := x ⬝ᵥ (A *ᵥ x)
def basic (H : Mat d K) (x y : VectorD d K) := x ⬝ᵥ (H *ᵥ y)
def formB (H : Mat d K) (v : Fin r → VectorD d K) (b : K) (A C : Mat d K) :=
  2 * trace (H * A * H * C) - 2 / b * ∑ i, valAt A (v i) * valAt C (v i)

def symProduct (x y : VectorD d K) : Mat d K :=
  (2 : K)⁻¹ • (vecMulVec x y + vecMulVec y x)

def projector (g : Mat d K) (v : VectorD d K) : Mat d K :=
  vecMulVec (g *ᵥ v) (g *ᵥ v)

omit [CharZero K] in
lemma symProduct_symm (x y : VectorD d K) : (symProduct x y)ᵀ = symProduct x y := by
  ext i j
  simp only [symProduct, transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    vecMulVec_apply]
  ring

omit [CharZero K] in
lemma projector_symm (g : Mat d K) (x : VectorD d K) : (projector g x)ᵀ = projector g x := by
  ext i j; simp only [projector, transpose_apply, vecMulVec_apply]; ring

omit [CharZero K] in
lemma basic_sym {H : Mat d K} (hs : Hᵀ = H) (x y : VectorD d K) : basic H x y = basic H y x := by
  unfold basic
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

omit [CharZero K] in
lemma outer_trace (x y : VectorD d K) (C : Mat d K) :
    trace (vecMulVec x y * C) = y ⬝ᵥ (C *ᵥ x) := by
  simp only [trace, diag_apply, mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharZero K] in
lemma outer_eval (x y z : VectorD d K) :
    valAt (vecMulVec x y) z = (z ⬝ᵥ x) * (z ⬝ᵥ y) := by
  simp only [valAt, mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharZero K] in
lemma outer_right (x y : VectorD d K) (C : Mat d K) :
    C * vecMulVec x y = vecMulVec (C *ᵥ x) y := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [CharZero K] in
lemma outer_sandwich {H : Mat d K} (hs : Hᵀ = H) (x y : VectorD d K) :
    H * vecMulVec x y * H = vecMulVec (H *ᵥ x) (H *ᵥ y) := by
  rw [outer_right]
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : H k j = H j k := congrArg (fun A => A j k) hs
  rw [h]; ring

omit [CharZero K] in
lemma outer_outer_trace (x y z w : VectorD d K) :
    trace (vecMulVec x y * vecMulVec z w) = (w ⬝ᵥ x) * (y ⬝ᵥ z) := by
  rw [outer_trace]
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharZero K] in
lemma valAt_mul (a : K) (A : Mat d K) (x : VectorD d K) :
    valAt (a • A) x = a * valAt A x := by
  unfold valAt
  rw [← outer_trace, Matrix.mul_smul, trace_smul, smul_eq_mul, outer_trace]

lemma symProduct_eval (x y z : VectorD d K) :
    valAt (symProduct x y) z = (z ⬝ᵥ x) * (z ⬝ᵥ y) := by
  have hsum (A B : Mat d K) : valAt (A + B) z = valAt A z + valAt B z := by
    simp only [valAt, add_mulVec, dotProduct_add]
  rw [symProduct, valAt_mul, hsum, outer_eval, outer_eval]
  field_simp; ring

lemma mixed_trace {H : Mat d K} (hs : Hᵀ = H) (x y z w : VectorD d K) :
    2 * trace (H * symProduct x y * H * symProduct z w) =
      basic H x z * basic H y w + basic H x w * basic H z y := by
  simp only [symProduct, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, outer_sandwich hs,
    trace_smul, smul_eq_mul, trace_add, outer_outer_trace, basic]
  have hsym (a b : VectorD d K) : a ⬝ᵥ (H *ᵥ b) = b ⬝ᵥ (H *ᵥ a) := basic_sym hs a b
  rw [hsym w x, hsym z x, hsym w y, dotProduct_comm (H *ᵥ y) z,
    dotProduct_comm (H *ᵥ y) w, dotProduct_comm (H *ᵥ x) w,
    dotProduct_comm (H *ᵥ x) z]
  simp only [hsym w x, hsym z x, hsym w y]
  field_simp; ring

omit [CharZero K] in
lemma projector_eval {g : Mat d K} (hg : gᵀ = g) (x y : VectorD d K) :
    valAt (projector g x) y = basic g x y ^ 2 := by
  rw [projector, outer_eval, ← sq, basic_sym hg x y]
  rfl

omit [CharZero K] in
lemma pairing_projector {H g : Mat d K} (hs : Hᵀ = H) (hg : gᵀ = g) (hinv : H * g = 1)
    {v : Fin r → VectorD d K} {b : K} (hb : b ≠ 0)
    (he : ∀ i j, basic g (v i) (v j) ^ 2 = (if i = j then b else 0) + 1)
    (i : Fin r) (A : Mat d K) :
    formB H v b (projector g (v i)) A = -(2 / b) * ∑ j, valAt A (v j) := by
  have houter : H * projector g (v i) * H = vecMulVec (v i) (v i) := by
    rw [projector, outer_sandwich hs, mulVec_mulVec, hinv, one_mulVec]
  unfold formB
  rw [houter, outer_trace]
  simp only [projector_eval hg, he, add_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change 2 * valAt A (v i) - _ = _
  field_simp
  ring

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
open scoped Classical

variable {K : Type} [Field K] {d r N : ℕ}

def symIndex (d : ℕ) : Fin (d * (d + 1) / 2) ≃ Sym2 (Fin d) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
      Nat.add_sub_cancel, Nat.mul_comm])

variable (e : Fin N ≃ Sym2 (Fin d))

def cell (i : Fin N) : Mat d K :=
  Matrix.of fun a b => if i = e.symm s(a,b) then 1 else 0

def pack (A : Mat d K) (hs : Aᵀ = A) : Fin N → K :=
  fun i => Sym2.lift ⟨fun a b => A a b, fun a b =>
    (congrArg (fun M : Mat d K => M a b) hs).symm⟩ (e i)

lemma unpack (A : Mat d K) (hs : Aᵀ = A) : ∑ i, pack e A hs i • cell e i = A := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, cell, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    pack, e.apply_symm_apply, Sym2.lift_mk]

lemma valAt_sum (x : VectorD d K) (w : Fin N → K) :
    valAt (∑ i, w i • cell e i) x = ∑ i, w i * valAt (cell e i) x := by
  unfold valAt
  rw [← outer_trace, Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, outer_trace]

lemma valAt_pack (A : Mat d K) (hs : Aᵀ = A) (x : VectorD d K) :
    ∑ i, valAt (cell e i) x * pack e A hs i = valAt A x := by
  have h := valAt_sum e x (pack e A hs)
  rw [unpack] at h
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans h.symm

variable (H : Mat d K) (v : Fin r → VectorD d K) (b : K)

lemma formB_comm (A C : Mat d K) : formB H v b A C = formB H v b C A := by
  have h := trace_mul_comm (H * A) (H * C)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (H * C)] at h
  unfold formB
  rw [h]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma formB_sum (A : Mat d K) (w : Fin N → K) :
    formB H v b A (∑ i, w i • cell e i) = ∑ i, w i * formB H v b A (cell e i) := by
  simp only [formB, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul,
    smul_eq_mul, valAt_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma formB_pack (A C : Mat d K) (hs : Cᵀ = C) :
    ∑ i, formB H v b A (cell e i) * pack e C hs i = formB H v b A C := by
  have h := formB_sum e H v b A (pack e C hs)
  rw [unpack] at h
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans h.symm

def paired : Mat N K := Matrix.of fun i j => formB H v b (cell e i) (cell e j)
def evaluation : Matrix (Fin r) (Fin N) K := Matrix.of fun i j => valAt (cell e j) (v i)
def columns (g : Mat d K) : Matrix (Fin N) (Fin r) K :=
  Matrix.of fun i j => pack e _ (projector_symm g (v j)) i

lemma paired_coordinates (A C : Mat d K) (ha : Aᵀ = A) (hc : Cᵀ = C) :
    pack e A ha ⬝ᵥ (paired e H v b *ᵥ pack e C hc) = formB H v b A C := by
  simp only [mulVec, dotProduct, paired, Matrix.of_apply, formB_pack]
  rw [formB_comm H v b A C, ← formB_pack e H v b C A ha]
  apply Finset.sum_congr rfl
  intro i _
  rw [formB_comm H v b C (cell e i), mul_comm]

variable {H v b}

lemma evaluation_columns {g : Mat d K} (hg : gᵀ = g)
    (he : ∀ i j, basic g (v i) (v j) ^ 2 = (if i = j then b else 0) + 1) (i j : Fin r) :
    (evaluation e v * columns e v g) i j = (if i = j then b else 0) + 1 := by
  simp only [mul_apply, evaluation, columns, Matrix.of_apply, valAt_pack,
    projector_eval hg, basic_sym hg (v j) (v i), he]

lemma pairing_columns {g : Mat d K} (hs : Hᵀ = H) (hg : gᵀ = g) (hinv : H * g = 1)
    (hb : b ≠ 0)
    (he : ∀ i j, basic g (v i) (v j) ^ 2 = (if i = j then b else 0) + 1)
    (i : Fin N) (j : Fin r) :
    (paired e H v b * columns e v g) i j = -(2 / b) * ∑ a, valAt (cell e i) (v a) := by
  simp only [mul_apply, paired, columns, Matrix.of_apply, formB_pack]
  rw [formB_comm, pairing_projector hs hg hinv hb he]

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
variable {K R k : Type} [Field K] [CommRing R] [Field k] [Algebra R K]
variable {d s t r N : ℕ}

def liftV (K : Type) [Field K] [Algebra R K] : VectorD d R →ₗ[R] VectorD d K where
  toFun x := algebraMap R K ∘ x
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp [Algebra.smul_def]

lemma liftV_dot (x y : VectorD d R) :
    liftV K x ⬝ᵥ liftV K y = algebraMap R K (x ⬝ᵥ y) :=
  ((algebraMap R K).map_dotProduct x y).symm

lemma liftV_mul (g : Mat d R) (x : VectorD d R) :
    liftV K (g *ᵥ x) = g.map (algebraMap R K) *ᵥ liftV K x :=
  funext ((algebraMap R K).map_mulVec g x)

variable (a : Fin d ≃ Fin s ⊕ Fin t)

def joinV (x : VectorD s R) (y : VectorD t R) : VectorD d R :=
  Sum.elim x y ∘ a

def injLeft : VectorD s R →ₗ[R] VectorD d R where
  toFun x := joinV a x 0
  map_add' x y := by ext i; simp only [joinV, Function.comp_apply, Pi.add_apply]; cases a i <;> simp
  map_smul' c x := by ext i; simp only [joinV, Function.comp_apply, Pi.smul_apply]; cases a i <;> simp

def injRight : VectorD t R →ₗ[R] VectorD d R where
  toFun y := joinV a 0 y
  map_add' x y := by ext i; simp only [joinV, Function.comp_apply, Pi.add_apply]; cases a i <;> simp
  map_smul' c x := by ext i; simp only [joinV, Function.comp_apply, Pi.smul_apply]; cases a i <;> simp

lemma joinV_dot (x x' : VectorD s R) (y y' : VectorD t R) :
    joinV a x y ⬝ᵥ joinV a x' y' = x ⬝ᵥ x' + y ⬝ᵥ y' := by
  unfold joinV
  rw [comp_equiv_dotProduct_comp_equiv, sumElim_dotProduct_sumElim]

lemma decompose (z : VectorD d R) :
    ∃ (x : VectorD s R) (y : VectorD t R), injLeft a x + injRight a y = z := by
  refine ⟨fun i => z (a.symm (.inl i)), fun j => z (a.symm (.inr j)), ?_⟩
  ext i
  simp only [Pi.add_apply, injLeft, injRight, LinearMap.coe_mk, AddHom.coe_mk, joinV,
    Function.comp_apply]
  cases h : a i <;> simp <;> rw [← h, a.symm_apply_apply]

lemma functional_vector (u : VectorD d R →ₗ[R] R) : ∃ w : VectorD d R, ∀ x, x ⬝ᵥ w = u x := by
  refine ⟨fun i => u (Pi.basisFun R (Fin d) i), fun x => ?_⟩
  have h := congrArg u ((Pi.basisFun R (Fin d)).sum_repr x)
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  exact h

def part {f : ℕ} (H : Mat d K) (L : VectorD f R →ₗ[R] VectorD d R)
    (M : VectorD t R →ₗ[R] VectorD d R) : VectorD f R →ₗ[R] VectorD t R →ₗ[R] K :=
  LinearMap.mk₂ R (fun x y => basic H (liftV K (L x)) (liftV K (M y)))
    (by intros; simp only [basic, map_add, add_dotProduct])
    (by intros; simp only [basic, map_smul, smul_dotProduct])
    (by intros; simp only [basic, map_add, mulVec_add, dotProduct_add])
    (by intros; simp only [basic, map_smul, mulVec_smul, dotProduct_smul])

lemma part_apply {f : ℕ} (H : Mat d K) (L : VectorD f R →ₗ[R] VectorD d R)
    (M : VectorD t R →ₗ[R] VectorD d R) (x y) :
    part H L M x y = basic H (liftV K (L x)) (liftV K (M y)) := rfl

variable {H : Mat d K} {g : Mat d R}

lemma inverse_coordinates (hinv : H * g.map (algebraMap R K) = 1) (w : VectorD d R) :
    ∃ (x' : VectorD s R) (y' : VectorD t R), ∀ z : VectorD d R,
    basic H (liftV K z) (liftV K (injLeft a x')) +
    basic H (liftV K z) (liftV K (injRight a y')) = algebraMap R K (z ⬝ᵥ w) := by
  obtain ⟨x', y', hxy⟩ := decompose a (g *ᵥ w)
  refine ⟨x', y', fun z => ?_⟩
  unfold basic
  rw [← dotProduct_add, ← mulVec_add, ← map_add, hxy, liftV_mul, mulVec_mulVec,
    hinv, one_mulVec, liftV_dot]

lemma inverse_left (hinv : H * g.map (algebraMap R K) = 1) (u : VectorD s R →ₗ[R] R) :
    ∃ (x' : VectorD s R) (y' : VectorD t R), ∀ x,
    part H (injLeft a) (injLeft a) x x' + part H (injLeft a) (injRight a) x y' =
       algebraMap R K (u x) := by
  obtain ⟨w, hw⟩ := functional_vector u
  obtain ⟨x', y', hxy⟩ := inverse_coordinates a hinv (joinV a w 0)
  refine ⟨x', y', fun x => ?_⟩
  apply (hxy (injLeft a x)).trans
  change algebraMap R K (joinV a x 0 ⬝ᵥ joinV a w 0) = _
  rw [joinV_dot, dotProduct_zero, add_zero, hw]

lemma inverse_right (hs : Hᵀ = H) (hinv : H * g.map (algebraMap R K) = 1)
    (u : VectorD t R →ₗ[R] R) :
    ∃ (x' : VectorD s R) (y' : VectorD t R), ∀ y,
    part H (injLeft a) (injRight a) x' y + part H (injRight a) (injRight a) y y' =
       algebraMap R K (u y) := by
  obtain ⟨w, hw⟩ := functional_vector u
  obtain ⟨x', y', hxy⟩ := inverse_coordinates a hinv (joinV a 0 w)
  refine ⟨x', y', fun y => ?_⟩
  rw [part_apply, basic_sym hs]
  apply (hxy (injRight a y)).trans
  change algebraMap R K (joinV a 0 y ⬝ᵥ joinV a 0 w) = _
  rw [joinV_dot, dotProduct_zero, zero_add, hw]

def mixedVec (e : Fin N ≃ Sym2 (Fin d)) (K : Type) [Field K] [Algebra R K]
    (x : VectorD s R) (y : VectorD t R) : Fin N → K :=
  pack e _ (symProduct_symm (liftV K (injLeft a x)) (liftV K (injRight a y)))

variable [CharZero K]

theorem mixed_pairing (e : Fin N ≃ Sym2 (Fin d)) {π : R →+* k}
    {p b b₀ t₀ u : R} {h f l : ℕ}
    (hs : Hᵀ = H) (hp : π p = 0) (hb : b = p ^ h * b₀) (hb₀ : b₀ * u = 1)
    (ht : (2 : R) = p ^ f * t₀) (hbn : algebraMap R K b ≠ 0)
    (hexp : h < 2 * l + f) (v : Fin r → VectorD d R)
    (hc : ∀ (i : Fin r) (x : VectorD s R) (y : VectorD t R),
      p ^ l ∣ (v i ⬝ᵥ injLeft a x) * (v i ⬝ᵥ injRight a y))
    (x x' : VectorD s R) (y y' : VectorD t R) :
    ∃ G : K, mixedVec a e K x y ⬝ᵥ
      (paired e H (fun i => liftV K (v i)) (algebraMap R K b) *ᵥ mixedVec a e K x' y') =
      part H (injLeft a) (injLeft a) x x' * part H (injRight a) (injRight a) y y' +
      part H (injLeft a) (injRight a) x y' * part H (injLeft a) (injRight a) x' y + G ∧
      reduces (algebraMap R K) π G 0 := by
  let z (x : VectorD s R) (y : VectorD t R) (i : Fin r) :=
    (v i ⬝ᵥ injLeft a x) * (v i ⬝ᵥ injRight a y)
  have hred := mixed_correction hp hb hb₀ ht hbn hexp (z x y) (z x' y')
    (fun i => hc i x y) (fun i => hc i x' y')
  obtain ⟨c, hc₀, hc₁⟩ := hred
  refine ⟨-algebraMap R K c, ?_, -c, by rw [map_neg], by rw [map_neg, hc₁, neg_zero]⟩
  rw [mixedVec, mixedVec, paired_coordinates, formB, mixed_trace hs, hc₀]
  simp only [part_apply, symProduct_eval, liftV_dot, z, map_mul, sub_eq_add_neg]

end Gerzon.Congruences.Covering
