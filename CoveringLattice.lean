import CoveringWindow
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Lifting the split residue coordinates without a completion. The columns of
U lift the residue basis, Y records coordinates of generators modulo p^e,
and Z records the errors in the lattice. The identity
G (I - p^e Z) = G U Y permits clearing all denominators at once, with a
single determinant prime to p. Here G is allowed to be singular.
-/
noncomputable section
namespace Gerzon.Congruences.Covering
open Matrix
open scoped Classical
variable {m n d p e : ℕ}

abbrev IntMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
abbrev IntVec (n : ℕ) := Fin n → ℤ
abbrev RealMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

lemma kernel_descent {A : IntMat n m} (hp : 2 ≤ p)
    (hk : ∀ z : IntVec m, A *ᵥ z = 0 → ∀ i, (p : ℤ) ∣ z i)
    {z : IntVec m} (hz : A *ᵥ z = 0) : z = 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hall (r : ℕ) : ∀ w : IntVec m, A *ᵥ w = 0 → ∀ i, (p : ℤ) ^ r ∣ w i := by
    induction r with
    | zero => intro w _ i; rw [pow_zero]; exact one_dvd _
    | succ r ih =>
      intro w hw i
      choose u hu using hk w hw
      have he : w = (p : ℤ) • u := funext hu
      have hz' : A *ᵥ u = 0 := by
        rw [he, mulVec_smul] at hw
        ext j
        have hj := congrFun hw j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left hp0
      obtain ⟨a, ha⟩ := ih u hz' i
      exact ⟨a, by rw [hu, ha, pow_succ', mul_assoc]⟩
  ext i
  change z i = 0
  by_contra hne
  have h := Int.natAbs_dvd_natAbs.mpr (hall (z i).natAbs z hz i)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h
  exact (show (z i).natAbs < 2 ^ (z i).natAbs from Nat.lt_two_pow_self).not_le
    ((Nat.pow_le_pow_left hp _).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h))

lemma residue_det [Fact p.Prime] (he : 0 < e) (Z : IntMat n n) :
    ¬(p : ℤ) ∣ (1 - (p : ℤ) ^ e • Z).det := by
  have hW : (1 - (p : ℤ) ^ e • Z).map (fun z : ℤ => (z : ZMod p)) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [Matrix.one_apply, h, he.ne']
  intro hd
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  rw [Int.cast_det, hW, det_one] at hh
  exact one_ne_zero hh

lemma scaled_gram {G : IntMat n n} (hg : Gᵀ = G) (U : IntMat n m) (M : IntMat m n)
    (δ : ℤ) (he : δ • G = G * U * M) :
    Mᵀ * (Uᵀ * G * U) * M = δ ^ 2 • G := by
  have ht := congrArg Matrix.transpose he
  rw [transpose_smul, transpose_mul, transpose_mul, hg] at ht
  calc
    _ = (Mᵀ * (Uᵀ * G)) * U * M := by simp only [Matrix.mul_assoc]
    _ = (δ • G) * U * M := by rw [← ht]
    _ = _ := by rw [Matrix.smul_mul, Matrix.smul_mul, ← he, smul_smul, sq]

lemma lifted_coordinates [Fact p.Prime] (he : 0 < e) (G : IntMat n n) (U : IntMat n m)
    (Y : IntMat m n) (Z : IntMat n n)
    (h : G = G * U * Y + (p : ℤ) ^ e • (G * Z)) :
    ∃ (M : IntMat m n) (δ : ℤ), ¬(p : ℤ) ∣ δ ∧ δ • G = G * U * M ∧
    ∀ i j, (p : ℤ) ^ e ∣ Y i j → (p : ℤ) ^ e ∣ M i j := by
  let W : IntMat n n := 1 - (p : ℤ) ^ e • Z
  have hW : G * W = G * U * Y := by
    unfold W
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    exact sub_eq_of_eq_add h
  let M := Y * W.adjugate
  refine ⟨M, W.det, residue_det he Z, ?_, ?_⟩
  · unfold M
    rw [← Matrix.mul_assoc, ← hW, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  · have hm : M = W.det • Y + (p : ℤ) ^ e • (M * Z) := by
      have hr : M * W = W.det • Y := by
        unfold M
        rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
      have hh : M - (p : ℤ) ^ e • (M * Z) = W.det • Y := by
        calc
          _ = M * (1 - (p : ℤ) ^ e • Z) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
          _ = _ := hr
      exact sub_eq_iff_eq_add.mp hh
    intro i j hij
    rw [hm, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right hij _) (dvd_mul_right _ _)

lemma lifted_nonsingular {G : IntMat n n} (hg : Gᵀ = G) {U : IntMat n m} {M : IntMat m n}
    {δ : ℤ} (hp : 2 ≤ p) (hδ : ¬(p : ℤ) ∣ δ)
    (he : δ • G = G * U * M) (hk : ∀ z : IntVec m, (G * U) *ᵥ z = 0 → ∀ i, (p : ℤ) ∣ z i) :
    (Uᵀ * G * U).det ≠ 0 := by
  have ht := congrArg Matrix.transpose he
  rw [transpose_smul, transpose_mul, transpose_mul, hg] at ht
  have ht' : δ • (G * U) = Mᵀ * (Uᵀ * G * U) := by
    rw [← Matrix.smul_mul, ht, Matrix.mul_assoc]
  have hd : δ ≠ 0 := fun h => hδ (by rw [h]; exact dvd_zero _)
  intro hzero
  obtain ⟨z, hz, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  apply hz
  apply kernel_descent hp hk
  have hu : δ • ((G * U) *ᵥ z) = 0 := by
    rw [← smul_mulVec_assoc, ht', ← mulVec_mulVec, hker, mulVec_zero]
  ext i
  have hi := congrFun hu i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hd

lemma lifted_dimension {G : IntMat n n} (W : RealMat d n)
    (hg : G.map (Int.castRingHom ℝ) = Wᵀ * W) {U : IntMat n m}
    (hd : (Uᵀ * G * U).det ≠ 0) : m ≤ d := by
  let A := (Uᵀ * G * U).map (Int.castRingHom ℝ)
  have ha : A.det ≠ 0 := by
    change ((Uᵀ * G * U).map (fun z : ℤ => (z : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hd
  have hr := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr ha))
  rw [Fintype.card_fin] at hr
  let B := U.map (Int.castRingHom ℝ)
  have he : A = (Bᵀ * Wᵀ) * (W * B) := by
    unfold A B
    rw [Matrix.map_mul, Matrix.map_mul, hg]
    simp only [Matrix.mul_assoc]
    rfl
  have hh := Matrix.rank_mul_le_left (Bᵀ * Wᵀ) (W * B)
  rw [← he, hr] at hh
  have hs := Matrix.rank_le_card_width (Bᵀ * Wᵀ)
  rw [Fintype.card_fin] at hs
  exact hh.trans hs

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
variable {m n d p e : ℕ}

def synth (W : RealMat d n) : IntVec n →ₗ[ℤ] (Fin d → ℝ) where
  toFun x := W *ᵥ (Int.castRingHom ℝ ∘ x)
  map_add' x y := by
    rw [show Int.castRingHom ℝ ∘ (x + y) =
        (Int.castRingHom ℝ ∘ x) + (Int.castRingHom ℝ ∘ y) by ext i; simp, mulVec_add]
  map_smul' a x := by
    rw [show Int.castRingHom ℝ ∘ (a • x) =
      a • (Int.castRingHom ℝ ∘ x) by ext i; simp [zsmul_eq_mul], mulVec_smul]
    rfl

/-- The integer span of the columns, expressed as the image of ℤⁿ. -/
abbrev lattice (W : RealMat d n) := LinearMap.range (synth W)

def generator (W : RealMat d n) (i : Fin n) : lattice W :=
  (synth W).rangeRestrict (Pi.single i 1)

lemma generator_val (W : RealMat d n) (i : Fin n) : (generator W i).val = Wᵀ i := by
  change W *ᵥ (Int.castRingHom ℝ ∘ Pi.single i (1 : ℤ)) = _
  have he : Int.castRingHom ℝ ∘ Pi.single i (1 : ℤ) = Pi.single i 1 := by
    ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [he, Matrix.mulVec_single_one]

lemma lattice_eq_span (W : RealMat d n) : lattice W = Submodule.span ℤ (Set.range Wᵀ) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have he : synth W z = ∑ i, z i • Wᵀ i := by
      ext j
      simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
        Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
        zsmul_eq_mul, transpose_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← generator_val W i]
    exact (generator W i).property

/-- Coordinate form of an isomorphism Λ/p^eΛ ≃ (ℤ/p^e)^m. A split basis
is ordered so that the first and second coordinate blocks are the two
summands. This formulation uses the composite map on Λ. -/
structure ResidueBasis (W : RealMat d n) (p e m : ℕ) where
  coord : lattice W →ₗ[ℤ] (Fin m → ZMod (p ^ e))
  onto : Function.Surjective coord
  kernel : ∀ x, coord x = 0 → ∃ y, x = (p : ℤ) ^ e • y

def presented {W : RealMat d n} (L : ResidueBasis W p e m) :
    IntVec n →ₗ[ℤ] (Fin m → ZMod (p ^ e)) :=
  L.coord.comp (synth W).rangeRestrict

lemma presented_surjective {W : RealMat d n} (L : ResidueBasis W p e m) :
    Function.Surjective (presented L) := by
  intro x
  obtain ⟨u, hu⟩ := L.onto x
  obtain ⟨z, hz⟩ := u.property
  exact ⟨z, (congrArg L.coord (show (synth W).rangeRestrict z = u from Subtype.ext hz)).trans hu⟩

variable {W : RealMat d n} {G : IntMat n n}

lemma gram_synth (hg : G.map (Int.castRingHom ℝ) = Wᵀ * W) (x : IntVec n) :
    Int.castRingHom ℝ ∘ (G *ᵥ x) = Wᵀ *ᵥ synth W x := by
  have he : Int.castRingHom ℝ ∘ (G *ᵥ x) =
      G.map (Int.castRingHom ℝ) *ᵥ (Int.castRingHom ℝ ∘ x) :=
    funext ((Int.castRingHom ℝ).map_mulVec G x)
  rw [he, hg, ← mulVec_mulVec]
  rfl

lemma presented_kernel (hg : G.map (Int.castRingHom ℝ) = Wᵀ * W)
    (L : ResidueBasis W p e m) (x : IntVec n) (hx : G *ᵥ x = 0) : presented L x = 0 := by
  have h : Wᵀ *ᵥ synth W x = 0 := by
    rw [← gram_synth hg, hx]
    ext i; simp
  have hs : synth W x = 0 := by
    have hh := congrArg (fun y => (Int.castRingHom ℝ ∘ x) ⬝ᵥ y) h
    simp only [dotProduct_mulVec, vecMul_transpose, dotProduct_zero] at hh
    exact dotProduct_self_eq_zero.mp hh
  have hz : (synth W).rangeRestrict x = 0 := Subtype.ext hs
  change L.coord ((synth W).rangeRestrict x) = _
  rw [hz, map_zero]

lemma present_remainder (hg : G.map (Int.castRingHom ℝ) = Wᵀ * W)
    (L : ResidueBasis W p e m) (x : IntVec n) (hx : presented L x = 0) :
    ∃ z : IntVec n, G *ᵥ x = (p : ℤ) ^ e • (G *ᵥ z) := by
  obtain ⟨y, hy⟩ := L.kernel ((synth W).rangeRestrict x) hx
  obtain ⟨z, hz⟩ := y.property
  have hs : synth W x = (p : ℤ) ^ e • synth W z := by
    rw [hz]
    exact congrArg Subtype.val hy
  refine ⟨z, ?_⟩
  have he : Int.castRingHom ℝ ∘ (G *ᵥ x) = (p : ℤ) ^ e • (Int.castRingHom ℝ ∘ (G *ᵥ z)) := by
    rw [gram_synth hg, gram_synth hg, hs, mulVec_smul]
  ext i
  have hi := congrFun he i
  simp [zsmul_eq_mul] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  exact_mod_cast hi

lemma present_lift (L : ResidueBasis W p e m) :
    ∃ U : IntMat n m, ∀ z : IntVec m, presented L (U *ᵥ z) = fun i => (z i : ZMod (p ^ e)) := by
  choose u hu using fun i : Fin m => presented_surjective L (Pi.single i 1)
  let U : IntMat n m := Matrix.of fun j i => u i j
  refine ⟨U, fun z => ?_⟩
  have he : U *ᵥ z = ∑ i, z i • u i := by
    ext j
    simp only [mulVec, dotProduct, U, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he, map_sum]
  ext i
  simp only [map_smul, hu, Finset.sum_apply, Pi.smul_apply]
  simp [Pi.single_apply, zsmul_eq_mul, mul_ite]

lemma presentation_matrices [Fact p.Prime] (he : 0 < e)
    (hg : G.map (Int.castRingHom ℝ) = Wᵀ * W) (L : ResidueBasis W p e m) :
    ∃ (U : IntMat n m) (Y : IntMat m n) (Z : IntMat n n),
      (∀ z : IntVec m, (G * U) *ᵥ z = 0 → ∀ i, (p : ℤ) ∣ z i) ∧
      G = G * U * Y + (p : ℤ) ^ e • (G * Z) ∧
      (∀ j i, L.coord (generator W j) i = 0 → (p : ℤ) ^ e ∣ Y i j) := by
  obtain ⟨U, hU⟩ := present_lift L
  let Y : IntMat m n := Matrix.of fun i j => (L.coord (generator W j) i).val
  have hY (i j) : (Y i j : ZMod (p ^ e)) = L.coord (generator W j) i := by
    simp [Y, ZMod.natCast_zmod_val]
  have h0 (j : Fin n) : presented L (Pi.single j 1 - U *ᵥ Yᵀ j) = 0 := by
    rw [map_sub, hU, sub_eq_zero]
    exact funext (fun i => (hY i j).symm)
  choose z hz using fun j => present_remainder hg L _ (h0 j)
  let Z : IntMat n n := Matrix.of fun i j => z j i
  refine ⟨U, Y, Z, ?_, ?_, ?_⟩
  · intro x hx i
    rw [← mulVec_mulVec] at hx
    have h := presented_kernel hg L _ hx
    rw [hU] at h
    have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (p ^ e)).mp (congrFun h i)
    rw [Nat.cast_pow] at hi
    exact dvd_trans (dvd_pow_self _ he.ne') hi
  · ext i j
    have h := hz j
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, mulVec_mulVec, sub_eq_iff_eq_add'] at h
    exact congrFun h i
  · intro j i h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((hY i j).trans h)
    rw [Nat.cast_pow] at hd
    exact hd

end Gerzon.Congruences.Covering
