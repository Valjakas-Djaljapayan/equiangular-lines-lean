import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Determinants of integral symmetric matrices with even diagonal.
Over ℤ/4ℤ an odd off-diagonal entry gives a 2 × 2 pivot of determinant
−1. The complementary block is again symmetric with even diagonal. -/
noncomputable section
namespace Gerzon.Even
open Matrix Finset
local notation "R" => ZMod 4
variable {d : ℕ}

private theorem oddEntry (C : Matrix (Fin d) (Fin d) R) (hu : 2 * C.det ≠ 0)
    (i : Fin d) : ∃ j, 2 * C i j ≠ 0 := by
  by_contra! h
  have hh : (C * C.adjugate) i i = C.det := by
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  apply hu
  rw [← hh, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← mul_assoc, h, zero_mul]

private theorem pivotDet (A : Matrix (Fin 2) (Fin 2) R) (hs : A.IsSymm)
    (he : ∀ i, 2 * A i i = 0) (h : 2 * A 0 1 ≠ 0) : A.det = -1 := by
  have h₀ : ∀ x y : R, 2 * x = 0 → 2 * y = 0 → x * y = 0 := by decide
  have h₁ : ∀ x : R, 2 * x ≠ 0 → x * x = 1 := by decide
  rw [Matrix.det_fin_two, hs.apply 0 1, h₀ _ _ (he 0) (he 1), h₁ _ h, zero_sub]

private theorem pivotEven (A : Matrix (Fin 2) (Fin 2) R) (hs : A.IsSymm)
    (he : ∀ i, 2 * A i i = 0) (X : Matrix (Fin 2) (Fin d) R) (i : Fin d) :
    2 * (Xᵀ * A * X) i i = 0 := by
  have h4 : (4 : R) = 0 := by decide
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hs.apply 0 1]
  calc
    _ = (2 * A 0 0) * X 0 i ^ 2 + (2 * A 1 1) * X 1 i ^ 2 +
        4 * A 0 1 * X 0 i * X 1 i := by ring
    _ = 0 := by rw [he 0, he 1, h4]; ring

private theorem eliminate (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin d) R)
    (D : Matrix (Fin d) (Fin d) R) (ha : A.IsSymm) (hd : D.IsSymm)
    (he : ∀ i, 2 * A i i = 0) (hf : ∀ i, 2 * D i i = 0) (h : 2 * A 0 1 ≠ 0) :
    ∃ M : Matrix (Fin d) (Fin d) R, M.IsSymm ∧ (∀ i, 2 * M i i = 0) ∧
      (fromBlocks A B Bᵀ D).det = -M.det := by
  have hdet := pivotDet A ha he h
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one.neg
  let X := A⁻¹ * B
  have hx : A * X = B := by
    unfold X
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hb : Bᵀ * X = Xᵀ * A * X := by
    calc
      _ = (A * X)ᵀ * X := by rw [hx]
      _ = _ := by rw [Matrix.transpose_mul, ha.eq]
  refine ⟨D - Bᵀ * X, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [hb, Matrix.transpose_sub, hd.eq, Matrix.transpose_mul (Xᵀ * A) X, Matrix.transpose_mul Xᵀ A,
      Matrix.transpose_transpose X, ha.eq, Matrix.mul_assoc Xᵀ A X]
  · intro i
    rw [hb, Matrix.sub_apply, mul_sub, hf, pivotEven A ha he X i, sub_zero]
  let K : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) R := fromBlocks 1 (-X) 0 1
  have hk : K.det = 1 := by
    unfold K
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  have htri : fromBlocks A B Bᵀ D * K = fromBlocks A 0 Bᵀ (D - Bᵀ * X) := by
    unfold K
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, hx, neg_add_cancel]
    rw [add_comm, ← sub_eq_add_neg]
  rw [← mul_one (fromBlocks A B Bᵀ D).det, ← hk, ← Matrix.det_mul, htri,
    Matrix.det_fromBlocks_zero₁₂, hdet, neg_one_mul]

private theorem reduce (C : Matrix (Fin (d + 2)) (Fin (d + 2)) R)
    (hs : C.IsSymm) (he : ∀ i, 2 * C i i = 0) (hu : 2 * C.det ≠ 0) :
    ∃ M : Matrix (Fin d) (Fin d) R, M.IsSymm ∧ (∀ i, 2 * M i i = 0) ∧
      C.det = -M.det := by
  let e₀ : (Fin 2 ⊕ Fin d) ≃ Fin (d + 2) :=
    Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let i := e₀ (Sum.inl 0)
  let k := e₀ (Sum.inl 1)
  obtain ⟨j, hj⟩ := oddEntry C hu i
  have hik : i ≠ k := e₀.injective.ne (by simp)
  have hij : i ≠ j := by intro hi; apply hj; rw [← hi]; exact he i
  let e := e₀.trans (Equiv.swap k j)
  have h₀ : e (Sum.inl 0) = i := Equiv.swap_apply_of_ne_of_ne hik hij
  have h₁ : e (Sum.inl 1) = j := Equiv.swap_apply_left k j
  let U := C.submatrix e e
  have hcross : U.toBlocks₂₁ = U.toBlocks₁₂ᵀ := by
    ext u v
    exact hs.apply (e (Sum.inl v)) (e (Sum.inr u))
  have hh : 2 * U.toBlocks₁₁ 0 1 ≠ 0 := by
    change 2 * C (e (Sum.inl 0)) (e (Sum.inl 1)) ≠ 0
    rwa [h₀, h₁]
  obtain ⟨M, hM, hm, hd⟩ := eliminate U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₂
    (Matrix.IsSymm.ext fun u v => hs.apply (e (Sum.inl u)) (e (Sum.inl v)))
    (Matrix.IsSymm.ext fun u v => hs.apply (e (Sum.inr u)) (e (Sum.inr v)))
    (fun u => he (e (Sum.inl u))) (fun u => he (e (Sum.inr u))) hh
  rw [← hcross, Matrix.fromBlocks_toBlocks] at hd
  exact ⟨M, hM, hm, (Matrix.det_submatrix_equiv_self e C).symm.trans hd⟩

private theorem det_sign (C : Matrix (Fin d) (Fin d) R) (hs : C.IsSymm)
    (he : ∀ i, 2 * C i i = 0) (hd : d % 2 = 0) (hu : 2 * C.det ≠ 0) :
    C.det = if d % 4 = 2 then -1 else 1 := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => omega
  | more d ih _ =>
    obtain ⟨M, hM, hm, hdet⟩ := reduce C hs he hu
    have hm' : 2 * M.det ≠ 0 := by
      rw [hdet, mul_neg, neg_ne_zero] at hu
      exact hu
    rw [hdet, ih M hM hm (by omega) hm']
    split_ifs <;> first | omega | rfl

private theorem castEven (z : ℤ) : 2 * (z : R) = 0 ↔ z % 2 = 0 := by
  have hc : 2 * (z : R) = ((2 * z : ℤ) : R) := by simp
  rw [hc, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

/-- In dimension 2 mod 4, odd determinant and even diagonal force
determinant 3 mod 4. -/
theorem det_mod {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (hs : C.IsSymm)
    (he : ∀ i, C i i % 2 = 0) (h : d % 4 = 2) (hu : C.det % 2 = 1) :
    C.det % 4 = 3 := by
  let f := Int.castRingHom R
  let A := f.mapMatrix C
  have ha : A.IsSymm := Matrix.IsSymm.ext fun i j => congrArg f (hs.apply i j)
  have hd : A.det = (C.det : R) := (f.map_det C).symm
  have hh : 2 * A.det ≠ 0 := by rw [hd, Ne, castEven]; omega
  have hdet := det_sign A ha (fun i => (castEven _).mpr (he i)) (by omega) hh
  rw [hd, if_pos h] at hdet
  have hcast : (C.det : R) = ((-1 : ℤ) : R) := by simpa using hdet
  have hm := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hcast
  norm_num at hm
  omega

end Gerzon.Even
end
