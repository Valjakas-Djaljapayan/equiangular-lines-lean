import EvenDet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The discriminant obstruction in §9.2. The parity of the dual pairing matrix
is not needed here. Its first column is automatically even from the product. -/
namespace Gerzon.Even
open Matrix Finset
variable {r : ℕ}

private lemma first_column {A M : Matrix (Fin (r+1)) (Fin (r+1)) ℤ}
    (ho : A 0 0 % 4 = 1) (he : ∀ i : Fin r, A i.succ 0 % 2 = 0)
    (hm : M*A = 2 • (1 : Matrix _ _ ℤ)) (i : Fin (r+1)) : 2 ∣ M i 0 := by
  have h := congrArg (fun X : Matrix (Fin (r+1)) (Fin (r+1)) ℤ => X i 0) hm
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, two_smul, Matrix.add_apply] at h
  have hrest : (2 : ℤ) ∣ ∑ j : Fin r, M i j.succ * A j.succ 0 := by
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (he j)) _
  obtain ⟨t, ht⟩ := hrest
  have ho' : A 0 0 = 2*(A 0 0/2)+1 := by omega
  rw [ht,ho'] at h
  refine ⟨(1 : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) i 0 - t - M i 0 * (A 0 0/2), ?_⟩
  linarith only [h]

private lemma unimodular {A B M : Matrix (Fin (r+1)) (Fin (r+1)) ℤ}
    (ha : 0 < A.det) (hab : A.det = 2^r * B.det)
    (hm : M*A = 2 • (1 : Matrix _ _ ℤ)) (he : ∀ i, 2 ∣ M i 0) : B.det = 1 := by
  have hem : (2 : ℤ) ∣ M.det := by
    rw [Matrix.det_succ_column_zero]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (he i) _) _
  obtain ⟨k, hk⟩ := hem
  have hi : M*A = (2:ℤ) • (1 : Matrix _ _ ℤ) := by simpa only [two_smul] using hm
  have hdet := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hk, hab] at hdet
  have hpow : (0:ℤ) < 2^(r+1) := by positivity
  have hkr : k * B.det = 1 := by
    apply mul_left_cancel₀ hpow.ne'
    rw [mul_one]
    exact Eq.trans (by ring) hdet
  have hbd : B.det ∣ (1:ℤ) := ⟨k, by rw [mul_comm,hkr]⟩
  have hp := Int.le_of_dvd (by decide : (0:ℤ)<1) hbd
  rw [hab] at ha
  have hpos : 0 < B.det := pos_of_mul_pos_right ha (by positivity)
  omega

private lemma det_upper (A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (h : ∀ i : Fin r, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

private lemma det_lower (A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (h : ∀ i : Fin r, A 0 i.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h]

private lemma pow_mod4 {a : ℤ} (h : a % 4 = 1) (n : ℕ) : a^n % 4 = 1 := by
  induction n with
  | zero => rw [pow_zero]; decide
  | succ n ih => rw [pow_succ,Int.mul_emod,ih,h]; decide

/-- Eliminate the first column without division by the pivot. -/
private lemma det_condense (B : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (C : Matrix (Fin r) (Fin r) ℤ)
    (hC : ∀ i j, C i j = B 0 0 * B i.succ j.succ - B i.succ 0 * B 0 j.succ)
    (hu : B.det = 1) (hB : B 0 0 % 4 = 1) :
    C.det % 4 = 1 := by
  let E : Matrix (Fin (r+1)) (Fin (r+1)) ℤ := Matrix.of fun i =>
    Fin.cases (fun j => if j=0 then (1:ℤ) else 0)
      (fun k j => (if j=0 then -B k.succ 0 else 0) + (if j=k.succ then B 0 0 else 0)) i
  have hE : E.det = B 0 0 ^ r := by
    rw [det_lower E (by intro i; simp [E])]
    have he : E.submatrix Fin.succ Fin.succ = Matrix.diagonal (fun _ => B 0 0) := by
      ext i j
      simp [E, Matrix.diagonal_apply, eq_comm]
    rw [he, Matrix.det_diagonal]
    simp [E]
  have h0 : (E*B) 0 0 = B 0 0 := by
    simp [E, Matrix.mul_apply]
  have h1 (i : Fin r) (j : Fin (r+1)) :
      (E*B) i.succ j = B 0 0 * B i.succ j - B i.succ 0 * B 0 j := by
    simp [E, Matrix.mul_apply, add_mul, ite_mul, Finset.sum_add_distrib]
    ring
  have h2 (i : Fin r) : (E*B) i.succ 0 = 0 := by rw [h1]; ring
  have h3 : (E*B).submatrix Fin.succ Fin.succ = C := by
    ext i j
    rw [Matrix.submatrix_apply,h1,hC]
  have h := det_upper (E*B) h2
  rw [h3, h0, Matrix.det_mul, hE, hu, mul_one] at h
  have hh := pow_mod4 hB r
  rw [h, Int.mul_emod, hB, one_mul, Int.emod_emod] at hh
  exact hh

theorem impossible
    (A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) (hs : A.IsSymm)
    (hp : 0 < A.det) (hr : r%4=2) (ho : A 0 0 % 4 = 1)
    (he : ∀ i : Fin r, A 0 i.succ % 2 = 0)
    (hc : ∀ i j : Fin r, A i.succ j.succ % 2 = 0)
    (hd : ∀ i : Fin r, A i.succ i.succ % 4 = 0)
    (hi : ∃ M : Matrix (Fin (r+1)) (Fin (r+1)) ℤ, (∀ i, M i i % 2 = 0) ∧
      M.IsSymm ∧ M*A=2 • (1 : Matrix _ _ ℤ)) : False := by
  obtain ⟨M,_,_,hm⟩ := hi
  have he' (i : Fin r) : A i.succ 0 % 2 = 0 := by rw [hs.apply, he]
  let B : Matrix (Fin (r+1)) (Fin (r+1)) ℤ :=
    Matrix.of fun i j => if i=0 then A i j else A i j / 2
  let D : Matrix (Fin (r+1)) (Fin (r+1)) ℤ :=
    Matrix.diagonal fun i => if i=0 then 1 else 2
  have hAB : A = D * B := by
    ext i j
    induction i using Fin.cases with
    | zero => simp [D,B]
    | succ i =>
      simp [D,B]
      induction j using Fin.cases with
      | zero => have := he' i; omega
      | succ j => have := hc i j; omega
  have hD : D.det = 2^r := by
    unfold D
    rw [Matrix.det_diagonal,Fin.prod_univ_succ]
    simp
  have hu : B.det = 1 := by
    apply unimodular hp _ hm (first_column ho he' hm)
    rw [hAB,Matrix.det_mul,hD]
  let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
    B 0 0 * B i.succ j.succ - B i.succ 0 * B 0 j.succ
  have hoB : B 0 0 % 4 = 1 := by simpa [B] using ho
  have hC := det_condense B C (fun _ _ => rfl) hu hoB
  have hleft (i : Fin r) : B 0 i.succ = 2 * B i.succ 0 := by
    simp [B, hs.apply 0 i.succ]
    have := he i
    omega
  have hsym : C.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have hsB : B j.succ i.succ = B i.succ j.succ := by simp [B, hs.apply i.succ j.succ]
    simp only [C, Matrix.of_apply, hsB, hleft i, hleft j]
    ring
  have hdg (i : Fin r) : C i i % 2 = 0 := by
    have hei : B i.succ i.succ % 2 = 0 := by
      simp [B]
      have := hd i
      omega
    change (B 0 0 * B i.succ i.succ - B i.succ 0 * B 0 i.succ) % 2 = 0
    rw [hleft i, Int.sub_emod,Int.mul_emod,hei, Int.mul_emod (B i.succ 0)]
    simp
  have := det_mod C hsym hdg hr (by omega)
  omega

end Gerzon.Even
