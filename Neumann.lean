import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Rank
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic

/-! Odd reciprocal theorem in the angle-localization proof. A root accounting
for more than half the degree of a monic integral polynomial is integral. -/
noncomputable section
namespace Gerzon.OddAngle
open Polynomial Finset Matrix Gerzon.Geometry
open scoped Classical
set_option maxHeartbeats 700000
variable {q : ℝ} {P : ℤ[X]} {n m : ℕ}

lemma vanishing {x : ℝ} {p : ℤ[X]} (h : 0 < rootMultiplicity x (p.map (algebraMap ℤ ℝ))) :
    aeval x p = 0 := by
  have hv := (rootMultiplicity_pos'.mp h).2
  rwa [aeval_def,← eval_map]


lemma simple (hx : IsIntegral ℤ q) :
    rootMultiplicity q ((minpoly ℤ q).map (algebraMap ℤ ℝ)) ≤ 1 := by
  by_contra! hbig
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hbig
  rw [Function.iterate_one,derivative_map] at h
  have hh : aeval q (derivative (minpoly ℤ q)) = 0 := by
    rw [aeval_def,← eval_map]; exact h
  have hd := minpoly.isIntegrallyClosed_dvd hx hh
  have hpos := minpoly.natDegree_pos hx
  have hn : derivative (minpoly ℤ q) ≠ 0 :=
    fun h0 => hpos.ne' (natDegree_eq_zero_of_derivative_eq_zero h0)
  exact not_le_of_gt (natDegree_derivative_lt hpos.ne') (natDegree_le_of_dvd hd hn)

lemma weight (hx : IsIntegral ℤ q) (hmin : 2 ≤ (minpoly ℤ q).natDegree)
    (j : ℕ) (p : ℤ[X]) (hj : j ≤ rootMultiplicity q (p.map (algebraMap ℤ ℝ))) :
    2*j ≤ p.natDegree := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hh : 0 < rootMultiplicity q (p.map (algebraMap ℤ ℝ)) := by omega
    have hn := (rootMultiplicity_pos'.mp hh).1
    obtain ⟨c,rfl⟩ := minpoly.isIntegrallyClosed_dvd hx (vanishing hh)
    rw [Polynomial.map_mul] at hn hj
    rw [rootMultiplicity_mul hn] at hj
    have hc : c ≠ 0 := by intro h0; simp [h0] at hn
    have := simple hx
    have := ih c (by have := simple hx; omega)
    rw [natDegree_mul (minpoly.ne_zero hx) hc]
    omega

lemma heavy (hP : P.Monic)
    (hh : P.natDegree < 2*rootMultiplicity q (P.map (algebraMap ℤ ℝ))) :
    ∃ z : ℤ, (z:ℝ)=q := by
  have hi : IsIntegral ℤ q := ⟨P,hP,vanishing (by omega)⟩
  have hr : q ∈ (algebraMap ℤ ℝ).range := by
    by_contra hn
    have h := weight hi ((minpoly.two_le_natDegree_iff hi).mpr hn) _ P le_rfl
    omega
  exact hr

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

lemma spectral_product {A B : Mat n ℝ} (hq : B = q • (1 : Mat n ℝ) - A)
    (h : B.IsHermitian) :
    A.charpoly = ∏ i, (X-C q + C (h.eigenvalues i) : ℝ[X]) := by
  let U : Mat n ℝ := h.eigenvectorUnitary
  let f := h.eigenvalues
  have hu : star U * U = 1 := unitary.coe_star_mul_self _
  have ha : B = U * diagonal f * star U := by simpa [U,f] using h.spectral_theorem
  have hb : B * U = U * diagonal f := by
    calc
      B * U = (U * diagonal f * star U) * U := congrArg (fun T => T * U) ha
      _ = _ := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
  let D : Mat n ℝ →+* Mat n ℝ[X] := (C : ℝ →+* ℝ[X]).mapMatrix
  have hd : D B * D U = D U * D (diagonal f) := by rw [← map_mul,← map_mul,hb]
  have hh : charmatrix A = (X-C q) • (1 : Mat n ℝ[X]) + D B := by
    ext i j
    by_cases hne : i = j
    · subst j
      simp [D,hq,smul_apply]
    simp [D,hq,smul_apply,hne]
  let g := fun i => (X-C q + C (f i) : ℝ[X])
  have hg : diagonal g = (X-C q) • (1 : Mat n ℝ[X]) + D (diagonal f) := by
    ext i j
    by_cases hne : i = j
    · subst j; simp [g,D,smul_apply]
    simp [D,smul_apply,hne]
  have hm : charmatrix A * D U = D U * diagonal g := by
    rw [hh,hg,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,hd]
  have hu' : (D U).det ≠ 0 := by
    have e : D (star U) * D U = 1 := by rw [← map_mul,hu,map_one]
    have he := congrArg Matrix.det e
    rw [det_mul,det_one] at he
    intro hz
    rw [hz,mul_zero] at he
    exact zero_ne_one he
  have he := congrArg Matrix.det hm
  rw [det_mul,det_mul,mul_comm (D U).det,det_diagonal] at he
  exact mul_right_cancel₀ hu' he

lemma many {A B : Mat n ℝ} (hq : B = q • (1 : Mat n ℝ) - A)
    (h : B.IsHermitian) : n ≤ B.rank + rootMultiplicity q A.charpoly := by
  let G := univ.filter fun i => h.eigenvalues i = 0
  have hc : G.card + B.rank = n := by
    rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hh : (univ.filter fun i => h.eigenvalues i ≠ 0) = univ \ G := by
      ext i
      simp [G]
    rw [hh,add_comm,Finset.card_sdiff_add_card_eq_card (subset_univ G),card_univ,Fintype.card_fin]
  have hm : G.card ≤ rootMultiplicity q A.charpoly := by
    rw [le_rootMultiplicity_iff A.charpoly_monic.ne_zero,spectral_product hq h]
    let f := fun i => (X-C q + C (h.eigenvalues i) : ℝ[X])
    have ha : ∏ i ∈ G, f i = (X-C q)^G.card := by
      calc
        _ = ∏ _i ∈ G, (X-C q : ℝ[X]) := prod_congr rfl fun i hi => by
            simp only [f,(mem_filter.mp hi).2,map_zero,add_zero]
        _ = _ := prod_const _
    rw [← ha]
    exact Finset.prod_dvd_prod_of_subset G univ f (subset_univ _)
  omega

lemma low_rank_integer (Z : Mat n ℤ) {B : Mat n ℝ}
    (he : B = q • (1 : Mat n ℝ) - Z.map (algebraMap ℤ ℝ))
    (hh : B.IsHermitian) (hr : 2*B.rank < n) : ∃ z : ℤ, (z : ℝ) = q := by
  refine heavy Z.charpoly_monic ?_
  rw [← charpoly_map,charpoly_natDegree_eq_dim,Fintype.card_fin]
  have := many he hh
  omega

lemma reduction_full (Z : Mat n ℤ)
    (h : (algebraMap ℤ (ZMod 2)).mapMatrix Z = 1) :
    ((algebraMap ℤ ℝ).mapMatrix Z).rank = n := by
  let π := algebraMap ℤ (ZMod 2)
  let f := algebraMap ℤ ℝ
  have hd : Z.det ≠ 0 := by
    intro hz
    have he := π.map_det Z
    change π.mapMatrix Z = 1 at h
    rw [hz,map_zero,h,det_one] at he
    exact zero_ne_one he
  have hr : (f.mapMatrix Z).det ≠ 0 := by
    rw [← f.map_det]
    change (Z.det:ℝ) ≠ 0
    exact_mod_cast hd
  simpa using Matrix.rank_of_isUnit (f.mapMatrix Z)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hr))

def signA (x : Fin n → Vec m) (i j : Fin n) : ℤ :=
  if i = j then 0 else if ip (x i) (x j) < 0 then 1 else -1

def scaledGram (x : Fin n → Vec m) (q : ℝ) : Mat n ℝ :=
  Matrix.of fun i j => q * ip (x i) (x j)

lemma gram_rank (x : Fin n → Vec m) (q : ℝ) : (scaledGram x q).rank ≤ m := by
  have he : scaledGram x q = (q • (columns x)ᵀ) * columns x := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [scaledGram,ip,Matrix.of_apply,columns,transpose_apply,Matrix.smul_apply,
      smul_eq_mul,mul_sum,mul_assoc]
  rw [he]
  exact (rank_mul_le_right _ _).trans (by simpa using (columns x).rank_le_card_height)

lemma gram_symm (x : Fin n → Vec m) (q : ℝ) : (scaledGram x q).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,star_trivial,scaledGram,Matrix.of_apply,ip]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma seidel {x : Fin n → Vec m} {a : ℝ} (h : System x a) (ha : 0 < a) :
    scaledGram x a⁻¹ = a⁻¹ • (1 : Mat n ℝ) -
      (Matrix.of (signA x)).map (algebraMap ℤ ℝ) := by
  ext i j
  by_cases e : i = j
  · subst j; simp [scaledGram,signA,h.unit]
  have hu := h.equi i j e
  by_cases hl : ip (x i) (x j) < 0
  · rw [abs_of_neg hl] at hu
    have hh : ip (x i) (x j) = -a := by linarith
    simp [scaledGram,signA,e,hl,hh,ha,ha.ne']
  rw [abs_of_nonneg (le_of_not_gt hl)] at hu
  simp [scaledGram,signA,e,hl,hu,ha.ne',not_lt.mpr ha.le]

lemma parity {x : Fin n → Vec m} {p : ℕ}
    (hn : m+1 < n) (he : scaledGram x p = (p:ℝ) • (1 : Mat n ℝ) -
      (Matrix.of (signA x)).map (algebraMap ℤ ℝ)) : p%2=1 := by
  by_contra h
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero (show p%2 = 0 by omega)
  let Z : Mat n ℤ := Matrix.of fun i j => (if i=j then (p:ℤ) else 0) - signA x i j + 1
  have hred : (algebraMap ℤ (ZMod 2)).mapMatrix Z = 1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Z,signA,ht,show (2 : ZMod 2) = 0 by decide]
    simp only [RingHom.mapMatrix_apply,map_apply,Z,of_apply,h,if_false,
      signA,one_apply_ne h]
    split <;> norm_num <;> decide
  let U : Matrix (Fin n) (Fin (m+1)) ℝ := Matrix.of fun i => Fin.cons 1 ((p:ℝ) • x i)
  let V : Matrix (Fin (m+1)) (Fin n) ℝ := Matrix.of fun j i => (Fin.cons 1 (x i) : Vec (m+1)) j
  have hf : U * V = (algebraMap ℤ ℝ).mapMatrix Z := by
    ext i j
    have hi := congrFun (congrFun he i) j
    simp only [scaledGram,of_apply,sub_apply,Matrix.smul_apply,one_apply,
      Matrix.map_apply,smul_eq_mul,algebraMap_int_eq] at hi
    rw [mul_apply,Fin.sum_univ_succ]
    simp only [U,V,of_apply,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,
      one_mul,mul_assoc,←mul_sum,RingHom.mapMatrix_apply,Matrix.map_apply,Z]
    change 1 + (p:ℝ) * ip (x i) (x j) = _
    rw [hi]
    by_cases hij : i=j <;> simp [hij] <;> ring
  have hr := reduction_full Z hred
  rw [← hf] at hr
  have hl : V.rank ≤ m+1 := by simpa using V.rank_le_card_height
  have := rank_mul_le_right U V
  omega

theorem oddReciprocal {x : Fin n → Vec m} {a : ℝ} (h : System x a) (hn : 2*m < n) :
    ∃ p : ℕ, 3 ≤ p ∧ p%2=1 ∧ a=1/(p:ℝ) := by
  have hm : 0 < m := by
    by_contra! hz
    have h0 : m=0 := by omega
    subst m
    have hu := h.unit ⟨0,by omega⟩
    simp [ip] at hu
  have ha : 0 < a := by
    rcases h.angle.1.eq_or_lt with e | e
    · have hs := h.frame
      rw [← e,Fintype.card_fin] at hs
      have ht : (m:ℝ) < n := by exact_mod_cast (by omega : m < n)
      nlinarith
    exact e
  have he := seidel h ha
  have hr := gram_rank x a⁻¹
  obtain ⟨z,hz⟩ := low_rank_integer _ he (gram_symm x a⁻¹) (by omega)
  have hz' : 1 < (z:ℝ) := by rw [hz]; exact one_lt_inv₀ ha |>.mpr h.angle.2
  have hz'' : 1 < z := by exact_mod_cast hz'
  let p := z.toNat
  have hp : (p:ℝ)=a⁻¹ := by
    unfold p; rw [Int.toNat_of_nonneg (by omega : 0 ≤ z) |>.symm] at hz
    exact_mod_cast hz
  rw [← hp] at he
  have ho := parity (by omega) he
  refine ⟨p,by unfold p at *; omega,ho,?_⟩
  rw [hp,one_div,inv_inv]

end Gerzon.OddAngle
end
