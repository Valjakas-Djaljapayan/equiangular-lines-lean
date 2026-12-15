import Maximal

/-!
§9. A spherical 5-design is given in coordinates by agreement on all
monomials through degree five. The standard spherical moments in degrees
2 and 4 are the Kronecker tensors below, with denominators cleared.
Odd coordinate monomials (including repeated indices) have zero average.
The tight size is d(d+1) distinct points.
-/
noncomputable section
open Gerzon.Geometry Gerzon.Bounds Finset
namespace Gerzon.Maximal

variable {q m : ℕ} {ι : Type} [Fintype ι]

def fourthTensor (a b c e : Fin m) : ℝ :=
  delta a c * delta b e + delta b c * delta a e + delta a b * delta c e

structure SphereFive (y : ι → Vec m) : Prop where
  positive : 0 < m
  count : Fintype.card ι = m * (m + 1)
  distinct : Function.Injective y
  unit : ∀ i, ip (y i) (y i) = 1
  odd : ∀ k : ℕ, k ≤ 5 → Odd k → ∀ a : Fin k → Fin m,
    ∑ i, ∏ j, y i (a j) = 0
  second : ∀ a b : Fin m, (m : ℝ) * ∑ i, y i a * y i b =
    Fintype.card ι * delta a b
  fourth : ∀ a b c e : Fin m, (m : ℝ) * (m + 2) *
    ∑ i, y i a * y i b * (y i c * y i e) = Fintype.card ι * fourthTensor a b c e

/-- Existence of a tight spherical 5-design in dimension q²−2.
The sum type has exactly 2D labels. -/
def TightDesign (q : ℕ) : Prop :=
  ∃ y : Fin (D q) ⊕ Fin (D q) → Vec (d q), SphereFive y

def antipodes (x : ι → Vec m) : ι ⊕ ι → Vec m := Sum.elim x (fun i => -x i)

lemma antipodes_injective {x : ι → Vec m} {α : ℝ} (h : System x α) :
    Function.Injective (antipodes x) := by
  have hinj : Function.Injective x := fun _ _ hx => h.independent.injective (congrArg P hx)
  have hne (i j : ι) : x i ≠ -x j := by
    intro hx
    have he : ip (x i) (x j) = -1 := by
      rw [hx]
      simpa only [ip, Pi.neg_apply, neg_mul, sum_neg_distrib] using congrArg Neg.neg (h.unit j)
    by_cases hij : i = j
    · subst j; rw [h.unit] at he; norm_num at he
    have hf := h.equi i j hij
    rw [he, abs_neg, abs_one] at hf
    exact h.angle.2.ne hf.symm
  intro i j hij
  cases i <;> cases j
  · exact congrArg Sum.inl (hinj hij)
  · exact False.elim (hne _ _ hij)
  · exact False.elim (hne _ _ hij.symm)
  · exact congrArg Sum.inr (hinj (neg_injective hij))

omit [Fintype ι] in
lemma antipodes_unit {x : ι → Vec m} {α : ℝ} (h : System x α) (i : ι ⊕ ι) :
    ip (antipodes x i) (antipodes x i) = 1 := by
  cases i with
  | inl i => exact h.unit i
  | inr i =>
    change ip (-x i) (-x i) = 1
    simpa only [ip, Pi.neg_apply, neg_mul_neg] using h.unit i

lemma antipodes_cancel (x : ι → Vec m) (f : Vec m → ℝ) (hf : ∀ z, f (-z) = -f z) :
    ∑ i, f (antipodes x i) = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [antipodes, Sum.elim_inl, Sum.elim_inr, hf, sum_neg_distrib, add_neg_cancel]

lemma antipodes_odd (x : ι → Vec m) {k : ℕ} (hk : Odd k) (a : Fin k → Fin m) :
    ∑ i, ∏ j, antipodes x i (a j) = 0 := by
  apply antipodes_cancel x (fun z => ∏ j, z (a j))
  intro z
  simp only [Pi.neg_apply]
  calc
    _ = ∏ j, (-1 : ℝ) * z (a j) := by simp
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ,
      Fintype.card_fin, hk.neg_one_pow, neg_one_mul]

lemma antipodes_even (x : ι → Vec m) (f : Vec m → ℝ) (hf : ∀ z, f (-z) = f z) :
    ∑ i, f (antipodes x i) = 2 * ∑ i, f (x i) := by
  rw [Fintype.sum_sum_type]
  simp only [antipodes, Sum.elim_inl, Sum.elim_inr, hf, two_mul]

lemma emptyResidual (hq : 3 ≤ q) {x : Fin (D q) → Vec (d q)}
    (h : System x (1 / (q : ℝ))) :
    Residual q (fun i => Real.sqrt q • x i) (fun _ : Fin 0 => 0) := by
  have hp : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  refine ⟨h.rescale hp (realDimension (dim_eq hq)), ?_, fun _ j => Fin.elim0 j,
    fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  rw [Fintype.card_fin, Fintype.card_fin, add_zero, cap_choose]
  rfl

private lemma remove_weight {q S T : ℝ} (hq : 1 < q)
    (h : 0 = T / 2 - q ^ 2 / (q ^ 2 - 1) * S) :
    2 * q ^ 2 * S = (q ^ 2 - 1) * T := by
  have hb : q ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp at h
  linarith only [h]

private lemma pair_rescale (q : ℕ) (z : Vec m) (a b : Fin m) :
    (Real.sqrt q • z) a * (Real.sqrt q • z) b = (q : ℝ) * (z a * z b) := by
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]

private lemma moment_two_weight {q z : ℝ} (hb : q ^ 2 - 1 ≠ 0) :
    q / (q ^ 2 - 1) * (q * z) = q ^ 2 / (q ^ 2 - 1) * z := by
  field_simp
  ring

private lemma moment_four_weight {q z w : ℝ} (hb : q ^ 2 - 1 ≠ 0) :
    q * z / (q ^ 2 - 1) * (q * w) = q ^ 2 / (q ^ 2 - 1) * (z * w) := by
  field_simp
  ring

lemma full_second (hq : 3 ≤ q) {x : Fin (D q) → Vec (d q)}
    (h : System x (1 / (q : ℝ))) (a b : Fin (d q)) :
    2 * (∑ i, x i a * x i b) = ((d q : ℝ) + 1) * delta a b := by
  have H := emptyResidual hq h
  have he := congrFun H.frame s(a,b)
  simp only [Geometry.R, Phi, Finset.univ_eq_empty, sum_empty, Pi.zero_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, eye_entry, Finset.sum_apply, entryP, zero_mul, mul_zero] at he
  have hpair (z : Vec (d q)) := pair_rescale q z a b
  simp only [Pi.smul_apply, smul_eq_mul] at hpair
  simp only [hpair, moment_two_weight H.toCritical.bne, ← Finset.mul_sum] at he
  have hm := remove_weight (T := (q : ℝ) ^ 2 * delta a b)
    (S := ∑ i, x i a * x i b) H.qgt (by rw [mul_div_right_comm]; exact he)
  apply mul_left_cancel₀ (pow_ne_zero 2 H.toCritical.qne)
  rw [show ((d q : ℝ) + 1) = (q : ℝ) ^ 2 - 1 by linarith [H.dim]]
  linarith only [hm]

lemma full_fourth (hq : 3 ≤ q) {x : Fin (D q) → Vec (d q)}
    (h : System x (1 / (q : ℝ))) (a b c e : Fin (d q)) :
    ((d q : ℝ) + 2) * (2 * ∑ i, x i a * x i b * (x i c * x i e)) =
      ((d q : ℝ) + 1) * fourthTensor a b c e := by
  have H := emptyResidual hq h
  have he := H.entries a b c e
  simp only [Finset.univ_eq_empty, sum_empty, Pi.zero_apply, zero_mul, mul_zero, pair_rescale,
    moment_four_weight H.toCritical.bne, ← Finset.mul_sum] at he
  have hm := remove_weight (T := fourthTensor a b c e)
    (S := ∑ i, x i a * x i b * (x i c * x i e)) H.qgt he
  rw [show ((d q : ℝ) + 1) = (q : ℝ) ^ 2 - 1 by linarith [H.dim], ← H.dim]
  linarith only [hm]

theorem designOfSystem {q : ℕ} (hq : 3 ≤ q) {x : Fin (D q) → Vec (d q)}
    (h : System x (1 / (q : ℝ))) : TightDesign q := by
  have hcount : Fintype.card (Fin (D q) ⊕ Fin (D q)) = d q * (d q + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.mul_two]
    exact Nat.div_mul_cancel (Nat.even_mul_succ_self (d q)).two_dvd
  have hdim := dim_eq hq
  have hd : 0 < d q := by nlinarith
  refine ⟨antipodes x, hd, hcount, antipodes_injective h, antipodes_unit h,
    fun _ _ hk => antipodes_odd x hk, ?_, ?_⟩
  · intro a b
    rw [antipodes_even x (fun z => z a * z b) (by intro z; simp), full_second hq h,
      hcount, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  · intro a b c e
    rw [antipodes_even x (fun z => z a * z b * (z c * z e)) (by intro z; simp),
      mul_assoc, full_fourth hq h, hcount, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

end Gerzon.Maximal
end
