import Geometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-! §9.2. An integral basis construction by the least positive Gram
determinant. The elementary indicator c for a lattice vector records the
sum of its integral coefficients modulo two. Norms are c² modulo four. -/
noncomputable section
namespace Gerzon.Even
open Gerzon.Geometry Matrix Module
open scoped Classical
variable {n m r q : ℕ} {v : Fin n → Vec m} {x y : Vec m} {c f : ℤ}

abbrev Lat (v : Fin n → Vec m) := Submodule.span ℤ (Set.range v)
abbrev Rows (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

lemma sym (x y : Vec m) : ip x y = ip y x := by simp only [ip, mul_comm]
lemma add_first (x y z : Vec m) : ip (x+y) z = ip x z + ip y z := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma scale_first (k : ℤ) (x y : Vec m) : ip (k • x) y = (k : ℝ) * ip x y := by
  simp only [ip, Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum, mul_assoc]

def Common (v : Fin n → Vec m) (x : Vec m) (c : ℤ) : Prop :=
  ∀ i, ∃ k : ℤ, ip x (v i) = c + 2 * (k : ℝ)

structure Tag (v : Fin n → Vec m) (x : Vec m) (c : ℤ) : Prop where
  common : Common v x c
  cross : ∀ (y : Vec m) (f : ℤ), Common v y f →
    ∃ k : ℤ, ip x y = c * (f : ℝ) + 2 * (k : ℝ)
  norm : ∃ k : ℤ, ip x x = (c : ℝ) ^ 2 + 4 * (k : ℝ)

lemma Tag.add (hx : Tag v x c) (hy : Tag v y f) : Tag v (x + y) (c + f) := by
  constructor
  · intro i
    obtain ⟨a, ha⟩ := hx.common i
    obtain ⟨b, hb⟩ := hy.common i
    exact ⟨a + b, by rw [add_first, ha, hb]; push_cast; ring⟩
  · intro z t hz
    obtain ⟨a, ha⟩ := hx.cross z t hz
    obtain ⟨b, hb⟩ := hy.cross z t hz
    exact ⟨a + b, by rw [add_first, ha, hb]; push_cast; ring⟩
  · obtain ⟨a, ha⟩ := hx.norm
    obtain ⟨b, hb⟩ := hy.norm
    obtain ⟨t, ht⟩ := hx.cross y f hy.common
    refine ⟨a + b + t, ?_⟩
    rw [add_first, sym x (x+y), sym y (x+y), add_first, add_first, sym y x, ha, hb, ht]
    push_cast
    ring

lemma Tag.smul (hx : Tag v x c) (k : ℤ) : Tag v (k • x) (k * c) := by
  constructor
  · intro i
    obtain ⟨a, ha⟩ := hx.common i
    exact ⟨k * a, by rw [scale_first, ha]; push_cast; ring⟩
  · intro z t hz
    obtain ⟨a, ha⟩ := hx.cross z t hz
    exact ⟨k * a, by rw [scale_first, ha]; push_cast; ring⟩
  · obtain ⟨a, ha⟩ := hx.norm
    exact ⟨k ^ 2 * a, by
      rw [scale_first, sym, scale_first, ha]
      push_cast
      ring⟩

lemma Tag.sub (hx : Tag v x c) (hy : Tag v y f) : Tag v (x - y) (c - f) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

structure OddGenerators (v : Fin n → Vec m) (q : ℕ) : Prop where
  residue : q % 4 = 1
  diag : ∀ i, ip (v i) (v i) = (q : ℝ)
  off : ∀ i j, i ≠ j → ip (v i) (v j) ^ 2 = 1

lemma OddGenerators.single (h : OddGenerators v q) (i : Fin n) : Tag v (v i) 1 := by
  have h4 : (q : ℝ) = 1 + 4 * (((q / 4 : ℕ) : ℤ) : ℝ) := by
    have : q = 1 + 4 * (q / 4) := by have := h.residue; omega
    exact_mod_cast this
  constructor
  · intro j
    by_cases hij : i = j
    · subst j
      exact ⟨2 * ((q / 4 : ℕ) : ℤ), by rw [h.diag, h4]; push_cast; ring⟩
    rcases sq_eq_one_iff.mp (h.off i j hij) with hp | hn
    · exact ⟨0, by simp [hp]⟩
    · exact ⟨-1, by rw [hn]; norm_num⟩
  · intro z t hz
    obtain ⟨a, ha⟩ := hz i
    exact ⟨a, by rw [sym, ha]; norm_num⟩
  · exact ⟨(q / 4 : ℕ), by rw [h.diag, h4]; norm_num⟩

lemma OddGenerators.tag (h : OddGenerators v q) (hx : x ∈ Lat v) : ∃ c : ℤ, Tag v x c := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨1, h.single i⟩
  | zero =>
    refine ⟨0, fun i => ⟨0, by simp [ip]⟩, fun z t _ => ⟨0, by simp [ip]⟩,
      ⟨0, by simp [ip]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨_,ha.add hb⟩
  | smul k x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨_,ha.smul k⟩

lemma OddGenerators.integral (h : OddGenerators v q) (hx : x ∈ Lat v) (hy : y ∈ Lat v) :
    ∃ z : ℤ, ip x y = (z : ℝ) := by
  obtain ⟨a,ha⟩ := h.tag hx
  obtain ⟨b,hb⟩ := h.tag hy
  obtain ⟨u,hu⟩ := ha.cross y b hb.common
  exact ⟨a * b + 2 * u, by push_cast; exact hu⟩

lemma integral_matrix (h : OddGenerators v q) (b : Fin m → Vec m) (hb : ∀ i, b i ∈ Lat v) :
    ∃ A : Matrix (Fin m) (Fin m) ℤ, ∀ i j, ip (b i) (b j) = (A i j : ℝ) := by
  choose A hA using fun i j => h.integral (hb i) (hb j)
  exact ⟨Matrix.of A, hA⟩

lemma volume_nat (h : OddGenerators v q) (B : Rows m) (hb : ∀ i, B i ∈ Lat v) :
    ∃ k : ℕ, B.det ^ 2 = (k : ℝ) := by
  obtain ⟨A, hA⟩ := integral_matrix h B hb
  have he : B * Bᵀ = A.map (fun z : ℤ => (z : ℝ)) := by
    ext i j
    exact hA i j
  have hd : B.det ^ 2 = (A.det : ℝ) := by
    rw [Int.cast_det, ← he, det_mul, det_transpose, sq]
  have hp : 0 ≤ A.det := by
    exact_mod_cast (show (0 : ℝ) ≤ (A.det : ℝ) by rw [← hd]; exact sq_nonneg _)
  exact ⟨A.det.toNat, by rw [hd, ← Int.cast_natCast, Int.toNat_of_nonneg hp]⟩

lemma initial_rows (hsp : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ B : Rows m, (∀ i, B i ∈ Lat v) ∧ B.det ≠ 0 := by
  let b := Basis.ofSpan hsp.ge
  letI := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 _ _)
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_fintype_fun_eq_card] at hc
  let e := Fintype.equivOfCardEq hc
  let B : Rows m := Matrix.of (fun i => b (e i))
  refine ⟨B, fun i => Submodule.subset_span (Basis.ofSpan_subset hsp.ge
    (Set.mem_range_self (e i))), ?_⟩
  have hi : LinearIndependent ℝ B.row := b.linearIndependent.comp e e.injective
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hi))

lemma minimal_rows (h : OddGenerators v q) (hsp : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ B : Rows m, (∀ i, B i ∈ Lat v) ∧ B.det ≠ 0 ∧
      ∀ A : Rows m, (∀ i, A i ∈ Lat v) → A.det ≠ 0 → B.det ^ 2 ≤ A.det ^ 2 := by
  let P (k : ℕ) := ∃ B : Rows m, (∀ i, B i ∈ Lat v) ∧ B.det ≠ 0 ∧ B.det ^ 2 = (k : ℝ)
  have hp : ∃ k, P k := by
    obtain ⟨B,hb,hd⟩ := initial_rows hsp
    obtain ⟨k,hk⟩ := volume_nat h B hb
    exact ⟨k,B,hb,hd,hk⟩
  obtain ⟨B,hb,hd,hk⟩ := Nat.find_spec hp
  refine ⟨B,hb,hd,fun A ha ha' => ?_⟩
  obtain ⟨l,hl⟩ := volume_nat h A ha
  rw [hk,hl]
  exact_mod_cast Nat.find_min' hp (m := l) ⟨A,ha,ha',hl⟩

end Gerzon.Even

namespace Gerzon.Even
open Gerzon.Geometry Matrix Module
open scoped Classical
variable {n m r q : ℕ} {v : Fin n → Vec m} {x : Vec m}

lemma integral_repr (b : Basis (Fin m) ℝ (Vec m)) (hx : x ∈ Lat b) (i : Fin m) :
    ∃ z : ℤ, b.repr x i = (z : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    refine ⟨if j = i then 1 else 0, ?_⟩
    by_cases h : j = i <;> simp [Basis.repr_self_apply,h]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [map_add, Finsupp.add_apply, ha, hb, Int.cast_add]⟩
  | smul k x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨k * a, by
      rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply,
        smul_eq_mul, ha, Int.cast_mul]⟩

lemma minimal_integral (B : Rows m) (hb : ∀ i, B i ∈ Lat v) (hdet : B.det ≠ 0)
    (hmin : ∀ A : Rows m, (∀ i, A i ∈ Lat v) → A.det ≠ 0 → B.det ^ 2 ≤ A.det ^ 2)
    (b : Basis (Fin m) ℝ (Vec m)) (hB : ∀ i, b i = B i)
    (hx : x ∈ Lat v) (i : Fin m) : ∃ z : ℤ, b.repr x i = (z : ℝ) := by
  let z := ⌊b.repr x i⌋
  refine ⟨z, ?_⟩
  by_contra hne
  let y := x - z • b i
  let A := B.updateRow i y
  have hy : y ∈ Lat v := Submodule.sub_mem _ hx (Submodule.smul_mem _ _
    (by rw [hB]; exact hb i))
  have ha (j : Fin m) : A j ∈ Lat v := by
    unfold A
    by_cases hji : j = i
    · subst j; rw [Matrix.updateRow_self]; exact hy
    · rw [Matrix.updateRow_ne hji]; exact hb j
  have hc : ∑ j, b.repr y j • B j = y := by
    simp_rw [← hB]
    exact b.sum_repr y
  have he := B.det_updateRow_sum i (fun j => b.repr y j)
  rw [hc, smul_eq_mul] at he
  have hu : b.repr y i = b.repr x i - (z : ℝ) := by
    unfold y
    rw [← Int.cast_smul_eq_zsmul ℝ, map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, b.repr_self_apply, if_pos rfl, mul_one]
  have hp : 0 < b.repr y i := by
    rw [hu]
    exact sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne))
  have hl : b.repr y i < 1 := by
    rw [hu, sub_lt_iff_lt_add]
    rw [add_comm]
    exact Int.lt_floor_add_one _
  have he' : A.det = b.repr y i * B.det := he
  have hd : A.det ≠ 0 := by rw [he']; exact mul_ne_zero hp.ne' hdet
  have hbad := hmin A ha hd
  rw [he', mul_pow] at hbad
  have hh := mul_lt_mul_of_pos_right (show (b.repr y i) ^ 2 < 1 by nlinarith)
    (sq_pos_of_ne_zero hdet)
  rw [one_mul] at hh
  exact hh.not_le hbad

lemma lattice_basis (h : OddGenerators v q) (hsp : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ b : Basis (Fin m) ℝ (Vec m), (∀ i, b i ∈ Lat v) ∧ Lat v ≤ Lat b := by
  obtain ⟨B,hb,hd,hmin⟩ := minimal_rows h hsp
  have hli : LinearIndependent ℝ (fun i => B i) := Matrix.linearIndependent_rows_of_det_ne_zero hd
  let b := basisOfPiSpaceOfLinearIndependent hli
  have hB : ∀ i, b i = B i := fun i =>
    congrFun (coe_basisOfPiSpaceOfLinearIndependent hli) i
  refine ⟨b, fun i => by rw [hB]; exact hb i, ?_⟩
  intro x hx
  choose z hz using minimal_integral B hb hd hmin b hB hx
  have hsum : (∑ j, (z j : ℝ) • b j) = x := by
    simp_rw [← hz]
    exact b.sum_repr x
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma even_transfer (b : Fin m → Vec m) (z : Vec m)
    (he : ∀ i, ∃ u : ℤ, ip (b i) z = 2 * (u : ℝ)) (hx : x ∈ Lat b) :
    ∃ u : ℤ, ip x z = 2 * (u : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact he i
  | zero => exact ⟨0, by simp [ip]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [add_first,ha,hb]; push_cast; ring⟩
  | smul k x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨k*a, by rw [scale_first,ha]; push_cast; ring⟩

lemma odd_pivot {v : Fin n → Vec (r+1)} (h : OddGenerators v q)
    (hsp : Submodule.span ℝ (Set.range v) = ⊤) (b : Fin (r+1) → Vec (r+1))
    (hgen : Lat v ≤ Lat b) (c : Fin (r+1) → ℤ) (hc : ∀ i, Tag v (b i) (c i)) :
    ∃ i, c i % 2 = 1 := by
  have hn : 0 < n := by
    by_contra hzero
    have : n = 0 := by omega
    subst n
    have he : Set.range v = ∅ := by simp
    rw [he, Submodule.span_empty] at hsp
    exact bot_ne_top hsp
  let j : Fin n := ⟨0,hn⟩
  by_contra! hno
  have he (i) : ∃ u : ℤ, ip (b i) (v j) = 2 * (u : ℝ) := by
    obtain ⟨k,hk⟩ := (hc i).common j
    have hi : c i = 2 * (c i / 2) := by have := hno i; omega
    refine ⟨c i / 2 + k, ?_⟩
    rw [hk, Int.cast_add]
    linarith only [show (c i : ℝ) = 2 * ((c i / 2 : ℤ) : ℝ) by exact_mod_cast hi]
  obtain ⟨u,hu⟩ := even_transfer b (v j) he
    (hgen (Submodule.subset_span (Set.mem_range_self j)))
  rw [h.diag] at hu
  have hq : (q : ℤ) = 2 * u := by exact_mod_cast hu
  have := h.residue
  omega

end Gerzon.Even

namespace Gerzon.Even
open Gerzon.Geometry Matrix Module
open scoped Classical
variable {n m r q : ℕ}

def adjusted {A : Type} [Sub A] (b : Fin m → A) (c : Fin m → ℤ) (p i : Fin m) : A :=
  if i = p ∨ c i % 2 = 0 then b i else b i - b p

lemma adjust_span (R : Type) [Ring R] [Module R (Vec m)]
    (b : Fin m → Vec m) (c : Fin m → ℤ) (p : Fin m) (e : Fin m ≃ Fin m) :
    Submodule.span R (Set.range b) ≤
      Submodule.span R (Set.range (fun i => adjusted b c p (e i))) := by
  let S := Submodule.span R (Set.range (fun i => adjusted b c p (e i)))
  have hadj (i : Fin m) : adjusted b c p i ∈ S :=
    Submodule.subset_span ⟨e.symm i, by simp only [Equiv.apply_symm_apply]⟩
  have hp : b p ∈ S := by simpa [adjusted] using hadj p
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi := hadj i
  unfold adjusted at hi
  split at hi
  · exact hi
  · simpa using S.add_mem hi hp

lemma adjust_tag {v : Fin n → Vec m} {b : Fin m → Vec m} {c : Fin m → ℤ}
    (hc : ∀ i, Tag v (b i) (c i)) (p i : Fin m) :
    Tag v (adjusted b c p i) (adjusted c c p i) := by
  unfold adjusted
  split
  · exact hc i
  · exact (hc i).sub (hc p)

lemma adjusted_basis {v : Fin n → Vec (r+1)} (h : OddGenerators v q)
    (hsp : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (b : Basis (Fin (r+1)) ℝ (Vec (r+1))) (c : Fin (r+1) → ℤ),
      (∀ i, b i ∈ Lat v) ∧ Lat v ≤ Lat b ∧ (∀ i, Tag v (b i) (c i)) ∧
      c 0 % 2 = 1 ∧ ∀ i : Fin r, c i.succ % 2 = 0 := by
  obtain ⟨b,hb,hgen⟩ := lattice_basis h hsp
  choose c hc using fun i => h.tag (hb i)
  obtain ⟨p,hp⟩ := odd_pivot h hsp b hgen c hc
  let e := Equiv.swap (0 : Fin (r+1)) p
  have h0 : e 0 = p := Equiv.swap_apply_left _ _
  let b' := fun i => adjusted b c p (e i)
  let c' := fun i => adjusted c c p (e i)
  have hsp' : ⊤ ≤ Submodule.span ℝ (Set.range b') := by
    rw [← b.span_eq]
    exact adjust_span ℝ b c p e
  have hcard : Fintype.card (Fin (r+1)) = finrank ℝ (Vec (r+1)) :=
    (Module.finrank_fintype_fun_eq_card ℝ).symm
  let B := basisOfTopLeSpanOfCardEqFinrank b' hsp' hcard
  have hB : ⇑B = b' := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  refine ⟨B,c',?_,?_,?_,?_,?_⟩
  · intro i
    rw [hB]
    unfold b' adjusted
    split
    · exact hb _
    · exact Submodule.sub_mem _ (hb _) (hb _)
  · rw [hB]
    exact hgen.trans (adjust_span ℤ b c p e)
  · intro i
    rw [hB]
    exact adjust_tag hc p (e i)
  · simp [c', adjusted, h0, hp]
  · intro i
    have hne : e i.succ ≠ p := fun hi => Fin.succ_ne_zero i (e.injective (hi.trans h0.symm))
    unfold c' adjusted
    split <;> omega

lemma Tag.norm_mod {v : Fin n → Vec m} {x : Vec m} {a c : ℤ}
    (h : Tag v x c) (ha : ip x x = (a : ℝ)) : a % 4 = c % 2 := by
  obtain ⟨k,hk⟩ := h.norm
  have hi : a = c ^ 2 + 4 * k := by exact_mod_cast ha.symm.trans hk
  by_cases he : c % 2 = 0
  · have ht : c = 2 * (c / 2) := by omega
    have ht' : a = 4 * ((c / 2) ^ 2 + k) := by
      rw [hi, congrArg (fun z : ℤ => z ^ 2) ht]
      ring
    omega
  · have ht : c = 2 * (c / 2) + 1 := by omega
    have ht' : a = 4 * ((c / 2) ^ 2 + c / 2 + k) + 1 := by
      rw [hi, congrArg (fun z : ℤ => z ^ 2) ht]
      ring
    omega

lemma Tag.pair_mod {v : Fin n → Vec m} {x y : Vec m} {a c f : ℤ}
    (hx : Tag v x c) (hy : Tag v y f) (ha : ip x y = (a : ℝ))
    (he : f % 2 = 0) : a % 2 = 0 := by
  obtain ⟨k,hk⟩ := hx.cross y f hy.common
  have hi : a = c * f + 2 * k := by exact_mod_cast ha.symm.trans hk
  have hf : f = 2 * (f / 2) := by omega
  have ha' : a = 2 * (c * (f / 2) + k) := by
    rw [hi, congrArg (fun z : ℤ => c*z) hf]
    ring
  omega

/-- Integral lattice basis adapted to the odd-norm coset. Every row and
column other than the first is even, and diagonal entries there are
multiples of four. -/
theorem parityBasis {q n r : ℕ} {v : Fin n → Vec (r+1)}
    (hsp : Submodule.span ℝ (Set.range v) = ⊤) (hq : q % 4 = 1)
    (hd : ∀ i, ip (v i) (v i) = (q : ℝ))
    (he : ∀ i j, i ≠ j → ip (v i) (v j) ^ 2 = 1) :
    ∃ (b : Basis (Fin (r+1)) ℝ (Vec (r+1))) (A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ),
      (∀ i j, ∃ z : ℤ, b.repr (v i) j = (z : ℝ)) ∧
      (∀ i, b i ∈ Submodule.span ℤ (Set.range v)) ∧
      (∀ i j, ip (b i) (b j) = (A i j : ℝ)) ∧
      A 0 0 % 4 = 1 ∧
      (∀ i : Fin r, A 0 i.succ % 2 = 0) ∧
      (∀ i j : Fin r, A i.succ j.succ % 2 = 0) ∧
      (∀ i : Fin r, A i.succ i.succ % 4 = 0) := by
  have h : OddGenerators v q := ⟨hq, hd, he⟩
  obtain ⟨b,c,hb,hgen,hc,h0,hs⟩ := adjusted_basis h hsp
  obtain ⟨A,hA⟩ := integral_matrix h b hb
  exact ⟨b,A,fun i j => integral_repr b (hgen (Submodule.subset_span (Set.mem_range_self i))) j,
    hb,hA,((hc 0).norm_mod (hA 0 0)).trans h0,
    fun i => (hc 0).pair_mod (hc _) (hA 0 i.succ) (hs i),
    fun i j => (hc i.succ).pair_mod (hc _) (hA i.succ j.succ) (hs j),
    fun i => ((hc i.succ).norm_mod (hA i.succ i.succ)).trans (hs i)⟩

end Gerzon.Even
end
