import Full
import Coordinates
import Polar
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Critical
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
§5, the projective intersection. We use a concrete affine chart, realized
as the quotient of a complex polynomial algebra by the actual equations.
The chart covers every field-valued projective point over ℂ. The argument
with sign projectors proves reducedness of the ring, not just finiteness
of its complex points.
-/
noncomputable section
open Finset Gerzon.Geometry
open scoped Classical
namespace Gerzon.Projective
set_option maxHeartbeats 1000000
variable {d : ℕ} {ι : Type*} [Fintype ι] {q : ℝ} {v : ι → Vec d} {o : ι}

section Chart
variable {A : Type*} [CommRing A] [Algebra ℂ A]

def lin (w : Vec d) (y : Fin d → A) : A := ∑ a, (w a : ℂ) • y a

def quad (y : Fin d → A) : A := ∑ a, y a ^ 2

def Equations (q : ℝ) (v : ι → Vec d) (y : Fin d → A) : Prop :=
  ∀ i, (q:ℂ) • (lin (v i) y)^2 = quad y

def Chart (q : ℝ) (v : ι → Vec d) (o : ι) (y : Fin d → A) : Prop :=
  Equations q v y ∧ lin (v o) y = 1

omit [Fintype ι] in
theorem equationsSq (hq : q ≠ 0) {y : Fin d → A} (he : Equations q v y)
    (i j : ι) : lin (v i) y ^ 2 = lin (v j) y ^ 2 := by
  have hz : (q:ℂ) • (lin (v i) y^2 - lin (v j) y^2) = 0 := by
    rw [smul_sub,he i,he j,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hq))

omit [Fintype ι] in
theorem chartSigns (hq : q ≠ 0) {y : Fin d → A} (h : Chart q v o y) (i : ι) :
    lin (v i) y ^ 2 = 1 := by
  rw [equationsSq hq h.1 i o,h.2,one_pow]

theorem recover (hv : Submodule.span ℝ (Set.range v) = ⊤) (j : Fin d) :
    ∃ c : ι → ℝ, ∀ y : Fin d → A, y j = ∑ i, (c i:ℂ) • lin (v i) y := by
  let e : Vec d := fun a => if a=j then 1 else 0
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show e ∈ Submodule.span ℝ (Set.range v) by rw [hv]; trivial)
  have hc' (a : Fin d) : ∑ i, c i * v i a = e a := by
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc a
  refine ⟨c,?_⟩
  intro y
  simp only [lin,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← Complex.ofReal_mul,← Complex.ofReal_sum,hc']
  simp [e,ite_smul]

private def factor (x : A) : Bool → A
  | false => (2:ℂ)⁻¹ • (1-x)
  | true => (2:ℂ)⁻¹ • (1+x)

private def sign : Bool → ℂ
  | false => -1
  | true => 1

private lemma factorSum (x : A) : ∑ b, factor x b = 1 := by
  rw [Fintype.sum_bool,factor,factor,← smul_add]
  have he : (1+x)+(1-x) = (2:ℂ) • (1:A) := by rw [two_smul]; ring
  rw [he,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

private lemma factorEigen {x : A} (hx : x^2=1) (b : Bool) :
    x * factor x b = sign b • factor x b := by
  cases b with
  | false =>
    rw [factor,sign,mul_smul_comm,mul_sub,mul_one,← sq,hx,neg_one_smul,
      ← smul_neg,neg_sub]
  | true =>
    rw [factor,sign,mul_smul_comm,mul_add,mul_one,← sq,hx,one_smul,add_comm x]

def block (t : ι → A) (s : ι → Bool) : A := ∏ i, factor (t i) (s i)

theorem blockSum (t : ι → A) : ∑ s, block t s = 1 := by
  simpa only [block,factorSum,Finset.prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => factor (t i) b)).symm

private theorem blockEigen (t : ι → A) (ht : ∀ i, t i^2=1) (s : ι → Bool) (i : ι) :
    t i * block t s = sign (s i) • block t s := by
  unfold block
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← mul_assoc, factorEigen (ht i),
    smul_mul_assoc]

private theorem coordinateEigen (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) {y : Fin d → A} (hy : Chart q v o y) (s : ι → Bool) (j : Fin d) :
    ∃ c : ℂ, y j * block (fun i => lin (v i) y) s =
      c • block (fun i => lin (v i) y) s := by
  obtain ⟨u,hu⟩ := recover (A := A) hv j
  let t := fun i => lin (v i) y
  have he (i : ι) := blockEigen t (chartSigns hq hy) s i
  refine ⟨∑ i, (u i:ℂ)*sign (s i),?_⟩
  change y j * block t s = _
  rw [hu y,Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change ((u i:ℂ) • t i)*block t s = _ • block t s
  rw [smul_mul_assoc,he,smul_smul]

end Chart

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

def chartIdeal (q : ℝ) (v : ι → Vec d) (o : ι) : Ideal (Poly d) :=
  let Y := (MvPolynomial.X : Fin d → Poly d)
  Ideal.span (insert (lin (v o) Y - 1)
    (Set.range (fun i => (q:ℂ) • (lin (v i) Y)^2 - quad Y)))

abbrev RingChart (q : ℝ) (v : ι → Vec d) (o : ι) := Poly d ⧸ chartIdeal q v o

def coords (q : ℝ) (v : ι → Vec d) (o : ι) (j : Fin d) : RingChart q v o :=
  Ideal.Quotient.mkₐ ℂ (chartIdeal q v o) (MvPolynomial.X j)

omit [Fintype ι] in
theorem coordsChart (q : ℝ) (v : ι → Vec d) (o : ι) : Chart q v o (coords q v o) := by
  let Y := (MvPolynomial.X : Fin d → Poly d)
  let π := Ideal.Quotient.mkₐ ℂ (chartIdeal q v o)
  have he (w : Vec d) : π (lin w Y) = lin w (coords q v o) := by
    simp only [lin,map_sum,map_smul]
    rfl
  have hquad : π (quad Y) = quad (coords q v o) := by
    simp only [quad,map_sum,map_pow]
    rfl
  constructor
  · intro i
    have hm : (q:ℂ) • (lin (v i) Y)^2 - quad Y ∈ chartIdeal q v o :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
    have hz : π ((q:ℂ) • (lin (v i) Y)^2 - quad Y) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub,map_smul,map_pow,he,hquad,sub_eq_zero] at hz
    exact hz
  · have hm : lin (v o) Y - 1 ∈ chartIdeal q v o := Ideal.subset_span (Set.mem_insert _ _)
    have hz : π (lin (v o) Y - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub,map_one,he,sub_eq_zero] at hz
    exact hz

def idempotent (q : ℝ) (v : ι → Vec d) (o : ι) (s : ι → Bool) : RingChart q v o :=
  block (fun i => lin (v i) (coords q v o)) s

theorem blockScalar (hv : Submodule.span ℝ (Set.range v) = ⊤) (hq : q ≠ 0)
    (o : ι) (s : ι → Bool) (a : RingChart q v o) :
    ∃ c : ℂ, a * idempotent q v o s = c • idempotent q v o s := by
  let π := Ideal.Quotient.mkₐ ℂ (chartIdeal q v o)
  let e := idempotent q v o s
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (chartIdeal q v o) a
  change ∃ c : ℂ, π p * e = c • e
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r,?_⟩
    rw [Algebra.smul_def]
    rfl
  | add p q' hp hq' =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s',hs⟩ := hq'
    exact ⟨r+s',by rw [map_add,add_mul,hr,hs,add_smul]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨c,hc⟩ := coordinateEigen hv hq (coordsChart q v o) s i
    change π (MvPolynomial.X i) * e = c • e at hc
    exact ⟨c*r,by rw [map_mul,mul_assoc,hc,mul_smul_comm,hr,smul_smul]⟩

/-- The actual affine coordinate algebra is finite dimensional and reduced.
The zero ring, corresponding to an empty intersection, is included. -/
theorem finiteReduced (hv : Submodule.span ℝ (Set.range v) = ⊤) (hq : q ≠ 0) (o : ι) :
    Module.Finite ℂ (RingChart q v o) ∧ IsReduced (RingChart q v o) := by
  let e := idempotent q v o
  have hsum : ∑ s, e s = 1 := blockSum _
  constructor
  · rw [Module.finite_def,Submodule.fg_def]
    refine ⟨Set.range e, Set.finite_range _,top_unique ?_⟩
    intro a _
    have he : a = ∑ s, a * e s := by rw [← Finset.mul_sum,hsum,mul_one]
    rw [he]
    apply Submodule.sum_mem
    intro s _
    obtain ⟨c,hc⟩ := blockScalar hv hq o s a
    change a*e s = c • e s at hc
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))
  · apply (isReduced_iff_pow_one_lt 2 (by decide)).mpr
    intro a ha
    have he : a = ∑ s, a * e s := by rw [← Finset.mul_sum,hsum,mul_one]
    rw [he]
    apply Finset.sum_eq_zero
    intro s _
    obtain ⟨c,hc⟩ := blockScalar hv hq o s a
    change a*e s = c • e s at hc
    have hz : (c*c) • e s = 0 := by
      rw [← smul_smul,← hc,← mul_smul_comm,← hc,← mul_assoc,← sq,ha,zero_mul]
    rcases smul_eq_zero.mp hz with h | h
    · have hc0 := (mul_eq_zero.mp h).elim id id
      rw [hc,hc0,zero_smul]
    · rw [h,mul_zero]

section Algebra
variable {A : Type*} [CommRing A] [Algebra ℂ A] {y : Fin d → A}

theorem anchorUnit (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (he : Equations q v y) (hy : Ideal.span (Set.range y) = ⊤) (o : ι) :
    IsUnit (lin (v o) y) := by
  let I := Ideal.span ({lin (v o) y} : Set A)
  apply Ideal.span_singleton_eq_top.mp
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [← hy]
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨c,hc⟩ := recover (A := A) hv j
  change y j ∈ I.radical
  rw [hc y]
  apply Submodule.sum_mem
  intro i _
  rw [Algebra.smul_def]
  apply I.radical.mul_mem_left
  change lin (v i) y ∈ I.radical
  refine ⟨2,?_⟩
  rw [equationsSq hq he i o,sq]
  exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))

lemma lin_smul (w : Vec d) (r : A) (y : Fin d → A) :
    lin w (r • y) = r * lin w y := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,mul_sum,mul_smul_comm]

omit [Algebra ℂ A] in
lemma quad_smul (r : A) (y : Fin d → A) :
    quad (r • y) = r^2 * quad y := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

omit [Fintype ι] in
theorem normalizeChart {y : Fin d → A} (he : Equations q v y) (o : ι)
    (hu : IsUnit (lin (v o) y)) :
    ∃! r : A, Chart q v o (r • y) := by
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv'.mp hu
  refine ⟨r,⟨?_,by rw [lin_smul,hr]⟩,?_⟩
  · intro i
    rw [lin_smul,mul_pow,← mul_smul_comm,he i,quad_smul]
  · intro s hs
    have hb := hs.2
    rw [lin_smul] at hb
    calc
      s = s * (r * lin (v o) y) := by rw [hr,mul_one]
      _ = r * (s * lin (v o) y) := by ring
      _ = r := by rw [hb,mul_one]

theorem wholeChart (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (he : Equations q v y) (hy : Ideal.span (Set.range y) = ⊤) (o : ι) :
    ∃! r : A, Chart q v o (r • y) :=
  normalizeChart he o (anchorUnit hv hq he hy o)

def veronese (y : Fin d → A) : Sym2 (Fin d) → A :=
  Sym2.lift ⟨fun a b => y a * y b, fun _ _ => mul_comm _ _⟩

def gComplex (q : ℝ) (X : Symm d) (Y : Sym2 (Fin d) → A) : A :=
  (∑ a, ∑ b, (X s(a,b) : ℂ) • Y s(a,b)) -
    ((tr X / q^2 : ℝ):ℂ) • ∑ a, Y s(a,a)

private theorem frob_square (w : Vec d) (y : Fin d → A) :
    (∑ a, ∑ b, (P w s(a,b):ℂ) • veronese y s(a,b)) = lin w y ^ 2 := by
  rw [sq,lin,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change ((w a * w b : ℝ):ℂ) • (y a * y b) = _
  rw [Complex.ofReal_mul,← smul_smul,smul_mul_assoc,mul_smul_comm]

theorem veronesePullback (hq : q ≠ 0) (w : Vec d) (hw : ip w w = q) (y : Fin d → A) :
    (q:ℂ) • gComplex q (P w) (veronese y) = (q:ℂ) • (lin w y)^2 - quad y := by
  have htr : (∑ a, veronese y s(a,a)) = quad y := by
    unfold quad
    simp_rw [sq]
    rfl
  rw [gComplex,frob_square,trP,hw,htr,smul_sub,smul_smul,← Complex.ofReal_mul,
    show q*(q/q^2)=1 by field_simp; ring,Complex.ofReal_one,one_smul]

omit [Fintype ι] in
/-- Equality on arbitrary test algebras, so the pullback keeps multiplicities. -/
theorem veroneseIntersection (hq : q ≠ 0) (hn : ∀ i, ip (v i) (v i) = q)
    (y : Fin d → A) :
    Equations q v y ↔ ∀ i, gComplex q (P (v i)) (veronese y) = 0 := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  constructor
  · intro he i
    have hz := veronesePullback hq _ (hn i) y
    rw [he i,sub_self] at hz
    exact (smul_eq_zero.mp hz).resolve_left hq'
  · intro hg i
    apply sub_eq_zero.mp
    rw [← veronesePullback hq _ (hn i) y,hg i,smul_zero]

end Algebra

section Fields
variable {K : Type*} [Field K] [Algebra ℂ K] {y : Fin d → K}

theorem uniqueRepresentative (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (he : Equations q v y) (hy : y ≠ 0) (o : ι) :
    ∃! r : K, Chart q v o (r • y) := by
  apply wholeChart hv hq he _ o
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  apply top_unique
  have hu := Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr hj)
  rw [← hu]
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self j))

theorem realCoordinates (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (hy : Chart q v o y) :
    ∃ x : Vec d, ∀ j, y j = algebraMap ℂ K (x j:ℂ) := by
  have hs (i : ι) : ∃ r : ℝ, lin (v i) y = algebraMap ℂ K (r:ℂ) := by
    rcases sq_eq_one_iff.mp (chartSigns hq hy i) with h | h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  choose u hu using hs
  choose c hc using (recover (A := K) hv)
  refine ⟨fun j => ∑ i, c j i * u i, ?_⟩
  intro j
  dsimp only
  rw [hc j y]
  simp only [hu,Algebra.smul_def,Complex.ofReal_sum,Complex.ofReal_mul,map_sum,map_mul]

end Fields

/-- Normalized representatives of complex projective solutions. -/
abbrev Point (q : ℝ) (v : ι → Vec d) (o : ι) := {y : Fin d → ℂ // Chart q v o y}

def realVec (y : Point q v o) : Vec d := fun j => (y.val j).re

theorem pointReal (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (y : Point q v o) :
    (fun j => (realVec y j:ℂ)) = y.val := by
  obtain ⟨x,hx⟩ := realCoordinates hv hq y.property
  funext j
  change ((y.val j).re:ℂ) = _
  have hj : y.val j = (x j:ℂ) := hx j
  rw [hj,Complex.ofReal_re]

theorem finitePoints (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (o : ι) : Finite (Point q v o) := by
  let f : Point q v o → ι → Bool := fun y i => decide (lin (v i) y.val = 1)
  apply Finite.of_injective f
  intro y z he
  have hl (i : ι) : lin (v i) y.val = lin (v i) z.val := by
    have hh := congrFun he i
    simp only [f,decide_eq_decide] at hh
    rcases sq_eq_one_iff.mp (chartSigns hq y.property i) with h | h
    · exact h.trans (hh.mp h).symm
    rcases sq_eq_one_iff.mp (chartSigns hq z.property i) with e | e
    · exact (hh.mpr e).trans e.symm
    exact h.trans e.symm
  apply Subtype.ext
  funext j
  obtain ⟨c,hc⟩ := recover (A := ℂ) hv j
  rw [hc y.val,hc z.val]
  simp_rw [hl]

lemma linReal (w x : Vec d) : lin w (fun j => (x j:ℂ)) = (ip w x:ℂ) := by
  simp only [lin,ip,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul]

lemma quadReal (x : Vec d) : quad (fun j => (x j:ℂ)) = (ip x x:ℂ) := by
  simp only [quad,ip,sq,Complex.ofReal_sum,Complex.ofReal_mul]

theorem chartRealIff (hq : q ≠ 0) (x : Vec d) :
    Chart q v o (fun j => (x j:ℂ)) ↔
      ip x x = q ∧ ip (v o) x = 1 ∧ ∀ i, ip (v i) x ^ 2 = 1 := by
  constructor
  · intro hx
    have hn := hx.1 o
    rw [hx.2,one_pow,smul_eq_mul,mul_one,quadReal] at hn
    have ho := hx.2
    rw [linReal] at ho
    refine ⟨by exact_mod_cast hn.symm,by exact_mod_cast ho,?_⟩
    intro i
    have hh := chartSigns hq hx i
    rw [linReal] at hh
    exact_mod_cast hh
  · rintro ⟨hn,ho,hi⟩
    refine ⟨?_,by rw [linReal,ho,Complex.ofReal_one]⟩
    intro i
    rw [linReal,← Complex.ofReal_pow,hi,Complex.ofReal_one,smul_eq_mul,mul_one,quadReal,hn]

def projector (y : Point q v o) : Symm d := P (realVec y)

theorem projectorComplex (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (y : Point q v o) :
    (fun k => (projector y k:ℂ)) = veronese y.val := by
  funext k
  refine Sym2.ind ?_ k
  intro a b
  change ((realVec y a * realVec y b : ℝ):ℂ) = y.val a * y.val b
  rw [Complex.ofReal_mul,← pointReal hv hq y]

theorem pointConditions (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (y : Point q v o) :
    ip (realVec y) (realVec y) = q ∧ ip (v o) (realVec y) = 1 ∧
    ∀ i, ip (v i) (realVec y) ^ 2 = 1 :=
  (chartRealIff hq _).mp (by rw [pointReal hv hq y]; exact y.property)

theorem projectorInjective (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hq : q ≠ 0) (o : ι) : Function.Injective (projector (q:=q) (v:=v) (o:=o)) := by
  have he (x : Point q v o) (j : Fin d) :
      realVec x j = ∑ b, v o b * projector x s(j,b) := by
    calc
      _ = realVec x j * ip (v o) (realVec x) := by rw [(pointConditions hv hq x).2.1,mul_one]
      _ = _ := by
        rw [ip,mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [projector,entryP,mul_left_comm]
  intro y z heq
  have hr : realVec y = realVec z := by
    funext j
    rw [he y,he z,heq]
  apply Subtype.ext
  rw [← pointReal hv hq y,← pointReal hv hq z,hr]

section Residual
variable {S U : Finset (Symm d)}

lemma candidate (h : Lines q S) (x : Vec d) (hx : ip x x = q) :
    (∀ A ∈ S, g q (P x) A = 0) ↔ ∀ i, ip (h.vec i) x ^ 2 = 1 := by
  rw [← h.critical.addable x hx]
  constructor
  · intro he i
    rw [g_comm,h.proj]
    exact he _ i.property
  · intro he A ha
    rw [g_comm]
    simpa only [h.proj] using he ⟨A,ha⟩

lemma orient (x w : Vec d) (he : ip w x ^ 2 = 1) :
    ∃ z, P z = P x ∧ ip w z = 1 := by
  rcases sq_eq_one_iff.mp he with he | he
  · exact ⟨x,rfl,he⟩
  refine ⟨-x,?_,?_⟩
  · funext k
    refine Sym2.ind ?_ k
    intro a b
    simp only [entryP,Pi.neg_apply,neg_mul_neg]
  · rw [show ip w (-x) = -ip w x by simp [ip],he,neg_neg]

theorem residualRange (h : Lines q S) (hv : Submodule.span ℝ (Set.range h.vec) = ⊤)
    (o : S) (hc : ∀ x : Vec d, ip x x = q → (P x ∈ U ↔ ∀ A ∈ S, g q (P x) A = 0))
    (hr : ∀ A ∈ U, ∃ x, ip x x = q ∧ P x = A) :
    Set.range (projector (q:=q) (v:=h.vec) (o:=o)) = (↑U : Set (Symm d)) := by
  have hq := h.critical.qne
  ext A
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨hn,_,hi⟩ := pointConditions hv hq y
    exact (hc _ hn).mpr ((candidate h _ hn).mpr hi)
  · intro ha
    obtain ⟨x,hx,rfl⟩ := hr _ ha
    have hi := (candidate h x hx).mp ((hc _ hx).mp ha)
    obtain ⟨z,hz,ho⟩ := orient x _ (hi o)
    have hn : ip z z = q := by rw [← trP,hz,trP,hx]
    have hg := (candidate h z hn).mp ((hc z hn).mp (by rw [hz]; exact ha))
    let y : Point q h.vec o := ⟨fun j => (z j:ℂ),(chartRealIff hq z).mpr ⟨hn,ho,hg⟩⟩
    exact ⟨y,(congrArg P (show realVec y = z by funext j; exact Complex.ofReal_re _)).trans hz⟩

theorem countBasis {k : ℕ} (h : Lines q S)
    (hv : Submodule.span ℝ (Set.range h.vec) = ⊤) (o : S) (hn : U.card = k)
    (hc : ∀ x : Vec d, ip x x = q → (P x ∈ U ↔ ∀ A ∈ S, g q (P x) A = 0))
    (hr : ∀ A ∈ U, ∃ x, ip x x = q ∧ P x = A)
    (hi : LinearIndependent ℝ (fun i : U => i.val))
    (hb : ∀ A : Symm d, A ∈ Submodule.span ℝ (↑U : Set (Symm d)) ↔ ∀ C ∈ S, g q A C = 0) :
    Nat.card (Point q h.vec o) = k ∧
    LinearIndependent ℝ (projector (q:=q) (v:=h.vec) (o:=o)) ∧
    (∀ A : Symm d, A ∈ Submodule.span ℝ
      (Set.range (projector (q:=q) (v:=h.vec) (o:=o))) ↔ ∀ C ∈ S, g q A C = 0) := by
  let f := projector (q:=q) (v:=h.vec) (o:=o)
  have he : Set.range f = (↑U : Set (Symm d)) := residualRange h hv o hc hr
  have hf : Function.Injective f := projectorInjective hv h.critical.qne o
  let e : Point q h.vec o → U := fun y => ⟨f y,by
    change f y ∈ (↑U : Set (Symm d))
    rw [← he]
    exact Set.mem_range_self y⟩
  have hi' : Function.Injective e := fun _ _ heq => hf (congrArg Subtype.val heq)
  have hs : Function.Surjective e := by
    intro A
    obtain ⟨y,hy⟩ := (show A.val ∈ Set.range f by rw [he]; exact A.property)
    exact ⟨y,Subtype.ext hy⟩
  refine ⟨?_,hi.comp e hi',?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective e ⟨hi',hs⟩),Nat.card_eq_fintype_card,
      Fintype.card_coe,hn]
  · change ∀ A, A ∈ Submodule.span ℝ (Set.range f) ↔ _
    rw [he]
    exact hb

end Residual
end Gerzon.Projective
end


/-!
An explicit equality case for the flat-rank inequality in §2. The seven
coordinates are the seven degree ≤ 2 characters used in the manuscript.
Their orthogonal projection away from the all-ones vector gives a
six-dimensional target. This is the same quartic up to a positive scale.
-/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat.Sharpness
set_option maxHeartbeats 1500000

abbrev W := EuclideanSpace ℝ (Fin 4)
abbrev Z := EuclideanSpace ℝ (Fin 7)
def ones : Z := (WithLp.equiv 2 _).symm (fun _ => (1:ℝ))
abbrev E := (span ℝ {ones})ᗮ

def raw (x y : W) : Z := (WithLp.equiv 2 _).symm ![
  x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3,
  x 0*y 1+x 1*y 0, x 0*y 2+x 2*y 0, x 0*y 3+x 3*y 0,
  x 1*y 2+x 2*y 1, x 1*y 3+x 3*y 1, x 2*y 3+x 3*y 2]

def g : W →ₗ[ℝ] W →ₗ[ℝ] Z :=
  LinearMap.mk₂ ℝ raw
    (by intro x z y; ext i; fin_cases i <;> simp [raw] <;> ring)
    (by intro r x y; ext i; fin_cases i <;> simp [raw] <;> ring)
    (by intro x y z; ext i; fin_cases i <;> simp [raw] <;> ring)
    (by intro r x y; ext i; fin_cases i <;> simp [raw] <;> ring)

def β : W →ₗ[ℝ] W →ₗ[ℝ] E := g.compr₂ E.orthogonalProjection.toLinearMap

private theorem ip_real (a b : ℝ) : ⟪a,b⟫ = a*b :=
  (show ⟪a,b⟫ = b*a from rfl).trans (mul_comm _ _)

theorem norm_ones : ⟪ones,ones⟫ = 7 := by
  norm_num [PiLp.inner_apply,ip_real,ones,Fin.sum_univ_succ]

theorem dimE : finrank ℝ E = 6 := by
  have h0 : ones ≠ 0 := by
    intro h
    have := norm_ones
    rw [h,inner_zero_left] at this
    norm_num at this
  have h := (span ℝ {ones}).finrank_add_finrank_orthogonal
  have hz : finrank ℝ Z = 7 := by simp [Z]
  rw [finrank_span_singleton h0,hz] at h
  unfold E
  omega

theorem expression (x y : W) :
    (β x y : Z) = raw x y - (⟪ones,raw x y⟫/7) • ones := by
  have he (z : Z) : ((span ℝ {ones}).orthogonalProjection z : Z) =
      (⟪ones,z⟫/7) • ones := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    · exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    · intro a ha
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [real_inner_smul_right, inner_sub_left,real_inner_smul_left,
        real_inner_comm ones z,norm_ones]
      ring
  change ((span ℝ {ones})ᗮ.orthogonalProjection (raw x y) : Z) = _
  rw [Submodule.orthogonalProjection_orthogonal_val,he]

theorem coefficient (h : E) (x y : W) : ⟪h,β x y⟫ = ⟪h.val,raw x y⟫ := by
  change ⟪h,E.orthogonalProjection (raw x y)⟫ = _
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left]

theorem tensor (x y a b : W) :
    ⟪β x y,β a b⟫ = ⟪raw x y,raw a b⟫ - ⟪ones,raw x y⟫/7*⟪ones,raw a b⟫ := by
  rw [coefficient,expression,inner_sub_left,real_inner_smul_left]

theorem symmetric : Symmetric β := by
  intro x y
  have h : raw x y = raw y x := by ext i; fin_cases i <;> simp [raw] <;> ring
  change E.orthogonalProjection (raw x y) = E.orthogonalProjection (raw y x)
  rw [h]

def total (x : W) := x 0+x 1+x 2+x 3

theorem sumRaw (x y : W) : ⟪ones,raw x y⟫ = total x * total y := by
  simp [ones,raw,total,PiLp.inner_apply,ip_real,Fin.sum_univ_succ]
  ring

theorem flat : IsFlat β := by
  intro x y v u
  have h : ⟪raw x y,raw v u⟫ = ⟪raw v y,raw x u⟫ := by
    simp [raw,PiLp.inner_apply,ip_real,Fin.sum_univ_succ]
    ring
  rw [tensor,tensor,h,sumRaw,sumRaw,sumRaw,sumRaw]
  ring

def e (i : Fin 4) : W := EuclideanSpace.single i 1
def pairs : Fin 7 → Fin 4 × Fin 4 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem diag (h : E) (i : Fin 4) : ⟪h,β (e i) (e i)⟫ = h.val 0 := by
  rw [coefficient]
  fin_cases i <;> simp [e,EuclideanSpace.single_apply,raw,PiLp.inner_apply,
    ip_real,Fin.sum_univ_succ]

theorem entry (h : E) (j : Fin 7) :
    ⟪h,β (e (pairs j).1) (e (pairs j).2)⟫ = h.val j := by
  rw [coefficient]
  fin_cases j <;> simp [e,EuclideanSpace.single_apply,pairs,raw,PiLp.inner_apply,
    ip_real,Fin.sum_univ_succ]

theorem commonKernel : ∀ x, (∀ y, β x y = 0) → x = 0 := by
  intro x hx
  have he := expression x (e 0)
  rw [hx] at he
  let c := ⟪ones,raw x (e 0)⟫/7
  have he' : raw x (e 0) = c • ones := sub_eq_zero.mp he.symm
  have hc : c = 0 := by
    have hh := congrArg (fun z : Z => z 6) he'
    simpa [e,EuclideanSpace.single_apply,ones,raw] using hh.symm
  rw [hc,zero_smul] at he'
  ext i
  fin_cases i <;>
    first
    | simpa [raw,e,EuclideanSpace.single_apply] using congrArg (fun z : Z => z 0) he'
    | simpa [raw,e,EuclideanSpace.single_apply] using congrArg (fun z : Z => z 1) he'
    | simpa [raw,e,EuclideanSpace.single_apply] using congrArg (fun z : Z => z 2) he'
    | simpa [raw,e,EuclideanSpace.single_apply] using congrArg (fun z : Z => z 3) he'

theorem spans : valueSpan β = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro h hh
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext j
  have h0 := ((valueSpan β).mem_orthogonal' h).mp hh _
    (mem_valueSpan β (e (pairs j).1) (e (pairs j).2))
  rw [entry] at h0
  exact h0

private theorem oddMultiple {a b : ℝ} (h : a*a=b*b) :
    ∃ n : ℤ, a=(2*(n:ℝ)+1)*b := by
  rcases mul_self_eq_mul_self_iff.mp h with h1 | h2
  · exact ⟨0,by push_cast; linarith⟩
  · exact ⟨-1,by push_cast; linarith⟩

theorem noRankOne : NoRankOne β := by
  intro h hr
  have he (i : Fin 7) : h.val i * h.val i = h.val 0 * h.val 0 := by
    let a := e (pairs i).1
    let b := e (pairs i).2
    have hp := rankOneFlat hr a a b b
    dsimp only [a,b] at hp
    rw [symmetric (e (pairs i).2) (e (pairs i).1),diag h (pairs i).1,diag h (pairs i).2,entry h i] at hp
    exact hp.symm
  have hsum : h.val 0 + (h.val 1 + (h.val 2 + (h.val 3 + (h.val 4 +
      (h.val 5 + h.val 6))))) = 0 := by
    have ho := ((span ℝ {ones}).mem_orthogonal h.val).mp h.property ones
      (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩)
    simpa [ones,PiLp.inner_apply,ip_real,Fin.sum_univ_succ] using ho
  obtain ⟨a,ha⟩ := oddMultiple (he 1)
  obtain ⟨b,hb⟩ := oddMultiple (he 2)
  obtain ⟨c,hc⟩ := oddMultiple (he 3)
  obtain ⟨d,hd⟩ := oddMultiple (he 4)
  obtain ⟨f,hf⟩ := oddMultiple (he 5)
  obtain ⟨g,hg⟩ := oddMultiple (he 6)
  let n := a+b+c+d+f+g
  have hne : 2*(n:ℝ)+7 ≠ 0 := by exact_mod_cast (show 2*n+7 ≠ 0 by omega)
  have hz : (2*(n:ℝ)+7)*h.val 0 = 0 := by
    dsimp [n]
    push_cast
    linarith only [hsum,ha,hb,hc,hd,hf,hg]
  have hz0 := (mul_eq_zero.mp hz).resolve_left hne
  have hh : h=0 := by
    apply Subtype.ext
    ext i
    have hi := he i
    rw [hz0,zero_mul] at hi
    exact (mul_eq_zero.mp hi).elim id id
  have hc0 : coeff β h = 0 := by
    ext x y
    simp only [coeff_apply,hh,inner_zero_left,LinearMap.zero_apply]
  rw [hc0,LinearMap.range_zero,finrank_bot] at hr
  contradiction

theorem sharp : Symmetric β ∧ IsFlat β ∧ NoRankOne β ∧ valueSpan β = ⊤ ∧
    (∀ x, (∀ y, β x y = 0) → x = 0) ∧ finrank ℝ W = 4 ∧ finrank ℝ E = 6 :=
  ⟨symmetric,flat,noRankOne,spans,commonKernel,by simp [W],dimE⟩

end Gerzon.Flat.Sharpness

end


/-! The codimension-one argument immediately after Corollary 2.3.
For an effective source of dimension at most two, a nonzero coefficient
annihilating a non-kernel vector is forced to have rank one. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
universe u v
variable {W : Type u} {E : Type v} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem spanDetects (hs : valueSpan β = ⊤) {e : E}
    (he : ∀ x y, ⟪e,β x y⟫ = 0) : e = 0 := by
  have hh : valueSpan β ≤ LinearMap.ker (innerₗ E e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    exact he x y
  have hm : e ∈ valueSpan β := by rw [hs]; trivial
  exact inner_self_eq_zero.mp (show ⟪e,e⟫ = 0 from hh hm)

omit [FiniteDimensional ℝ W] in
theorem removeSpan (hsp : valueSpan β = ⊤) (h : E) : valueSpan (remove β h) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro e he
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply spanDetects hsp
  intro x y
  have hh := ((valueSpan (remove β h)).mem_orthogonal' e).mp he _
    (mem_valueSpan (remove β h) x y)
  change coeff (remove β h) e x y = 0 at hh
  rw [remove_coeff] at hh
  exact hh

theorem codimOneFirst (hs : Symmetric β) (hf : IsFlat β) (hsp : valueSpan β = ⊤)
    (hk : finrank ℝ E + finrank ℝ (common β) ≤ finrank ℝ W + 1)
    (hn : finrank ℝ E ≠ 0) : ¬ NoRankOne β := by
  intro hr
  have hl := rankWithKernel hs hf hr
  have hex : ∃ x, x ∉ common β := by
    by_contra! h
    have hz : valueSpan β = ⊥ := by
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,rfl⟩
      exact (h x) y Submodule.mem_top
    rw [hsp] at hz
    exact hn (by rw [← finrank_top ℝ E,hz,finrank_bot])
  obtain ⟨x,hx⟩ := hex
  have hker : common β ≤ LinearMap.ker (β x) := by
    intro a ha
    rw [LinearMap.mem_ker,hs x a]
    exact ha x Submodule.mem_top
  have hj := Submodule.finrank_mono hker
  have he := (β x).finrank_range_add_finrank_ker
  have hlt : (LinearMap.range (β x))ᗮ ≠ ⊥ := by
    intro hz
    have hx' := Submodule.orthogonal_eq_bot_iff.mp hz
    rw [hx',finrank_top] at he
    omega
  obtain ⟨e,he',he0⟩ := (Submodule.ne_bot_iff _).mp hlt
  let G := coeff β e
  have hstrict : common β < LinearMap.ker G := by
    apply lt_of_le_of_ne
    · intro a ha
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro y
      change ⟪e,β a y⟫ = 0
      rw [ha y Submodule.mem_top,inner_zero_right]
    · intro heq
      apply hx
      rw [heq,LinearMap.mem_ker]
      apply LinearMap.ext
      intro y
      exact ((LinearMap.range (β x)).mem_orthogonal' e).mp he' _ ⟨y,rfl⟩
  have hdim := Submodule.finrank_lt_finrank_of_lt hstrict
  have hdim' := G.finrank_range_add_finrank_ker
  have hne : finrank ℝ (LinearMap.range G) ≠ 1 := hr e
  have hz : LinearMap.range G = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  apply he0
  apply spanDetects hsp
  intro a b
  have hm : G a ∈ LinearMap.range G := ⟨a,rfl⟩
  rw [hz,Submodule.mem_bot] at hm
  exact LinearMap.congr_fun hm b

private theorem decomposeAux (n : ℕ) :
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (β : W →ₗ[ℝ] W →ₗ[ℝ] E), Symmetric β → IsFlat β → valueSpan β = ⊤ →
      finrank ℝ E + finrank ℝ (common β) ≤ finrank ℝ W + 1 → finrank ℝ E = n →
      ∃ e : Fin n → E, Orthonormal ℝ e ∧
        ∀ i, finrank ℝ (LinearMap.range (coeff β (e i))) = 1 := by
  induction n with
  | zero =>
    intro E _ _ _ β _ _ _ _ _
    exact ⟨fun _ => 0,orthonormal_iff_ite.mpr (fun i => Fin.elim0 i),fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro E _ _ _ β hs hf hsp hk hdim
    have hr := codimOneFirst hs hf hsp hk (by omega)
    obtain ⟨h,hh,h1⟩ := unitRankOne hr
    have h0 : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
    have hdim' : finrank ℝ (remaining h) = n := by
      have he := (span ℝ {h}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton h0] at he
      unfold remaining
      omega
    have hs' : Symmetric (remove β h) := by
      intro x y
      change (remaining h).orthogonalProjection (β x y) =
        (remaining h).orthogonalProjection (β y x)
      rw [hs x y]
    have hg := kernelGrowth hh h1
    obtain ⟨e,ho,he⟩ := ih (remove β h) hs' (remove_flat hf hh h1) (removeSpan hsp h)
      (by omega) hdim'
    refine ⟨Fin.cons h (fun i => (e i).val),consOrthonormal hh ho,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact h1
    | succ i =>
      have hi := he i
      rw [remove_coeff] at hi
      exact hi

/-- In particular this holds for target dimension s+1 and s ≥ 4. -/
theorem codimOneDecomposition (hs : Symmetric β) (hf : IsFlat β) (hsp : valueSpan β = ⊤)
    (hk : ∀ x, (∀ y, β x y = 0) → x = 0) (hd : finrank ℝ E ≤ finrank ℝ W + 1) :
    ∃ B : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ∀ i, finrank ℝ (LinearMap.range (coeff β (B i))) = 1 := by
  have hk0 : common β = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    exact hk x (fun y => hx y Submodule.mem_top)
  obtain ⟨e,ho,he⟩ := decomposeAux (finrank ℝ E) β hs hf hsp
    (by rw [hk0,finrank_bot,add_zero]; exact hd) rfl
  have htop : span ℝ (Set.range e) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card ho.linearIndependent,Fintype.card_fin]
  refine ⟨OrthonormalBasis.mk ho htop.ge,?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact he

end Gerzon.Flat
end


/-! Arbitrarily many independent copies of a flat map. -/
noncomputable section
open Module Submodule
open scoped RealInnerProductSpace
namespace Gerzon.Flat
set_option maxHeartbeats 900000
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] {n : ℕ}
    {β : W →ₗ[ℝ] W →ₗ[ℝ] E}

abbrev Copies (V : Type*) (n : ℕ) := PiLp 2 (fun _ : Fin n => V)

def copies (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (n : ℕ) :
    Copies W n →ₗ[ℝ] Copies W n →ₗ[ℝ] Copies E n :=
  LinearMap.mk₂ ℝ
    (fun x y => (WithLp.equiv 2 _).symm (fun i => β (x i) (y i)))
    (by intro x z y; apply PiLp.ext; intro i; simp)
    (by intro r x y; apply PiLp.ext; intro i; simp)
    (by intro x y z; apply PiLp.ext; intro i; simp)
    (by intro r x y; apply PiLp.ext; intro i; simp)

theorem copiesApply (x y : Copies W n) (i : Fin n) :
    copies β n x y i = β (x i) (y i) := rfl

private def singleCopy (i : Fin n) (w : W) : Copies W n :=
  (WithLp.equiv 2 _).symm (fun j => if j = i then w else 0)

private theorem copyInner (h : Copies E n) (i : Fin n) (x y : W) :
    ⟪h,copies β n (singleCopy i x) (singleCopy i y)⟫ = ⟪h i, β x y⟫ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp [copiesApply,singleCopy]
  · intro j _ hj
    simp [copiesApply,singleCopy,hj]
  · simp

theorem copiesSymmetric (hs : Symmetric β) (n : ℕ) : Symmetric (copies β n) := by
  intro x y
  exact PiLp.ext (fun i => hs (x i) (y i))

theorem copiesFlat (hf : IsFlat β) (n : ℕ) : IsFlat (copies β n) := by
  intro x y a b
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => hf (x i) (y i) (a i) (b i))

theorem copiesCommon (hk : ∀ x, (∀ y, β x y = 0) → x = 0)
    (x : Copies W n) (hx : ∀ y, copies β n x y = 0) : x = 0 := by
  apply PiLp.ext
  intro i
  apply hk
  intro y
  have he := congrArg (fun z : Copies E n => z i) (hx (singleCopy i y))
  simpa [singleCopy,copiesApply] using he

variable [FiniteDimensional ℝ E]

theorem copiesSpan (hsp : valueSpan β = ⊤) (n : ℕ) : valueSpan (copies β n) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro h hh
  rw [Submodule.mem_bot]
  apply PiLp.ext
  intro i
  apply spanDetects hsp
  intro x y
  rw [← copyInner h i]
  exact ((valueSpan (copies β n)).mem_orthogonal' h).mp hh _
    (mem_valueSpan (copies β n) _ _)

omit [FiniteDimensional ℝ E] in
theorem copiesNoRankOne [FiniteDimensional ℝ W] (hr : NoRankOne β)
    (n : ℕ) : NoRankOne (copies β n) := by
  intro h hh
  have hz (i : Fin n) (x y : W) : ⟪h i, β x y⟫ = 0 := by
    by_contra hne
    let F := coeff β (h i)
    change F x y ≠ 0 at hne
    have hx : F x ≠ 0 := fun he => hne (LinearMap.congr_fun he y)
    have hc (z w : W) : F x y * F z w = F z y * F x w := by
      have he := rankOneFlat hh (singleCopy i x) (singleCopy i y)
        (singleCopy i z) (singleCopy i w)
      simp only [copyInner] at he
      exact he
    have hs : span ℝ {F x} = LinearMap.range F := by
      apply le_antisymm ((Submodule.span_singleton_le_iff_mem (F x) (LinearMap.range F)).mpr ⟨x,rfl⟩)
      rintro _ ⟨z,rfl⟩
      apply Submodule.mem_span_singleton.mpr
      refine ⟨F z y / F x y,?_⟩
      apply LinearMap.ext
      intro w
      rw [LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hne,
        mul_comm (F z w)]
      exact (hc z w).symm
    apply hr (h i)
    change finrank ℝ (LinearMap.range F) = 1
    rw [← hs,finrank_span_singleton hx]
  have he : coeff (copies β n) h = 0 := by
    ext x y
    simp only [coeff_apply,PiLp.inner_apply,copiesApply,hz,Finset.sum_const_zero,
      LinearMap.zero_apply]
  rw [he,LinearMap.range_zero,finrank_bot] at hh
  contradiction

theorem copiesDim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : finrank ℝ (Copies E n) = n * finrank ℝ E := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin n → E)).finrank_eq,Module.finrank_pi_fintype]
  simp

theorem Sharpness.multiples (n : ℕ) :
    Symmetric (copies Sharpness.β n) ∧ IsFlat (copies Sharpness.β n) ∧
    NoRankOne (copies Sharpness.β n) ∧ valueSpan (copies Sharpness.β n) = ⊤ ∧
    (∀ x, (∀ y, copies Sharpness.β n x y = 0) → x = 0) ∧
    finrank ℝ (Copies Sharpness.W n) = n*4 ∧ finrank ℝ (Copies Sharpness.E n) = n*6 := by
  obtain ⟨hs,hf,hr,hsp,hk,hw,he⟩ := Sharpness.sharp
  exact ⟨copiesSymmetric hs n,copiesFlat hf n,copiesNoRankOne hr n,copiesSpan hsp n,
    copiesCommon hk,by rw [copiesDim,hw],by rw [copiesDim,he]⟩

end Gerzon.Flat
end

/-! Functor of points of the affine chart. -/
noncomputable section
open Finset Gerzon.Geometry
open scoped Classical
namespace Gerzon.Projective
set_option maxHeartbeats 1000000
variable {d : ℕ} {ι : Type*} {q : ℝ} {v : ι → Vec d} {o : ι}
    {A : Type*} [CommRing A] [Algebra ℂ A]

lemma chartHom (f : RingChart q v o →ₐ[ℂ] A) :
    Chart q v o (fun j => f (coords q v o j)) := by
  have he (w : Vec d) : f (lin w (coords q v o)) = lin w (fun j => f (coords q v o j)) := by
    simp only [lin,map_sum,map_smul]
  have hquad : f (quad (coords q v o)) = quad (fun j => f (coords q v o j)) := by
    simp only [quad,map_sum,map_pow]
  constructor
  · intro i
    rw [← he,← hquad,← map_pow,← map_smul,(coordsChart q v o).1 i]
  · rw [← he,(coordsChart q v o).2,map_one]

theorem chartUniversal (y : Fin d → A) :
    Chart q v o y ↔ ∃! f : RingChart q v o →ₐ[ℂ] A, ∀ j, f (coords q v o j) = y j := by
  constructor
  · intro hy
    let Y := (MvPolynomial.X : Fin d → Poly d)
    let π := Ideal.Quotient.mkₐ ℂ (chartIdeal q v o)
    let F : Poly d →ₐ[ℂ] A := MvPolynomial.aeval y
    have hX (j : Fin d) : F (Y j) = y j := MvPolynomial.aeval_X _ _
    have he (w : Vec d) : F (lin w Y) = lin w y := by
      simp only [lin,map_sum,map_smul,hX]
    have hquad : F (quad Y) = quad y := by
      simp only [quad,map_sum,map_pow,hX]
    have hk : chartIdeal q v o ≤ RingHom.ker F := by
      apply Ideal.span_le.mpr
      intro p hp
      change F p = 0
      rcases Set.mem_insert_iff.mp hp with rfl | ⟨i,rfl⟩
      · change F (lin (v o) Y - 1) = 0
        rw [map_sub,he,hy.2,map_one,sub_self]
      · change F ((q:ℂ) • (lin (v i) Y)^2 - quad Y) = 0
        rw [map_sub,map_smul,map_pow,he,hquad,hy.1 i,sub_self]
    let f := Ideal.Quotient.liftₐ (chartIdeal q v o) F (fun _ ha => hk ha)
    have hf : f.comp π = F := Ideal.Quotient.liftₐ_comp _ _ _
    refine ⟨f,?_,?_⟩
    · intro j
      change f.comp π (Y j) = y j
      rw [hf,hX]
    · intro g hg
      apply Ideal.Quotient.algHom_ext ℂ
      change g.comp π = f.comp π
      rw [hf]
      apply MvPolynomial.algHom_ext
      intro j
      exact (hg j).trans (hX j).symm
  · rintro ⟨f,hf,_⟩
    have hh := chartHom f
    rwa [show (fun j => f (coords q v o j)) = y from funext hf] at hh

end Gerzon.Projective
end


noncomputable section
open Finset Gerzon.Geometry
open scoped Classical
namespace Gerzon.Projective
variable {d : ℕ} {q : ℝ} {S : Finset (Symm d)}

/-- The complex equations cut out exactly the complexification of the
real residual space, via real and imaginary parts of matrix entries. -/
theorem complexPerp (q : ℝ) (X : Symm d) (Y : Sym2 (Fin d) → ℂ) :
    gComplex q X Y = 0 ↔
    g q (fun a => (Y a).re) X = 0 ∧ g q (fun a => (Y a).im) X = 0 := by
  have hr : (gComplex q X Y).re = g q (fun a => (Y a).re) X := by
    rw [g_comm]
    simp only [gComplex,g,frob,tr,smul_eq_mul,Complex.sub_re,Complex.re_sum,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hi : (gComplex q X Y).im = g q (fun a => (Y a).im) X := by
    rw [g_comm]
    simp only [gComplex,g,frob,tr,smul_eq_mul,Complex.sub_im,Complex.im_sum,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add]
    ring
  rw [← hr,← hi]
  exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => Complex.ext h.1 h.2⟩

theorem criticalVeronese (h : Lines q S) (y : Fin d → ℂ) :
    Equations q h.vec y ↔
    ∀ X ∈ S, g q (fun a => (veronese y a).re) X = 0 ∧
      g q (fun a => (veronese y a).im) X = 0 := by
  rw [veroneseIntersection h.critical.qne h.norm]
  constructor
  · intro he X hX
    apply (complexPerp q X (veronese y)).mp
    simpa only [h.proj] using he ⟨X,hX⟩
  · intro he i
    rw [h.proj,complexPerp]
    exact he _ i.property

end Gerzon.Projective
end


/-! The exact cardinality and basis assertion of Proposition 5.3. -/
noncomputable section
open Finset Gerzon.Geometry Gerzon.Threshold
open scoped Classical
namespace Gerzon.Projective
variable {d p k : ℕ} {S : Finset (Symm d)}

theorem projectiveCompletion (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : k ≤ limit p) :
    Nonempty S ∧ ∀ o : S,
      (Module.Finite ℂ (RingChart p h.vec o) ∧ IsReduced (RingChart p h.vec o)) ∧
      Finite (Point p h.vec o) ∧
      (∀ y : Point p h.vec o, (fun j => (realVec y j:ℂ)) = y.val) ∧
      Nat.card (Point p h.vec o) = k ∧
      LinearIndependent ℝ (projector (q:=(p:ℝ)) (v:=h.vec) (o:=o)) ∧
      (∀ A : Symm d, A ∈ Submodule.span ℝ
        (Set.range (projector (q:=(p:ℝ)) (v:=h.vec) (o:=o))) ↔ ∀ C ∈ S, g p A C = 0) := by
  constructor
  · have hd := h.dim_nat
    have hq := squareLower hp
    have hL := limitSmall hp
    rw [Nat.choose_two_right,Nat.add_sub_cancel] at hc
    have hh := Nat.mul_le_mul_right d (show 8 ≤ d+1 by omega)
    have hpos : 0 < S.card := by omega
    obtain ⟨A,hA⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨A,hA⟩⟩
  · intro o
    have hv := Lines.fullSpan hp h hc hs
    have hq := h.critical.qne
    obtain ⟨U,hn,ha,hr,hi,hb⟩ := completionResidual hp hodd h hc hs
    exact ⟨finiteReduced hv hq o,finitePoints hv hq o,pointReal hv hq,
      countBasis h hv o hn ha hr hi hb⟩

end Gerzon.Projective
end

