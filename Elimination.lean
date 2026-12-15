import CoveringWindow
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
§10.5. An elimination proof of the two mixed-product tests. We choose
a maximal valuation-ring pivot in each finite array. This avoids the
need to use canonical forms. Coefficients in P,T,C may have denominators.
-/
noncomputable section
open Matrix Module Finset
open scoped Classical
namespace Gerzon.Congruences.Covering
set_option maxHeartbeats 900000

variable {K R k X Y : Type} [Field K] [CommRing R] [Field k] [Algebra R K]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {a b n s t N : ℕ} {π : R →+* k}

abbrev Pair (R K X Y : Type) [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :=
  X →ₗ[R] Y →ₗ[R] K

local notation "ι" => algebraMap R K

/-- The two elementary valuation properties used by the elimination. -/
structure LocalData (K : Type) [Field K] [Algebra R K] (π : R →+* k) : Prop where
  total : ∀ a b : K, (∃ r : R, a = algebraMap R K r * b) ∨
    (∃ r : R, b = algebraMap R K r * a)
  invert : ∀ a : K, ¬ reduces (algebraMap R K) π a 0 →
    ∃ r : R, algebraMap R K r * a = 1

variable {C : Pair R K X Y}

private lemma largest {I : Type} [Fintype I] [Nonempty I] (D : LocalData K π)
    (f : I → K) : ∃ i, ∀ j, ∃ r : R, f j = r • f i := by
  have aux (S : Finset I) : ∃ i, ∀ j ∈ S, ∃ r : R, f j = r • f i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary I, by simp⟩
    | insert i S hi ih =>
      obtain ⟨t,ht⟩ := ih
      rcases D.total (f i) (f t) with ⟨r,h⟩ | ⟨r,h⟩
      · refine ⟨t,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨r,by rw [Algebra.smul_def,h]⟩
        exact ht j hj
      · refine ⟨i,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨1,(one_smul _ _).symm⟩
        obtain ⟨p,hp⟩ := ht _ hj
        exact ⟨p*r,by rw [hp,← smul_smul,show r • f i = f t by rw [Algebra.smul_def,h]]⟩
  obtain ⟨i,hi⟩ := aux univ
  exact ⟨i,fun j => hi j (mem_univ j)⟩

private def SpansOff (C : Pair R K X Y) (x : Fin a → X) (y : Fin b → Y) : Prop :=
  ∀ z : Y, ∃ r : Fin b → R, ∀ i, C (x i) z = ∑ j, r j • C (x i) (y j)

private def shorten (x : Fin (a+1) → X) (p : Fin (a+1)) (r : Fin (a+1) → R) :
    Fin a → X := fun i => x (p.succAbove i) - r (p.succAbove i) • x p

private theorem shrinkSpans {x : Fin (a+1) → X} {y : Fin (b+1) → Y}
    (hx : SpansOff C x y) (p : Fin (a+1)) (q : Fin (b+1))
    (r : Fin (a+1) → R) (s : Fin (b+1) → R)
    (hp : ∀ i, C (shorten x p r i) (y q) = 0) :
    SpansOff C (shorten x p r) (shorten y q s) := by
  intro z
  obtain ⟨u,hu⟩ := hx z
  refine ⟨fun j => u (q.succAbove j),?_⟩
  intro i
  calc
    _ = ∑ j, u j • C (shorten x p r i) (y j) := by
      simp only [shorten,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
      rw [hu,hu,Finset.smul_sum]
      simp only [smul_sub,Finset.sum_sub_distrib]
      rw [show (∑ j, r (p.succAbove i) • u j • C (x p) (y j)) =
          ∑ j, u j • r (p.succAbove i) • C (x p) (y j) from
          sum_congr rfl (fun j _ => smul_comm _ _ _)]
    _ = _ := by
      rw [Fin.sum_univ_succAbove _ q,hp,smul_zero,zero_add]
      apply sum_congr rfl
      intro j _
      change _ = u (q.succAbove j) •
        C (shorten x p r i) (y (q.succAbove j) - s (q.succAbove j) • y q)
      rw [map_sub,map_smul,hp,smul_zero,sub_zero]

private theorem shrinkDual {x : Fin (a+1) → X} {u : Fin (a+1) → (X →ₗ[R] R)}
    (hu : ∀ i j, u j (x i) = if i = j then 1 else 0)
    (p : Fin (a+1)) (r : Fin (a+1) → R) (i j : Fin a) :
    u (p.succAbove j) (shorten x p r i) = if i = j then 1 else 0 := by
  simp only [shorten,map_sub,map_smul,hu,if_neg (Ne.symm (p.succAbove_ne j)),smul_zero,
    sub_zero,Fin.succAbove_right_inj]

private structure Grid (C : Pair R K X Y) (n a b : ℕ) where
  x : Fin a → X
  y : Fin b → Y
  u : Fin a → (X →ₗ[R] R)
  v : Fin b → (Y →ₗ[R] R)
  h : Fin n → X
  l : Fin n → Y
  dx : ∀ i j, u j (x i) = if i = j then 1 else 0
  dy : ∀ i j, v j (y i) = if i = j then 1 else 0
  dual : ∀ i j, C (h i) (l j) = if i = j then 1 else 0
  ox : ∀ i j, C (x i) (l j) = 0
  oy : ∀ i j, C (h i) (y j) = 0
  sx : SpansOff C x y
  sy : SpansOff C.flip y x

private def initial (C : Pair R K X Y)
    (bx : Basis (Fin s) R X) (by' : Basis (Fin t) R Y) : Grid C 0 s t where
  x := bx
  y := by'
  u := bx.coord
  v := by'.coord
  h := Fin.elim0
  l := Fin.elim0
  dx := by intro i j; simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]
  dy := by intro i j; simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]
  dual := fun i => Fin.elim0 i
  ox := fun _ j => Fin.elim0 j
  oy := fun i => Fin.elim0 i
  sx := by
    intro z
    refine ⟨fun j => by'.repr z j,?_⟩
    intro i
    simpa only [map_sum,map_smul] using (congrArg (C (bx i)) (by'.sum_repr z)).symm
  sy := by
    intro z
    refine ⟨fun j => bx.repr z j,?_⟩
    intro i
    simpa only [map_sum,map_smul] using (congrArg (C.flip (by' i)) (bx.sum_repr z)).symm

private theorem nextGrid (D : LocalData K π) (G : Grid C n (a+1) (b+1))
    (hn : ¬ ∀ i j, reduces ι π (C (G.x i) (G.y j)) 0) :
    Nonempty (Grid C (n+1) a b) := by
  obtain ⟨⟨p,q⟩,hr⟩ := largest D (fun ij : Fin (a+1) × Fin (b+1) =>
    C (G.x ij.1) (G.y ij.2))
  have hp : ¬ reduces ι π (C (G.x p) (G.y q)) 0 := by
    intro hm
    apply hn
    intro i j
    obtain ⟨r,he⟩ := hr (i,j)
    change C (G.x i) (G.y j) = r • C (G.x p) (G.y q) at he
    rw [he,Algebra.smul_def]
    have h : reduces ι π (ι r) (π r) := ⟨r,rfl,rfl⟩
    simpa only [mul_zero] using h.mul hm
  obtain ⟨w,hw⟩ := D.invert _ hp
  choose r hr' using fun i => hr (i,q)
  choose z hz' using fun j => hr (p,j)
  let x := shorten G.x p r
  let y := shorten G.y q z
  have hx (i : Fin a) : C (x i) (G.y q) = 0 := by
    simp only [x,shorten,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    exact sub_eq_zero.mpr (hr' _)
  have hy (j : Fin b) : C (G.x p) (y j) = 0 := by
    simp only [y,shorten,map_sub,map_smul]
    exact sub_eq_zero.mpr (hz' _)
  refine ⟨⟨x,y,(fun i => G.u (p.succAbove i)),(fun j => G.v (q.succAbove j)),
    Fin.cons (G.x p) G.h, Fin.cons (w • G.y q) G.l,shrinkDual G.dx p r,
    shrinkDual G.dy q z,?_,?_,?_,shrinkSpans G.sx p q r z hx,shrinkSpans G.sy q p z r hy⟩⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp only [Fin.cons_zero,map_smul,Algebra.smul_def,hw,if_true]
    · simp [G.ox,Ne.symm (Fin.succ_ne_zero _)]
    · simp [G.oy]
    · simp only [Fin.cons_succ,G.dual,Fin.succ_inj]
  · intro i j
    cases j using Fin.cases
    · simp [hx]
    · simp [x,shorten,G.ox]
  · intro i j
    cases i using Fin.cases
    · simp [hy]
    · simp [y,shorten,G.oy]

private theorem finishGrid (D : LocalData K π) (G : Grid C n a b) :
    ∃ (l c d : ℕ) (H : Grid C l c d), l+c = n+a ∧ l+d = n+b ∧
      ∀ i j, reduces ι π (C (H.x i) (H.y j)) 0 := by
  induction a generalizing b n with
  | zero => exact ⟨_,_,_,G,rfl,rfl,fun i => Fin.elim0 i⟩
  | succ a ih =>
    cases b with
    | zero => exact ⟨_,_,_,G,rfl,rfl,fun _ j => Fin.elim0 j⟩
    | succ b =>
      by_cases hn : ∀ i j, reduces ι π (C (G.x i) (G.y j)) 0
      · exact ⟨_,_,_,G,rfl,rfl,hn⟩
      obtain ⟨G'⟩ := nextGrid D G hn
      obtain ⟨l,c,d,H,hc,hd,he⟩ := ih G'
      exact ⟨l,c,d,H,by omega,by omega,he⟩

/-- Eliminating one column per row gives the vanishing P rectangle.
No diagonal entries of P are required to be integral. -/
private theorem orthogonalColumns (D : LocalData K π) (P : Pair R K X X)
    (u : Fin a → X) (z : Fin n → X) (w : Fin n → Y)
    (hd : ∀ i j, C (z i) (w j) = if i = j then 1 else 0)
    (A : Submodule R X) (hA : ∀ j, z j ∈ A) (hn : n = a+b) :
    ∃ (z' : Fin b → X) (w' : Fin b → Y),
      (∀ i j, C (z' i) (w' j) = if i = j then 1 else 0) ∧
      (∀ j, z' j ∈ A) ∧ ∀ i j, P (u i) (z' j) = 0 := by
  induction a generalizing n A with
  | zero =>
    rw [zero_add] at hn
    subst n
    exact ⟨z,w,hd,hA,fun i => Fin.elim0 i⟩
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p,hp⟩ := largest D (fun j => P (u 0) (z j))
      choose r hr using hp
      let z₁ := shorten z p r
      let w₁ := fun j => w (p.succAbove j)
      have hd' (i j : Fin n) : C (z₁ i) (w₁ j) = if i = j then 1 else 0 := by
        simp only [z₁,w₁,shorten,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
          hd,if_neg (Ne.symm (p.succAbove_ne j)),smul_zero,sub_zero,
          Fin.succAbove_right_inj]
      let A' := A ⊓ LinearMap.ker (P (u 0))
      have hm (i : Fin n) : z₁ i ∈ A' := by
        refine ⟨A.sub_mem (hA _) (A.smul_mem _ (hA _)),?_⟩
        change P (u 0) (z₁ i) = 0
        simp only [z₁,shorten,map_sub,map_smul]
        exact sub_eq_zero.mpr (hr _)
      obtain ⟨z',w',hd'',hm',he⟩ := ih (fun i => u i.succ) z₁ w₁ hd' A' hm (by omega)
      refine ⟨z',w',hd'',fun j => (hm' j).1,?_⟩
      intro i j
      cases i using Fin.cases with
      | zero => exact (hm' j).2
      | succ i => exact he i j

private theorem reducesOff {x : Fin a → X} {y : Fin b → Y} (h : SpansOff C x y)
    (hr : ∀ i j, reduces ι π (C (x i) (y j)) 0) (i : Fin a) (z : Y) :
    reduces ι π (C (x i) z) 0 := by
  obtain ⟨r,he⟩ := h z
  rw [he]
  have hh (S : Finset (Fin b)) : reduces ι π (∑ j ∈ S, r j • C (x i) (y j)) 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | insert j S hj ih =>
      rw [sum_insert hj,Algebra.smul_def]
      have hl : reduces ι π (ι (r j)) (π (r j)) := ⟨_,rfl,rfl⟩
      simpa only [mul_zero,zero_add] using (hl.mul (hr i j)).add ih
  exact hh _

private theorem reduceDiag {x y : K} {c : R} (h : x + y = ι c)
    (hy : reduces ι π y 0) : reduces ι π x (π c) := by
  have hc : reduces ι π (ι c) (π c) := ⟨_,rfl,rfl⟩
  rw [eq_sub_of_add_eq h]
  simpa only [sub_zero] using hc.sub hy

/-- The mixed identity on the two summands of the integral dual lattice. -/
def MixedIdentity (π : R →+* k) (B : Matrix (Fin N) (Fin N) K)
    (P : Pair R K X X) (T : Pair R K Y Y) (C : Pair R K X Y)
    (m : X → Y → Fin N → K) : Prop :=
  ∀ x y x' y', ∃ G : K,
    (m x y) ⬝ᵥ B.mulVec (m x' y') =
      P x x' * T y y' + C x y' * C x' y + G ∧ reduces ι π G 0

variable {B : Matrix (Fin N) (Fin N) K}
    {P : Pair R K X X} {T : Pair R K Y Y} {m : X → Y → Fin N → K}

private theorem smallTest (G : Grid C n a b) (hm : MixedIdentity π B P T C m)
    (hx : ∀ u : X →ₗ[R] R, ∃ x' y', ∀ x, P x x' + C x y' = ι (u x))
    (hy : ∀ v : Y →ₗ[R] R, ∃ y' x', ∀ y, T y y' + C x' y = ι (v y))
    (hz : ∀ i j, reduces ι π (C (G.x i) (G.y j)) 0) :
    mixedTest ι π B a b := by
  have hX := reducesOff G.sx hz
  have hY := reducesOff G.sy (π := π) (fun i j => hz j i)
  choose x' y₀ h₁ using fun i => hx (G.u i)
  choose y' x₀ h₂ using fun j => hy (G.v j)
  have hP (i j : Fin a) : reduces ι π (P (G.x i) (x' j)) (if i = j then 1 else 0) := by
    have he := reduceDiag (h₁ j (G.x i)) (hX i (y₀ j))
    by_cases h : i=j <;> simpa [G.dx,h] using he
  have hT (i j : Fin b) : reduces ι π (T (G.y i) (y' j)) (if i = j then 1 else 0) := by
    have he := reduceDiag (h₂ j (G.y i)) (hY i (x₀ j))
    by_cases h : i=j <;> simpa [G.dy,h] using he
  let e : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  let U := fun i => m (G.x (e i).1) (G.y (e i).2)
  let V := fun j => m (x' (e j).1) (y' (e j).2)
  refine ⟨Matrix.of U,Matrix.of (fun k j => V j k),e,?_⟩
  intro i j
  obtain ⟨g,hg,hg0⟩ := hm (G.x (e i).1) (G.y (e i).2) (x' (e j).1) (y' (e j).2)
  have hprod := (hX (e i).1 (y' (e j).2)).mul (hY (e i).2 (x' (e j).1))
  rw [zero_mul] at hprod
  refine ⟨_,_,_,g,?_,hP (e i).1 (e j).1,hT (e i).2 (e j).2,hprod,hg0⟩
  rw [Matrix.mul_assoc]
  exact hg

private theorem largeTest (D : LocalData K π) (G : Grid C n a b)
    (hm : MixedIdentity π B P T C m) :
    mixedTest ι π B (n/2) (n-n/2) := by
  let f : Fin (n/2) → Fin n := fun i => Fin.castLE (by omega) i
  have hf : Function.Injective f := fun _ _ he => Fin.ext (congrArg (fun i : Fin n => i.val) he)
  let x := fun i => G.h (f i)
  let y' := fun i => G.l (f i)
  obtain ⟨x',y,hd,_,hv⟩ := orthogonalColumns (b:=n-n/2) D P x G.h G.l G.dual ⊤
    (fun _ => Submodule.mem_top) (by omega)
  have hre {r : Type} [DecidableEq r] (i j : r) :
      reduces ι π (if i = j then (1:K) else 0) (if i = j then 1 else 0) := by
    by_cases h : i=j
    · exact ⟨1,by simp [h],by simp [h]⟩
    · exact ⟨0,by simp [h],by simp [h]⟩
  have hx (i j) : reduces ι π (C (x i) (y' j)) (if i = j then 1 else 0) := by
    unfold x y'
    simp only [G.dual,hf.eq_iff]
    exact hre _ _
  have hy (i j) : reduces ι π (C (x' j) (y i)) (if i = j then 1 else 0) := by
    simp only [hd,eq_comm]
    exact hre _ _
  let e : Fin (n/2*(n-n/2)) ≃ Fin (n/2) × Fin (n-n/2) := finProdFinEquiv.symm
  let U := fun i => m (x (e i).1) (y (e i).2)
  let V := fun j => m (x' (e j).2) (y' (e j).1)
  refine ⟨Matrix.of U,Matrix.of (fun k j => V j k),e,?_⟩
  intro i j
  obtain ⟨g,hg,hg0⟩ := hm (x (e i).1) (y (e i).2) (x' (e j).2) (y' (e j).1)
  rw [hv,zero_mul,zero_add] at hg
  refine ⟨_,_,0,g,?_,hx (e i).1 (e j).1,hy (e i).2 (e j).2,
    ⟨0,map_zero _,map_zero _⟩,hg0⟩
  rw [Matrix.mul_assoc,add_zero]
  exact hg

/-- Both rank tests from an integral inverse. No Smith-form or diagonal
hypothesis is imposed on any of the blocks P,T,C. -/
theorem mixedFromInverse (D : LocalData K π) (bx : Basis (Fin s) R X)
    (by' : Basis (Fin t) R Y) (hm : MixedIdentity π B P T C m)
    (hx : ∀ u : X →ₗ[R] R, ∃ x' y', ∀ x, P x x' + C x y' = ι (u x))
    (hy : ∀ v : Y →ₗ[R] R, ∃ y' x', ∀ y, T y y' + C x' y = ι (v y)) :
    ∃ l : ℕ, mixedTest ι π B (s-l) (t-l) ∧ mixedTest ι π B (l/2) (l-l/2) := by
  obtain ⟨l,a,b,G,ha,hb,hz⟩ := finishGrid D (initial C bx by')
  refine ⟨l,?_,largeTest D G hm⟩
  rw [show s-l=a by omega,show t-l=b by omega]
  exact smallTest G hm hx hy hz

end Gerzon.Congruences.Covering
end

/-! Rational arithmetic localized at p. The residue field is ZMod p. -/
noncomputable section
namespace Gerzon.Congruences.Covering
variable (p : ℕ) [hp : Fact p.Prime]

def localRing : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := by simp [hp.out.ne_one]
  one_mem' := by simp [hp.out.ne_one]
  add_mem' := by
    intro x y hx hy h
    exact (hp.out.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' := by
    intro x y hx hy h
    exact (hp.out.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy
  neg_mem' := by
    intro x hx
    change ¬ p ∣ (-x).den
    rw [Rat.den_neg_eq_den]
    exact hx

private lemma den_nonzero (a : localRing p) : (a.val.den : ZMod p) ≠ 0 :=
  fun h => a.property ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)

def reduction : localRing p →+* ZMod p where
  toFun a := (a.val : ZMod p)
  map_one' := Rat.cast_one
  map_zero' := Rat.cast_zero
  map_add' := fun a b => Rat.cast_add_of_ne_zero (den_nonzero p a) (den_nonzero p b)
  map_mul' := fun a b => Rat.cast_mul_of_ne_zero (den_nonzero p a) (den_nonzero p b)

theorem localInjective : Function.Injective (algebraMap (localRing p) ℚ) :=
  fun _ _ h => Subtype.ext h

private lemma integral_inv {a : ℚ} (ha : (a.num : ZMod p) ≠ 0) :
    a⁻¹ ∈ localRing p := by
  intro h
  have hd := Rat.den_dvd (a.den:ℤ) a.num
  rw [← Rat.inv_def'] at hd
  apply ha
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hd

private lemma integral_of_num {a : ℚ} (ha : (a.num : ZMod p) = 0) :
    a ∈ localRing p := by
  intro h
  have hn := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha)
  have h1 := Nat.dvd_gcd hn h
  rw [show a.num.natAbs.gcd a.den = 1 from a.reduced] at h1
  exact hp.out.ne_one (Nat.dvd_one.mp h1)

theorem localData : LocalData ℚ (reduction p) where
  total := by
    intro a b
    by_cases ha : a = 0
    · exact Or.inl ⟨0,by simp [ha]⟩
    by_cases hb : b = 0
    · exact Or.inr ⟨0,by simp [hb]⟩
    by_cases h : a/b ∈ localRing p
    · exact Or.inl ⟨⟨a/b,h⟩,(div_mul_cancel₀ _ hb).symm⟩
    have hi : (a/b)⁻¹ ∈ localRing p := integral_inv p (fun he => h (integral_of_num p he))
    refine Or.inr ⟨⟨(a/b)⁻¹,hi⟩,?_⟩
    change b = (a/b)⁻¹ * a
    rw [inv_div,div_mul_cancel₀ _ ha]
  invert := by
    intro a h
    have ha : a ≠ 0 := fun hz => h ⟨0,(map_zero _).trans hz.symm,map_zero _⟩
    have hn : (a.num : ZMod p) ≠ 0 := by
      intro he
      apply h
      refine ⟨⟨a,integral_of_num p he⟩,rfl,?_⟩
      change (a:ZMod p) = 0
      rw [Rat.cast_def,he,zero_div]
    exact ⟨⟨a⁻¹,integral_inv p hn⟩,inv_mul_cancel₀ ha⟩

theorem unitOfNotDvd (z : ℤ) (h : ¬ (p:ℤ) ∣ z) :
    ∃ u : localRing p, (z:localRing p) * u = 1 := by
  have hn : ¬ reduces (algebraMap (localRing p) ℚ) (reduction p) (z:ℚ) 0 := by
    rintro ⟨u,hu,hu'⟩
    have he : u = (z:localRing p) := localInjective p (hu.trans (map_intCast _ _).symm)
    rw [he,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hu'
    exact h hu'
  obtain ⟨u,hu⟩ := (localData p).invert _ hn
  refine ⟨u,localInjective p ?_⟩
  rw [map_mul,map_intCast,map_one,mul_comm,hu]

end Gerzon.Congruences.Covering
end
