import Applications

/-! Gram determinants of integral lattices with integral dual norms. -/
noncomputable section
namespace Gerzon.Even
open Finset Matrix Gerzon.Geometry
variable {d n : ℕ} {v : Fin n → Vec d} (b : Basis (Fin d) ℝ (Vec d))
  (A : Matrix (Fin d) (Fin d) ℤ)

def db (i : Fin d) : Vec d := fun a => b.coord i (Pi.basisFun ℝ (Fin d) a)

lemma dbPair (x : Vec d) (i : Fin d) : ip x (db b i) = b.repr x i := by
  have h := congrArg (b.coord i) ((Pi.basisFun ℝ (Fin d)).sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at h
  exact h

lemma dbGram (i j : Fin d) : ip (db b i) (b j) = if i=j then 1 else 0 := by
  rw [Hole.symm,dbPair,b.repr_self_apply]
  simp only [eq_comm]

lemma gramPos (hA : ∀ i j, ip (b i) (b j) = (A i j:ℝ)) : 0 < A.det := by
  let X : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun a i => b i a)
  let Y : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i a => db b i a)
  have hy : Y*X = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact dbGram b i j
  have hg : (Int.castRingHom ℝ).mapMatrix A = Xᵀ*X := by
    ext i j
    exact (hA i j).symm
  have hd := Matrix.det_ne_zero_of_left_inverse hy
  have hh : 0 < (Int.castRingHom ℝ) A.det := by
    rw [RingHom.map_det,hg,Matrix.det_mul,Matrix.det_transpose,← sq]
    exact sq_pos_of_ne_zero hd
  exact_mod_cast (show 0 < (A.det:ℝ) from hh)

private lemma intInj {i j : ℤ} (h : (i:ℝ)=(j:ℝ)) : i=j := by exact_mod_cast h

lemma gramSymm (hA : ∀ i j, ip (b i) (b j) = (A i j:ℝ)) : A.IsSymm := by
  ext i j
  rw [transpose_apply]
  exact intInj (by rw [← hA,← hA,Hole.symm])

theorem gramDual (hA : ∀ i j, ip (b i) (b j) = (A i j:ℝ))
    (hc : ∀ i j, ∃ z : ℤ, b.repr (v i) j = (z:ℝ))
    (hl : ∀ w, (∀ i, ∃ z : ℤ, ip (v i) w = (z:ℝ)) → ∃ z : ℤ, ip w w = (z:ℝ)) :
    ∃ M : Matrix (Fin d) (Fin d) ℤ, (∀ i, M i i % 2 = 0) ∧ M.IsSymm ∧
      M*A = 2 • (1 : Matrix (Fin d) (Fin d) ℤ) := by
  have h1 (i j : Fin d) : ∃ z : ℤ, 2*ip (db b i) (db b j) = (z:ℝ) := by
    have hh (l : Fin d) (k : Fin n) : ∃ z : ℤ, ip (v k) (db b l) = (z:ℝ) := by
      rw [dbPair]; exact hc _ _
    obtain ⟨a,ha⟩ := hl _ (hh i)
    obtain ⟨c,he⟩ := hl _ (hh j)
    have add (x y z : Vec d) : ip x (y+z)=ip x y+ip x z := by
      simp only [ip,Pi.add_apply,mul_add,sum_add_distrib]
    obtain ⟨r,hr⟩ := hl (db b i + db b j) (fun k => by
      obtain ⟨l,hl'⟩ := hh i k
      obtain ⟨t,ht⟩ := hh j k
      exact ⟨l+t,by rw [add,hl',ht,Int.cast_add]⟩)
    rw [add,Hole.symm _ (db b i),Hole.symm _ (db b j),add,add,
      Hole.symm (db b j) (db b i)] at hr
    refine ⟨r-a-c,?_⟩
    push_cast
    linarith only [hr,ha,he]
  choose f hf using h1
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of f
  have hM (i j) : (M i j:ℝ) = 2*ip (db b i) (db b j) := (hf i j).symm
  refine ⟨M,?_,?_,?_⟩
  · intro i
    obtain ⟨z,hz⟩ := hl (db b i) (fun k => by rw [dbPair]; exact hc _ _)
    have he : M i i = 2*z := by
      apply intInj
      rw [hM,hz]; push_cast; rfl
    omega
  · ext i j
    rw [transpose_apply]
    exact intInj (by rw [hM,hM,Hole.symm])
  ext i j
  apply intInj
  rw [mul_apply,Matrix.smul_apply,nsmul_eq_mul,Matrix.one_apply,Int.cast_sum]
  simp only [Int.cast_mul,hM,←hA,Int.cast_natCast,Nat.cast_ofNat,apply_ite Int.cast,
    Int.cast_one,Int.cast_zero,mul_assoc,← mul_sum]
  have hs := Gerzon.Hole.ip_sum (fun k => b.repr (db b i) k) (fun k => b k) (b j)
  rw [b.sum_repr, dbGram] at hs
  simp_rw [dbPair]
  rw [hs]
  norm_num
end Gerzon.Even
end
