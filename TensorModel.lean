import Critical

/-! §4. Frobenius coordinates in the full matrix space. We construct both maps
in the factorization of the operator and verify the Hilbert space identities. -/
noncomputable section
open Module Finset
open scoped RealInnerProductSpace
namespace Gerzon.Geometry
set_option maxHeartbeats 900000
variable {d k : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d} {B : Fin k → Symm d}
abbrev Arr (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

def emb (A : Symm d) : Arr d := (WithLp.equiv 2 _).symm (fun p => A s(p.1,p.2))

def raw (d : ℕ) : Eucl d →ₗ[ℝ] Eucl d →ₗ[ℝ] Arr d where
  toFun x :=
    { toFun := fun y => (WithLp.equiv 2 _).symm (fun p => x p.1 * y p.2)
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  map_add' := by intros; apply LinearMap.ext; intro; ext; simp [add_mul]
  map_smul' := by intros; apply LinearMap.ext; intro; ext; simp [mul_assoc]

lemma raw_apply (x y : Eucl d) (i j : Fin d) : raw d x y (i,j) = x i * y j := rfl

lemma raw_inner (x y z w : Eucl d) : ⟪raw d x y,raw d z w⟫ = ⟪x,z⟫ * ⟪y,w⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, scalar_inner, raw_apply, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma emb_inner (A C : Symm d) : ⟪emb A,emb C⟫ = frob A C := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, scalar_inner]
  rfl

def analysisOp (B : Fin k → Symm d) : Arr d →ₗ[ℝ] Eucl k where
  toFun A := (WithLp.equiv 2 _).symm (fun j => ⟪A,emb (B j)⟫)
  map_add' := by intros; ext; simp [inner_add_left]
  map_smul' := by intros; ext; simp [real_inner_smul_left,mul_sum,mul_left_comm]

def synthesisOp (B : Fin k → Symm d) : Eucl k →ₗ[ℝ] Arr d where
  toFun u := emb (∑ j, u j • B j)
  map_add' := by intros; ext; simp [emb, sum_apply, add_mul, sum_add_distrib]
  map_smul' := by intros; ext; simp [emb, sum_apply, mul_assoc, mul_sum]

def transfer (B : Fin k → Symm d) : Arr d →ₗ[ℝ] Arr d :=
  (synthesisOp B).comp (analysisOp B)

lemma analysis_raw (x y : Eucl d) :
    analysisOp B (raw d x y) = beta B x y := by
  ext j
  change ⟪raw d x y,emb (B j)⟫ = _
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, scalar_inner, raw_apply]
  rfl

lemma analysis_entry (A : Arr d) (j : Fin k) : analysisOp B A j = ⟪A,emb (B j)⟫ := rfl
lemma synthesis_sum (u : Eucl k) :
    synthesisOp B u = ∑ j, u j • emb (B j) := by
  ext p
  change emb (∑ j, u j • B j) p = _
  let f : Arr d →ₗ[ℝ] ℝ := 
    { toFun := fun a => a p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change emb (∑ j, u j • B j) p = f (∑ j, u j • emb (B j))
  rw [map_sum]
  change (∑ j, u j • B j) s(p.1,p.2) = _
  rw [sum_apply]
  rfl

lemma synthesis_inner (u : Eucl k) (A : Arr d) :
    ⟪A,synthesisOp B u⟫ = ⟪analysisOp B A,u⟫ := by
  rw [synthesis_sum,inner_sum,PiLp.inner_apply]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_right,analysis_entry,scalar_inner,mul_comm]

lemma transfer_inner (A C : Arr d) :
    ⟪A,transfer B C⟫ = ⟪analysisOp B A,analysisOp B C⟫ :=
  synthesis_inner _ _

lemma Residual.gramOp (h : Residual q v B) (u w : Eucl k) :
    g q (∑ j, u j • B j) (∑ j, w j • B j) = ⟪u,w⟫ := by
  rw [g_sum,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [g_smul,g_comm,g_sum,sum_eq_single i, g_smul,h.diag,scalar_inner,mul_one]
  · exact fun j _ hji => by rw [g_smul,h.off j i hji,mul_zero]
  simp

lemma tr_mix (u : Eucl k) (e : Arr d) (he : ∀ j, analysisOp B e j = tr (B j)) :
    tr (∑ j, u j • B j) = ⟪e,synthesisOp B u⟫ := by
  rw [synthesis_inner,tr_sum,PiLp.inner_apply]
  simp only [tr_smul,he,scalar_inner,mul_comm]

lemma Residual.gramTransfer (h : Residual q v B) (e : Arr d)
    (he : ∀ j, analysisOp B e j = tr (B j)) (A C : Arr d) :
    ⟪transfer B A, transfer B C⟫ = ⟪A,transfer B C⟫ +
      ⟪transfer B (q⁻¹ • e),A⟫ * ⟪transfer B (q⁻¹ • e),C⟫ := by
  have hh := h.gramOp (analysisOp B A) (analysisOp B C)
  unfold g at hh
  rw [tr_mix _ e he,tr_mix _ e he,← emb_inner] at hh
  change ⟪transfer B A,transfer B C⟫ - ⟪e,transfer B A⟫ * ⟪e,transfer B C⟫ / q^2 =
    ⟪analysisOp B A,analysisOp B C⟫ at hh
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm A (transfer B e),real_inner_comm C (transfer B e)]
  simp only [transfer_inner] at hh ⊢
  rw [real_inner_comm (analysisOp B A) (analysisOp B e),
    real_inner_comm (analysisOp B C) (analysisOp B e)] at hh
  rw [div_eq_mul_inv,← inv_pow] at hh
  linear_combination hh

lemma Residual.traceTransfer (h : Residual q v B) (e : Arr d)
    (he : ∀ j, analysisOp B e j = tr (B j)) :
    ⟪q⁻¹ • e,transfer B (q⁻¹ • e)⟫ = (k:ℝ)/(q^2-1) := by
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  have hh : ⟪e,transfer B e⟫ = tr (R B) := by
    change ⟪e,synthesisOp B (analysisOp B e)⟫ = _
    rw [← tr_mix _ _ he]
    simp only [R,Phi,frob_eye,he]
  rw [hh,h.trace_formula,Fintype.card_fin]
  have hn := h.toCritical.qne
  have hb := h.toCritical.bne
  field_simp
  <;> ring

lemma Residual.frameBound (h : Residual q v B) (u : Eucl k) (hu : ‖u‖ = 1) :
    1 ≤ ∑ i, ∑ j, ⟪u,beta B (unitVec i) (unitVec j)⟫^2 := by
  have hf : ∀ i j, ⟪u,beta B (unitVec i) (unitVec j)⟫ = (∑ a, u a • B a) s(i,j) := by
    intro i j
    simp only [PiLp.inner_apply,scalar_inner,beta_unit,sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [hf,sq]
  change 1 ≤ frob (∑ j, u j • B j) (∑ j, u j • B j)
  have hh := h.gramOp u u
  rw [g,real_inner_self_eq_norm_sq,hu,one_pow] at hh
  exact le_of_sub_nonneg (by linarith only [hh,div_nonneg (mul_self_nonneg (tr (∑ j, u j • B j))) (sq_nonneg q)])

end Gerzon.Geometry
end
