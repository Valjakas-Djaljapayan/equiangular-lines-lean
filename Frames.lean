import Polar

/-! §4. A Parseval frame encodes an orthogonal projection as a sum of
rank-one tensors. The mixed tensor extracts the overlap in the joint
compression by a single contractive real-valued functional. -/
noncomputable section
open Module Submodule Finset
open scoped RealInnerProductSpace
namespace Gerzon.Frame

set_option maxHeartbeats 900000

variable {W F : Type*} [NormedAddCommGroup W] [NormedAddCommGroup F]
  [InnerProductSpace ℝ W] [InnerProductSpace ℝ F] [FiniteDimensional ℝ W]
  {ι : Type*} [Fintype ι]

def pr (L : Submodule ℝ W) (x : W) : W := L.orthogonalProjection x

theorem pr_mem (L : Submodule ℝ W) (x : W) : pr L x ∈ L :=
  (L.orthogonalProjection x).property

theorem pr_fix {L : Submodule ℝ W} {x : W} (hx : x ∈ L) : pr L x = x :=
  (Submodule.orthogonalProjection_eq_self_iff).mpr hx

@[simp] theorem pr_top (x : W) : pr ⊤ x = x := pr_fix Submodule.mem_top

@[simp] theorem pr_idem (L : Submodule ℝ W) (x : W) : pr L (pr L x) = pr L x :=
  pr_fix (pr_mem L x)

theorem pr_adj (L : Submodule ℝ W) (x y : W) : ⟪pr L x,y⟫ = ⟪x,pr L y⟫ :=
  L.inner_orthogonalProjection_left_eq_right x y

theorem pr_inner (L : Submodule ℝ W) (x y : W) :
    ⟪pr L x,pr L y⟫ = ⟪pr L x,y⟫ := by
  rw [← pr_adj,pr_idem]

theorem pr_compl (L : Submodule ℝ W) (x : W) : pr Lᗮ x = x-pr L x :=
  Submodule.orthogonalProjection_orthogonal_val x

theorem pr_le (L : Submodule ℝ W) (x : W) : ⟪pr L x,x⟫ ≤ ⟪x,x⟫ := by
  have hn : 0 ≤ ⟪x-pr L x,x-pr L x⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,pr_inner,
    real_inner_comm (pr L x) x] at hn
  linarith only [hn]

def pack (t : W →ₗ[ℝ] W →ₗ[ℝ] F) (z : ι → W) (L : Submodule ℝ W) : F :=
  ∑ i, t (pr L (z i)) (pr L (z i))

def mixed (t : W →ₗ[ℝ] W →ₗ[ℝ] F) (z : ι → W) (L M : Submodule ℝ W) : F :=
  ∑ i, t (pr L (z i)) (pr M (z i))

variable {t : W →ₗ[ℝ] W →ₗ[ℝ] F} {z : ι → W}
  (ht : ∀ x y a b, ⟪t x y,t a b⟫ = ⟪x,a⟫*⟪y,b⟫)
  (hz : ∀ x, ∑ i, ⟪z i,x⟫ • z i = x)

include hz in
omit [FiniteDimensional ℝ W] in
theorem frame_inner (x y : W) : ∑ i, ⟪z i,x⟫*⟪z i,y⟫ = ⟪x,y⟫ := by
  have he := congrArg (fun w : W => ⟪w,y⟫) (hz x)
  simpa only [sum_inner,real_inner_smul_left] using he

include ht hz in
theorem mixed_eval (L M : Submodule ℝ W) (x y : W) :
    ⟪mixed t z L M,t x y⟫ = ⟪pr L x,pr M y⟫ := by
  rw [mixed,sum_inner,← frame_inner hz (pr L x) (pr M y)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht,pr_adj,pr_adj]

include ht hz in
theorem pack_eval (L : Submodule ℝ W) (x y : W) :
    ⟪pack t z L,t x y⟫ = ⟪pr L x,y⟫ :=
  (mixed_eval ht hz L L x y).trans (pr_inner L x y)

include hz in
theorem trace_frame (L : Submodule ℝ W) :
    ∑ i, ⟪pr L (z i),pr L (z i)⟫ = (finrank ℝ L:ℝ) := by
  let b := stdOrthonormalBasis ℝ L
  have hex (i : ι) : ⟪pr L (z i),pr L (z i)⟫ =
      ∑ a, ⟪z i,(b a).val⟫*⟪z i,(b a).val⟫ := by
    change ⟪L.orthogonalProjection (z i), L.orthogonalProjection (z i)⟫ = _
    rw [← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro a _
    rw [real_inner_comm (L.orthogonalProjection (z i)) (b a),
      Submodule.inner_orthogonalProjection_eq_of_mem_right]
  simp_rw [hex]
  rw [Finset.sum_comm]
  have hn (a : Fin (finrank ℝ L)) : ⟪(b a).val,(b a).val⟫ = 1 :=
    (orthonormal_iff_ite.mp b.orthonormal a a).trans (if_pos rfl)
  simp only [frame_inner hz,hn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

include ht hz in
theorem pack_size (L : Submodule ℝ W) :
    ⟪pack t z L,pack t z L⟫ = (finrank ℝ L:ℝ) := by
  calc
    _ = ∑ i, ⟪pack t z L,t (pr L (z i)) (pr L (z i))⟫ := inner_sum univ (fun i => t (pr L (z i)) (pr L (z i))) _
    _ = _ := by simp_rw [pack_eval ht hz,pr_idem]; exact trace_frame hz L

include ht hz in
theorem pack_trace (L : Submodule ℝ W) :
    ⟪pack t z ⊤,pack t z L⟫ = (finrank ℝ L:ℝ) := by
  calc
    _ = ∑ i, ⟪pack t z ⊤,t (pr L (z i)) (pr L (z i))⟫ := inner_sum univ (fun i => t (pr L (z i)) (pr L (z i))) _
    _ = _ := by simp_rw [pack_eval ht hz,pr_top]; exact trace_frame hz L

include ht hz in
theorem pack_overlap (L M : Submodule ℝ W) :
    ⟪pack t z L,pack t z M⟫ ≤ (finrank ℝ L:ℝ) := by
  rw [real_inner_comm (pack t z M) (pack t z L),← trace_frame hz L]
  calc
    _ = ∑ i, ⟪pack t z M,t (pr L (z i)) (pr L (z i))⟫ := inner_sum univ (fun i => t (pr L (z i)) (pr L (z i))) _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [pack_eval ht hz]
      exact pr_le M _

private theorem mixed_orth {X : F} (h : ∀ x y, ⟪X,t x y⟫ = 0)
    (z : ι → W) (L M : Submodule ℝ W) : ⟪X,mixed t z L M⟫ = 0 := by
  simp only [mixed,inner_sum,h,sum_const_zero]

include ht hz in
theorem pack_compl (L : Submodule ℝ W) :
    pack t z ⊤ - pack t z L = pack t z Lᗮ := by
  let X := pack t z ⊤ - pack t z L - pack t z Lᗮ
  have he (x y : W) : ⟪X,t x y⟫ = 0 := by
    simp only [X,inner_sub_left,pack_eval ht hz,pr_top,pr_compl,sub_self]
  have h₀ : ⟪X,X⟫ = 0 := by
    have hp (S : Submodule ℝ W) : ⟪X,pack t z S⟫ = 0 := mixed_orth he z S S
    change ⟪X,pack t z ⊤-pack t z L-pack t z Lᗮ⟫ = 0
    rw [inner_sub_right,inner_sub_right,hp,hp,hp,sub_self,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h₀)

include ht hz in
theorem pack_right (L : Submodule ℝ W) : pack t z L = mixed t z ⊤ L := by
  let X := pack t z L-mixed t z ⊤ L
  have he (x y : W) : ⟪X,t x y⟫ = 0 := by
    rw [show X = pack t z L-mixed t z ⊤ L from rfl,inner_sub_left,pack_eval ht hz,mixed_eval ht hz,pr_top,pr_adj,sub_self]
  have h₀ : ⟪X,X⟫ = 0 := by
    change ⟪X,pack t z L-mixed t z ⊤ L⟫ = 0
    rw [inner_sub_right,show ⟪X,pack t z L⟫ = 0 from mixed_orth he z L L,
      mixed_orth he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h₀)

include ht hz in
theorem mixed_norm (L M : Submodule ℝ W) :
    ⟪mixed t z L M,mixed t z L M⟫ = ⟪pack t z L,pack t z M⟫ := by
  rw [pack_right ht hz M]
  calc
    _ = ∑ i, ⟪mixed t z L M,t (pr L (z i)) (pr M (z i))⟫ := inner_sum univ (fun i => t (pr L (z i)) (pr M (z i))) _
    _ = ∑ i, ⟪pack t z L,t (pr ⊤ (z i)) (pr M (z i))⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mixed_eval ht hz,pack_eval ht hz,pr_idem,pr_idem,pr_top]
    _ = _ := (inner_sum univ (fun i => t (pr ⊤ (z i)) (pr M (z i))) _).symm

include ht hz in
theorem mixed_top (L M : Submodule ℝ W) :
    ⟪pack t z ⊤,mixed t z L M⟫ = ⟪mixed t z L M,mixed t z L M⟫ := by
  have he : ∀ X : F, ⟪X,mixed t z L M⟫ = ∑ i, ⟪X,t (pr L (z i)) (pr M (z i))⟫ :=
    fun X => inner_sum univ (fun i => t (pr L (z i)) (pr M (z i))) X
  rw [he,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [pack_eval ht hz,mixed_eval ht hz,pr_top,pr_idem,pr_idem]

include ht hz in
theorem mixed_left (L M : Submodule ℝ W) :
    ⟪pack t z L,mixed t z L M⟫ = ⟪pack t z ⊤,mixed t z L M⟫ := by
  have he : ∀ X : F, ⟪X,mixed t z L M⟫ = ∑ i, ⟪X,t (pr L (z i)) (pr M (z i))⟫ :=
    fun X => inner_sum univ (fun i => t (pr L (z i)) (pr M (z i))) X
  rw [he,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [pack_eval ht hz,pack_eval ht hz,pr_top,pr_idem]

include ht hz in
theorem mixed_right (L M : Submodule ℝ W) :
    ⟪pack t z M,mixed t z L M⟫ = ⟪pack t z ⊤,mixed t z L M⟫ := by
  have he : ∀ X : F, ⟪X,mixed t z L M⟫ = ∑ i, ⟪X,t (pr L (z i)) (pr M (z i))⟫ :=
    fun X => inner_sum univ (fun i => t (pr L (z i)) (pr M (z i))) X
  rw [he,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [pack_eval ht hz,pack_eval ht hz,pr_top,pr_adj M,pr_idem]

def scalarCompression (H : F) : F →ₗ[ℝ] ℝ := ‖H‖⁻¹ • innerₗ F H

theorem scalar_apply (H X : F) : scalarCompression H X = ⟪X,H⟫/‖H‖ := by
  change ‖H‖⁻¹ * ⟪H,X⟫ = _
  rw [real_inner_comm X H,div_eq_mul_inv,mul_comm]

theorem scalar_contract (H X : F) :
    ⟪scalarCompression H X,scalarCompression H X⟫ ≤ ⟪X,X⟫ := by
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,scalar_apply,div_pow]
  by_cases h : ‖H‖ = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),div_zero,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · apply (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr
    rw [← real_inner_self_eq_norm_sq H,sq]
    exact real_inner_mul_inner_self_le _ _

private theorem norm_quot (H : F) : ‖H‖^2/‖H‖ = ‖H‖ := by
  by_cases h : ‖H‖ = 0
  · simp [h]
  · rw [sq,mul_div_cancel_right₀ _ h]

include ht hz in
theorem joint (L M : Submodule ℝ W) (q : ℝ) (Φ : F →ₗ[ℝ] F)
    (horth : ⟪pack t z L,Φ (pack t z M)⟫ = 0)
    (him : ∀ A x y, x ∈ L → y ∈ M → ⟪Φ A,t x y⟫ = 0) :
    Gerzon.Threshold.JointData Φ (q⁻¹ • pack t z ⊤) (Φ (q⁻¹ • pack t z ⊤))
      (q⁻¹ • pack t z L) (q⁻¹ • pack t z M) (scalarCompression (mixed t z L M)) := by
  have hzero (A : F) : scalarCompression (mixed t z L M) (Φ A) = 0 := by
    rw [scalar_apply,mixed,inner_sum]
    have he : ∀ i, ⟪Φ A,t (pr L (z i)) (pr M (z i))⟫ = 0 :=
      fun i => him _ _ _ (pr_mem _ _) (pr_mem _ _)
    simp only [he,sum_const_zero,zero_div]
  refine ⟨?_,scalar_contract _,hzero _,hzero _,hzero _,?_,?_,?_⟩
  · rw [map_smul,real_inner_smul_left,real_inner_smul_right,horth,mul_zero,mul_zero]
  · rw [scalar_apply,scalar_apply,real_inner_smul_left,real_inner_smul_left,mixed_left ht hz]
  · rw [scalar_apply,scalar_apply,real_inner_smul_left,real_inner_smul_left,mixed_right ht hz]
  · have he : scalarCompression (mixed t z L M) (q⁻¹ • pack t z ⊤) =
        q⁻¹ * ‖mixed t z L M‖ := by
      rw [scalar_apply,real_inner_smul_left,mixed_top ht hz,
        real_inner_self_eq_norm_sq,mul_div_assoc,norm_quot]
    rw [he,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right,← mixed_norm ht hz,
      real_inner_self_eq_norm_sq]
    ring

end Gerzon.Frame
