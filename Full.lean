import TensorModel
import Frames

/-! §4. Compression inequalities for a Parseval frame and a flat map. -/
noncomputable section
open Module Finset Gerzon.Flat Gerzon.Threshold
open scoped RealInnerProductSpace
namespace Gerzon.Frame
set_option maxHeartbeats 850000
variable {W E F : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ W] [InnerProductSpace ℝ E]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {t : W →ₗ[ℝ] W →ₗ[ℝ] F} {z : ι → W}
  {β : W →ₗ[ℝ] W →ₗ[ℝ] E} {Φ : F →ₗ[ℝ] F}
  (ht : ∀ x y a b, ⟪t x y,t a b⟫ = ⟪x,a⟫*⟪y,b⟫)
  (hz : ∀ x, ∑ i, ⟪z i,x⟫ • z i = x)
  (hs : Symmetric β) (hf : IsFlat β)
  (hc : ∀ x y a b, ⟪t x y,Φ (t a b)⟫ = ⟪β x y,β a b⟫)

lemma scaled (q : ℝ) (A B : F) : ⟪q⁻¹ • A,q⁻¹ • B⟫ = ⟪A,B⟫ / q^2 := by
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, ← inv_pow]
  ring

include hs hf hc in
lemma pack_cross (z : ι → W) (L M : Submodule ℝ W) :
    ⟪pack t z L,Φ (pack t z M)⟫ =
    ∑ i, ∑ j, ⟪β (pr L (z i)) (pr M (z j)),β (pr L (z i)) (pr M (z j))⟫ := by
  simp only [pack,map_sum,sum_inner,inner_sum,hc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hf,hs (pr M (z j)) (pr L (z i))]

include hs hf hc in
lemma pack_positive (z : ι → W) (L M : Submodule ℝ W) :
    0 ≤ ⟪pack t z L,Φ (pack t z M)⟫ := by
  rw [pack_cross hs hf hc]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => real_inner_self_nonneg

lemma ann_sub (β : W →ₗ[ℝ] W →ₗ[ℝ] E) (L : Submodule ℝ W) (x : W) :
    x - pr (annihilator β L)ᗮ x ∈ annihilator β L := by
  have h := Submodule.sub_orthogonalProjection_mem_orthogonal (K := (annihilator β L)ᗮ) x
  rwa [Submodule.orthogonal_orthogonal] at h

include hs hf hc in
lemma pack_agree (z : ι → W) (L : Submodule ℝ W) :
    ⟪pack t z L,Φ (pack t z (annihilator β L)ᗮ)⟫ = ⟪pack t z L,Φ (pack t z ⊤)⟫ := by
  rw [pack_cross hs hf hc,pack_cross hs hf hc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have ha := ann_sub β L (z j) _ (pr_mem L (z i))
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,hs (z j),hs (pr (annihilator β L)ᗮ (z j))] at ha
  rw [pr_top,ha]

include ht hz hs hf hc in
lemma side (q : ℝ) (L : Submodule ℝ W) {v b : ℕ}
    (hv : finrank ℝ L = v) (hb : finrank ℝ (annihilator β L)ᗮ ≤ b)
    (hframe : ∀ h : E, ‖h‖ = 1 → 1 ≤ ∑ i, ∑ j, ⟪h,β (z i) (z j)⟫^2) :
    SideData Φ (q⁻¹ • pack t z ⊤) (Φ (q⁻¹ • pack t z ⊤))
      (q⁻¹ • pack t z L) (q⁻¹ • pack t z (annihilator β L)ᗮ) ((v:ℝ)/q^2) ((b:ℝ)/q^2) := by
  let T := (annihilator β L)ᗮ
  have nn := sq_nonneg q
  constructor
  · rw [scaled,pack_size ht hz,hv]
  · rw [scaled,pack_trace ht hz,hv]
  · rw [scaled,scaled,pack_trace ht hz,pack_size ht hz]
  · rw [scaled,pack_size ht hz]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) nn
  · rw [map_smul,scaled,real_inner_comm (pack t z L)]
    exact div_nonneg (pack_positive hs hf hc z L ⊤) nn
  · rw [scaled,← hv]
    exact div_le_div_of_nonneg_right (pack_overlap ht hz L T) nn
  · rw [map_smul,scaled,scaled,pack_size ht hz,pack_cross hs hf hc]
    exact div_le_div_of_nonneg_right
      (supportFrame hs hf z (fun i => pr T (z i)) (fun i => ann_sub β L (z i)) hframe) nn
  · rw [← smul_sub,pack_compl ht hz,map_smul,scaled]
    exact div_nonneg (pack_positive hs hf hc z Tᗮ T) nn
  · rw [map_smul,map_smul,scaled,scaled,pack_agree hs hf hc]

include hs hf hc in
lemma packed_zero (z : ι → W) (L M : Submodule ℝ W)
    (ho : ∀ x ∈ L, ∀ y ∈ M, β x y = 0) :
    ⟪pack t z L,Φ (pack t z M)⟫ = 0 := by
  rw [pack_cross hs hf hc]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    rw [ho _ (pr_mem _ _) _ (pr_mem _ _),inner_zero_right]

end Gerzon.Frame
end

/-! §4. Apply the abstract compression argument to the given residual space. -/
noncomputable section
open Module Finset Gerzon.Flat Gerzon.Frame Gerzon.Threshold
open scoped RealInnerProductSpace
namespace Gerzon.Geometry
set_option maxHeartbeats 1400000
variable {d k : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d} {B : Fin k → Symm d}

abbrev W (B : Fin k → Symm d) := source (beta B)

def frameVec (B : Fin k → Symm d) (i : Fin d) : W B :=
  (W B).orthogonalProjection (unitVec i)

def restricted (B : Fin k → Symm d) : W B →ₗ[ℝ] W B →ₗ[ℝ] Arr d :=
  (raw d).compl₁₂ (W B).subtype (W B).subtype

lemma restricted_inner (x y a b : W B) :
    ⟪restricted B x y,restricted B a b⟫ = ⟪x,a⟫*⟪y,b⟫ :=
  raw_inner x.val y.val a.val b.val

lemma frameVec_sum (x : W B) :
    ∑ i, ⟪frameVec B i,x⟫ • frameVec B i = x := by
  have hi (i : Fin d) : ⟪frameVec B i,x⟫ = x.val i := by
    unfold frameVec
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,unitVec,
      EuclideanSpace.inner_single_left,map_one,one_mul]
  simp only [hi]
  simp only [frameVec,← map_smul,← map_sum,← basis_expand]
  exact Submodule.orthogonalProjection_mem_subspace_eq_self x

lemma frameVec_equiv (B : Fin k → Symm d) (i : Fin d) :
    beta B (frameVec B i).val = beta B (unitVec i) := by
  have he := Submodule.sub_orthogonalProjection_mem_orthogonal (K := W B) (unitVec i)
  change unitVec i - (frameVec B i).val ∈ (LinearMap.ker (beta B))ᗮᗮ at he
  rw [Submodule.orthogonal_orthogonal,LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  exact he.symm

lemma effective_entry (B : Fin k → Symm d) (i j : Fin d) :
    effective (beta B) (frameVec B i) (frameVec B j) = beta B (unitVec i) (unitVec j) := by
  change beta B (frameVec B i).val (frameVec B j).val = _
  rw [frameVec_equiv,beta_sym B,frameVec_equiv,beta_sym B]

lemma restricted_transfer (x y a b : W B) :
    ⟪restricted B x y,transfer B (restricted B a b)⟫ =
    ⟪effective (beta B) x y,effective (beta B) a b⟫ := by
  rw [transfer_inner]
  change ⟪analysisOp B (raw d x.val y.val),analysisOp B (raw d a.val b.val)⟫ = _
  rw [analysis_raw,analysis_raw]
  rfl

lemma frameTrace (B : Fin k → Symm d) (j : Fin k) :
    analysisOp B (pack (restricted B) (frameVec B) ⊤) j = tr (B j) := by
  have hi (i : Fin d) : analysisOp B (restricted B (frameVec B i) (frameVec B i)) =
      beta B (unitVec i) (unitVec i) :=
    (analysis_raw _ _).trans (effective_entry B i i)
  let f : Eucl k →ₗ[ℝ] ℝ :=
    { toFun := fun a => a j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change f (analysisOp B (pack (restricted B) (frameVec B) ⊤)) = _
  simp only [pack,pr_top,map_sum,hi,tr]
  exact sum_congr rfl fun i _ => beta_unit i i j

lemma Residual.asTensor (h : Residual q v B) :
    let I := q⁻¹ • pack (restricted B) (frameVec B) ⊤
    TensorData (transfer B) I (transfer B I) ((k:ℝ)/(q^2-1))
      ((finrank ℝ (W B):ℝ)/q^2) := by
  intro I
  refine ⟨rfl,h.gramTransfer _ (frameTrace B), h.traceTransfer _ (frameTrace B),?_⟩
  unfold I
  rw [scaled,pack_size restricted_inner frameVec_sum,finrank_top]

lemma vanishes (V U : Submodule ℝ (W B))
    (ho : ∀ x ∈ V, ∀ y ∈ U, effective (beta B) x y = 0) :
    ∀ A x y, x ∈ V → y ∈ U → ⟪transfer B A,restricted B x y⟫ = 0 := by
  intro A x y hx hy
  rw [real_inner_comm,transfer_inner]
  change ⟪analysisOp B (raw d x.val y.val),analysisOp B A⟫ = _
  rw [analysis_raw,show beta B x.val y.val = 0 from ho x hx y hy,inner_zero_left]

lemma Residual.strongExclusion {p : ℕ} (h : Residual (p:ℝ) v B) (hp : 101 ≤ p)
    (hk : 0 < k) (hbig : 1000*k ≤ 503*(p*p))
    (hn : ¬ ∃ y : Vec d, ip y y = (p:ℝ) ∧ ∀ i, g p (P y) (P (v i)) = 0) : False := by
  have hQ : 10000 ≤ p*p := Nat.le_trans (by decide : 10000 ≤ 101*101) (Nat.mul_le_mul hp hp)
  have hr := h.noRankOne hn
  have hb : RankBounds (p*p) k (finrank ℝ (W B)) := by
    rw [W,effectiveDim]
    exact ⟨(h.obstruction hk hn).lower.trans (Nat.mul_le_mul_right _ (rank_beta B)),
      beta_bound B h.isFlat hr⟩
  have hpar := naturalParameters hQ hk hbig hb
  rw [Nat.cast_mul,← sq] at hpar
  obtain ⟨hpos,he,hm⟩ := naturalRoom hQ hk hbig hb
  have hs := effectiveSymmetric (beta_sym B)
  have hf := effectiveFlat h.isFlat
  obtain ⟨V,U,hV,hU,ho,hD,hE⟩ :=
    chain hs hf (effectiveNoRankOne (beta_sym B) hr) (effectiveKernel (beta_sym B))
      (by simpa using he : 4*finrank ℝ (Eucl k) =
        6*finrank ℝ (W B) + rho k (finrank ℝ (W B))) hpos hm
  have hf' : ∀ u : Eucl k, ‖u‖ = 1 → 1 ≤ ∑ i, ∑ j,
      ⟪u,effective (beta B) (frameVec B i) (frameVec B j)⟫^2 := by
    intro u hu
    simp only [effective_entry]
    exact h.frameBound u hu
  have horth := packed_zero hs hf restricted_transfer (frameVec B) V U ho
  exact compressionContradiction hpar h.asTensor
    (side restricted_inner frameVec_sum hs hf restricted_transfer p V hV hD hf')
    (side restricted_inner frameVec_sum hs hf restricted_transfer p U hU hE hf')
    (joint restricted_inner frameVec_sum V U p (transfer B) horth (vanishes V U ho))

end Gerzon.Geometry
end
/-! Completion for the entire piecewise limit, and the residual projectors. -/
noncomputable section
open Finset Gerzon.Threshold
open scoped Classical
namespace Gerzon.Geometry
set_option maxHeartbeats 700000
variable {d p k : ℕ} {S T : Finset (Symm d)} {q : ℝ}

theorem addLine (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hk : 0 < k) (hs : k ≤ limit p) :
    ∃ y : Vec d, ip y y = (p:ℝ) ∧ ∀ A ∈ S, g p (P y) A = 0 := by
  by_cases hsmall : p < 101
  · exact firstAdd hp hodd h hc hk (by simpa [limit,hsmall] using hs)
  obtain ⟨B,hb⟩ := h.critical.exists_residual (k := k) (by rwa [Fintype.card_coe])
  have hbig : 1000*k ≤ 503*(p*p) := by
    simp only [limit,if_neg hsmall] at hs
    omega
  by_contra hn
  apply hb.strongExclusion (by omega) hk hbig
  rintro ⟨y,hy,he⟩
  apply hn
  refine ⟨y,hy,?_⟩
  intro A ha
  simpa only [h.proj] using he ⟨A,ha⟩

theorem completionExists (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : k ≤ limit p) :
    ∃ T, Completes p S T := by
  induction k generalizing S with
  | zero => exact ⟨S, Subset.rfl, h, by simpa using hc⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := addLine hp hodd h hc (Nat.succ_pos k) hs
    obtain ⟨hn,hnew⟩ := h.insert y hy he
    obtain ⟨T,ht,hT,hcT⟩ := ih hnew (by rw [card_insert_of_not_mem hn]; omega) (by omega)
    exact ⟨T, Subset.trans (subset_insert _ _) ht, hT, hcT⟩

lemma Lines.dim_nat (h : Lines (p:ℝ) S) : p*p = d+2 := by
  simpa only [sq] using (show p^2 = d+2 by exact_mod_cast h.dim)

/-- Theorem 1.1. Projectors identify the two choices of sign of a representative. -/
theorem completion (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : k ≤ limit p) :
    ∃! T, Completes p S T := by
  obtain ⟨T, hst,hT,ht⟩ := completionExists hp hodd h hc hs
  refine ⟨T, ⟨hst,hT,ht⟩, ?_⟩
  rintro U ⟨hsu,hU,hu⟩
  have hd := h.dim_nat
  have hl := limitSmall hp
  exact smallUnique hU hT hu ht hsu hst (by omega)

/-- Theorem 4.1. The rational threshold is cleared exactly. -/
theorem refinedCompletion (hp : 101 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : 1000*k ≤ 503*(p*p)) :
    ∃! T, Completes p S T := by
  exact completion (by omega) hodd h hc (by rw [limit,if_neg (by omega)]; omega)

lemma complement_span (hT : Lines q T) (ht : T.card = (d+1).choose 2) (hst : S ⊆ T)
    (A : Symm d) : A ∈ Submodule.span ℝ (↑(T \ S) : Set (Symm d)) ↔
      ∀ C ∈ S, g q A C = 0 := by
  constructor
  · intro ha C hc
    induction ha using Submodule.span_induction with
    | mem x hx =>
      have h := mem_sdiff.mp hx
      exact hT.ortho _ h.1 _ (hst hc) (fun e => h.2 (e.symm ▸ hc))
    | zero => simp [g,frob,tr]
    | add x y _ _ hx hy => rw [g_add,hx,hy,add_zero]
    | smul a x _ hx => rw [g_smul,hx,mul_zero]
  · intro ho
    rw [← hT.expand ht A]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ S
    · rw [ho _ hi,zero_div,zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_sdiff.mpr ⟨i.property,hi⟩))

theorem completionResidual (hp : 3 ≤ p) (hodd : p%2 = 1) (h : Lines (p:ℝ) S)
    (hc : S.card + k = (d+1).choose 2) (hs : k ≤ limit p) :
    ∃ U : Finset (Symm d), U.card = k ∧
      (∀ y : Vec d, ip y y = (p:ℝ) → (P y ∈ U ↔ ∀ A ∈ S, g p (P y) A = 0)) ∧
      (∀ A ∈ U, ∃ y, ip y y = (p:ℝ) ∧ P y = A) ∧
      LinearIndependent ℝ (fun i : U => i.val) ∧
      (∀ A : Symm d, A ∈ Submodule.span ℝ (↑U : Set (Symm d)) ↔ ∀ C ∈ S, g p A C = 0) := by
  obtain ⟨T,hst,hT,ht⟩ := completionExists hp hodd h hc hs
  have hU : Lines (p:ℝ) (T \ S) := hT.subfamily sdiff_subset
  refine ⟨T \ S,by rw [card_sdiff hst]; omega, ?_, hU.repr,hU.independent,
    complement_span hT ht hst⟩
  intro y hy
  constructor
  · intro hmem
    exact (complement_span hT ht hst _).mp (Submodule.subset_span hmem)
  · intro hy'
    have hlimit := limitSmall hp
    have := h.dim_nat
    exact mem_sdiff.mpr ⟨hT.exhaustive ht hst (by omega) y hy hy', (h.insert y hy hy').1⟩

end Gerzon.Geometry
end
