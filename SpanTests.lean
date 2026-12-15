import SpanEstimates
import SpanCost
/-! A subspace of test vectors, constructed by solving linear constraints
on pairs (w,a). Only three scalar constraints are needed. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Gerzon.Hole Module Matrix
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] {d r t : ℕ} {q k M β N α T : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}

lemma inverseMix_add (v a b : Vec r) :
    inverseMix v (a+b)=inverseMix v a+inverseMix v b := by
  have hm : mix v (a+b)=mix v a+mix v b := by
    ext z
    induction z using Sym2.inductionOn with
    | _ i j =>
      change (v i*(a j+b j)+(a i+b i)*v j)/2 =
        (v i*a j+a i*v j)/2+(v i*b j+b i*v j)/2
      ring
  have hi : ip v (a+b)=ip v a+ip v b := by simp [ip,mul_add,sum_add_distrib]
  simp only [inverseMix,mix_trace,hi]
  simp only [hm,add_div,add_smul]
  abel

lemma inverseMix_smul (v a : Vec r) (c : ℝ) :
    inverseMix v (c • a)=c • inverseMix v a := by
  have hm : mix v (c • a)=c • mix v a := by
    ext z
    induction z using Sym2.inductionOn with
    | _ i j =>
      change (v i*(c*a j)+(c*a i)*v j)/2 = c*((v i*a j+a i*v j)/2)
      ring
  have hi : ip v (c • a)=c*ip v a := by
    rw [ip,ip,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  simp only [inverseMix,mix_trace,hi]
  simp only [hm,smul_add,← MulAction.mul_smul,mul_div_assoc]

abbrev TestDomain (ι : Type) (r : ℕ) := EuclideanSpace ℝ (Fin r) × (ι → ℝ)

def constraints (y : ι → Vec r) (V : Vec r) (p b : ι → ℝ) :
    TestDomain ι r →ₗ[ℝ] Symm r × ℝ × ℝ × ℝ where
  toFun f := (inverseMix V (⇑f.1)-syn y f.2,∑ i,f.2 i,
    dot (evals y V (⇑f.1)) p,dot (evals y V (⇑f.1)) b)
  map_add' f g := by
    have ha : ∀ x : ι → ℝ,dot (evals y V (⇑(f+g).1)) x=
        dot (evals y V (⇑f.1)) x+dot (evals y V (⇑g.1)) x := by
      intro x
      simp [dot,evals,ip,mul_add,add_mul,sum_add_distrib]
    have hs : syn y (f+g).2=syn y f.2+syn y g.2 := by
      simp [syn,add_smul,sum_add_distrib]
    have hm : inverseMix V (⇑(f+g).1)=inverseMix V (⇑f.1)+inverseMix V (⇑g.1) :=
      inverseMix_add _ _ _
    rw [hm,hs,ha,ha]
    simp [sum_add_distrib,add_sub_add_comm]
  map_smul' c f := by
    have ha : ∀ x : ι → ℝ,dot (evals y V (⇑(c • f).1)) x=
        c*dot (evals y V (⇑f.1)) x := by
      intro x
      simp [dot,evals,ip,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    have hs : syn y (c • f).2=c • syn y f.2 := by
      simp [syn,smul_sum,MulAction.mul_smul]
    have hm : inverseMix V (⇑(c • f).1)=c • inverseMix V (⇑f.1) :=
      inverseMix_smul _ _ _
    rw [hm,hs,ha,ha]
    simp [mul_sum,smul_sub]

lemma Frame.syn_inj (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (hsmall : ∀ l : ι → ℝ,2*loss q y u l ≤ β*(∑ i,l i^2))
    (a : ι → ℝ) (ha : (∑ i,a i)=0) (hz : syn y a=0) : a=0 := by
  have hh := h.syn_g hs a
  rw [hz,ha,show g q (0 : Symm r) 0 = 0 by simp [g,frob,tr]] at hh
  have hb := h.toParameters.sizes.2.2.1
  have hu : (∑ i,a i^2) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hb
    simp only [mul_zero]
    simp only [mul_zero,zero_mul,zero_div,add_zero] at hh
    linarith only [hh,hsmall a]
  funext i
  have hi : a i^2 ≤ ∑ j,a j^2 :=
    single_le_sum (f := fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  change a i=0
  nlinarith only [hi,hu]

structure Tests (y : ι → Vec r) (p b : ι → ℝ) (V : Vec r)
    {n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) : Prop where
  ortho : Wᵀ*W=1
  rep : ∀ j,∃ a : ι → ℝ,inverseMix V (W.col j)=syn y a ∧
      (∑ i,a i)=0 ∧ dot (evals y V (W.col j)) p=0 ∧ dot (evals y V (W.col j)) b=0

set_option maxHeartbeats 500000 in
theorem Frame.test_space (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (hsmall : ∀ l : ι → ℝ,2*loss q y u l ≤ β*(∑ i,l i^2))
    (hm : (r:ℝ)=M) (V : Vec r) (b : ι → ℝ) :
    ∃ n : ℕ, M-k-3 ≤ (n:ℝ) ∧
      ∃ W : Matrix (Fin r) (Fin n) ℝ, Tests y (levers u) b V W := by
  let L := constraints y V (levers u) b
  let K := LinearMap.ker L
  let F := (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin r)) (ι → ℝ)).comp K.subtype
  let E := LinearMap.range F
  have hf : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    change x.val.1=0 at hx
    have he : L x.val = 0 := x.property
    change (inverseMix V (⇑x.val.1)-syn y x.val.2,∑ i,x.val.2 i,
      dot (evals y V (⇑x.val.1)) (levers u),dot (evals y V (⇑x.val.1)) b)=0 at he
    have h1 : inverseMix V (⇑x.val.1)-syn y x.val.2=0 := congrArg Prod.fst he
    have h2 : (∑ i,x.val.2 i)=0 := congrArg (fun f => f.2.1) he
    have h0 : inverseMix V (⇑x.val.1)=0 := by
      rw [hx]
      have ht := inverseMix_smul V 0 0
      simpa only [zero_smul] using ht
    rw [h0,zero_sub,neg_eq_zero] at h1
    exact Subtype.ext (Prod.ext hx (h.syn_inj hs hsmall _ h2 h1))
  have heq : finrank ℝ E = finrank ℝ K := LinearMap.finrank_range_of_inj hf
  have hc : Fintype.card ι+r ≤ ((r+1).choose 2+3)+finrank ℝ E := by
    rw [heq]
    have hd := L.finrank_range_add_finrank_ker
    have hl := (LinearMap.range L).finrank_le
    simp only [TestDomain,finrank_prod,finrank_euclideanSpace_fin,
      finrank_fintype_fun_eq_card] at hd
    simp only [Symm,finrank_prod,finrank_self,finrank_fintype_fun_eq_card,Sym2.card,
      Fintype.card_fin] at hl
    have hh : finrank ℝ (LinearMap.range L) ≤ (r+1).choose 2+3 := hl
    rw [Nat.add_comm (Fintype.card ι)]
    exact hd.ge.trans (Nat.add_le_add_right hh _)
  have hc' : (Fintype.card ι:ℝ)+r ≤ (((r+1).choose 2:ℕ):ℝ)+3+(finrank ℝ E:ℝ) := by
    exact_mod_cast hc
  have hb : β=M+1 := by linarith [h.hm,h.hb]
  have hn := h.hn
  rw [hb,← hm] at hn
  let e := stdOrthonormalBasis ℝ E
  let W : Matrix (Fin r) (Fin (finrank ℝ E)) ℝ := Matrix.of (fun i j => (e j).val i)
  refine ⟨finrank ℝ E,by linarith only [hc',h.size,hn,cast_choose r,hm],W,?_,?_⟩
  · exact matrix_orthonormal E e
  · intro j
    obtain ⟨x,hx⟩ := (e j).property
    have he : L x.val=0 := x.property
    change (inverseMix V (⇑x.val.1)-syn y x.val.2,∑ i,x.val.2 i,
      dot (evals y V (⇑x.val.1)) (levers u),dot (evals y V (⇑x.val.1)) b)=0 at he
    change x.val.1=(e j).val at hx
    rw [hx] at he
    refine ⟨x.val.2,sub_eq_zero.mp (congrArg Prod.fst he),congrArg (fun f => f.2.1) he,
      congrArg (fun f => f.2.2.1) he,congrArg (fun f => f.2.2.2) he⟩

end Gerzon.SpanBounds

/-! §8. The fourth moment. Matrices indexed by a product type are just
a convenient way to flatten the two free indices of a tensor. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι γ δ κ : Type} [Fintype ι] [Fintype γ] [Fintype δ] [Fintype κ]
  {d r t : ℕ} {q k M β N α T ℓ z : ℝ} {v : ι → Vec d}
  {y : ι → Vec r} {u : ι → Vec t}

def quad (A : Matrix γ γ ℝ) (x : γ → ℝ) := ∑ i,∑ j,x i*x j*A i j

lemma energy_transpose (A : Matrix γ δ ℝ) : energy Aᵀ=energy A := by
  simp only [energy,transpose_apply]
  exact sum_comm

lemma energy_gram (A : Matrix γ δ ℝ) : energy (A*Aᵀ)=energy (Aᵀ*A) := by
  rw [energy_trace,energy_trace,transpose_mul,transpose_mul,
    transpose_transpose,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    Matrix.mul_assoc (Aᵀ*A)]

lemma energy_smul (c : ℝ) (A : Matrix γ γ ℝ) : energy (c • A)=c^2*energy A := by
  simp only [energy,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_sum]

lemma quad_gram (A : Matrix γ δ ℝ) (x : γ → ℝ) :
    quad (A*Aᵀ) x=∑ j,(∑ i,x i*A i j)^2 := by
  rw [quad,show (∑ j,(∑ i,x i*A i j)^2)=
      ∑ j,∑ i,∑ l,(x i*A i j)*(x l*A l j) by simp only [sq,sum_mul_sum]]
  rw [sum_turn (fun j i l => (x i*A i j)*(x l*A l j))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [mul_apply,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_apply]
  ring

lemma trace_quad (A : Matrix γ γ ℝ) (B : Matrix γ δ ℝ) :
    (A*(B*Bᵀ)).trace=∑ j,quad A (B.col j) := by
  rw [← Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,mul_apply,transpose_apply,quad,mul_sum,Matrix.col]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

lemma energy_monotone (A : Matrix γ δ ℝ) (B : Matrix γ γ ℝ) (hB : Bᵀ=B)
    (h : ∀ x,quad (A*Aᵀ) x ≤ quad B x) :
    energy (A*Aᵀ) ≤ energy B := by
  let X := A*Aᵀ
  have hX : Xᵀ=X := by unfold X; rw [transpose_mul,transpose_transpose]
  have hh : (X*X).trace ≤ (B*X).trace := by
    conv_lhs => arg 1; arg 2; unfold X
    conv_rhs => arg 1; arg 2; unfold X
    rw [trace_quad,trace_quad]
    exact sum_le_sum fun j _ => h _
  have he : energy X=(X*X).trace := by rw [energy_trace,hX]
  have hc := trace_cauchy B X
  rw [← he] at hh
  rcases eq_or_lt_of_le (energy_nonneg X) with hz | hz
  · exact hz.ge.trans (energy_nonneg _)
  have h1 : Real.sqrt (energy X) ≤ Real.sqrt (energy B) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hz)
    rw [← sq,Real.sq_sqrt hz.le]
    exact hh.trans hc
  exact (Real.sqrt_le_sqrt_iff (energy_nonneg B)).mp h1

lemma quad_smul (c : ℝ) (A : Matrix γ γ ℝ) (x : γ → ℝ) :
    quad (c • A) x=c*quad A x := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def coeffMat (y : ι → Vec r) (a : ι → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of (fun j l => ∑ i,a i*(y i j*y i l))

lemma energy_coeff (y : ι → Vec r) (a : ι → ℝ) :
    energy (coeffMat y a)=tensor_size a y y := (tensor_size_eq a y y).symm

lemma quad_coeff (y : ι → Vec r) (a : ι → ℝ) (x : Vec r) :
    quad (coeffMat y a) x=∑ i,a i*ip (y i) x^2 := by
  simp only [ip,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_turn (fun i j l => a i*(y i j*x j*(y i l*x l)))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [coeffMat,Matrix.of_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma quad_duality (y : ι → Vec r) (a : ι → ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i,a i*quad A (y i))=((coeffMat y a)*Aᵀ).trace := by
  simp only [quad,mul_sum]
  rw [sum_turn (fun i j l => a i*(y i j*y i l*A j l))]
  simp only [Matrix.trace,diag_apply,mul_apply,transpose_apply,coeffMat,
    Matrix.of_apply,sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  ring

lemma Frame.quad_bound (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (A : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i,quad A (y i)^2) ≤ β*energy A + (∑ i,quad A (y i))^2/N := by
  obtain ⟨_,_,hb,_,hN,_⟩ := h.toParameters.sizes
  let f (i : ι) := quad A (y i)
  let a := fun i => f i-avg N f
  let s := ∑ i,a i^2
  have ha : (∑ i,a i)=0 := (centered h.size hN f).1
  have he : s=∑ i,a i*f i := by
    have hh : (∑ i,a i*f i)=s+(∑ i,a i)*avg N f := by
      unfold s
      rw [sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold a
      ring
    rw [hh,ha,zero_mul,add_zero]
  have hh : s ≤ Real.sqrt (energy (coeffMat y a))*Real.sqrt (energy A) := by
    have hc := trace_cauchy (coeffMat y a) Aᵀ
    rw [energy_transpose,← quad_duality] at hc
    exact he.trans_le hc
  have hu : s ≤ β*energy A := by
    have hs0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hs0 with hz | hz
    · exact hz.ge.trans (mul_nonneg hb.le (energy_nonneg A))
    have h2 := (sq_le_sq₀ hs0 (by positivity)).mpr hh
    rw [mul_pow,Real.sq_sqrt (energy_nonneg _),Real.sq_sqrt (energy_nonneg A),energy_coeff] at h2
    have hc := h.compress hs a
    rw [ha,zero_pow (by decide : 2 ≠ 0),add_zero] at hc
    have h3 : tensor_size a y y ≤ β*s := hc
    apply le_of_mul_le_mul_left _ hz
    linarith only [h2,mul_le_mul_of_nonneg_right h3 (energy_nonneg A)]
  have hf : s=(∑ i,f i^2)-(∑ i,f i)^2/N := by
    rw [he]
    simp only [a,avg,sub_mul,sum_sub_distrib,← mul_sum,← sq]
    rw [div_mul_eq_mul_div,← sq]
  change (∑ i,f i^2) ≤ _
  rw [hf] at hu
  exact sub_le_iff_le_add.mp hu

/- h and j are the two matrix indices of each of the linear slices. -/
def K (y : ι → Vec r) (W : Matrix γ ι ℝ) (x : Vec r) : Matrix (Fin r) γ ℝ :=
  Matrix.of (fun a b => ∑ i,ip (y i) x * y i a * W b i)

def flatten (y : ι → Vec r) (W : Matrix γ ι ℝ) : Matrix (Fin r × Fin r) γ ℝ :=
  Matrix.of (fun p b => ∑ i,y i p.1*y i p.2*W b i)

def unroll (y : ι → Vec r) (W : Matrix γ ι ℝ) : Matrix (Fin r) (Fin r × γ) ℝ :=
  Matrix.of (fun a p => flatten y W (a,p.1) p.2)

def form (y : ι → Vec r) (W : Matrix γ ι ℝ) (a b : Fin r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of (fun i j => (flatten y W*(flatten y W)ᵀ) (a,i) (b,j))

lemma K_entry (y : ι → Vec r) (W : Matrix γ ι ℝ) (x : Vec r) (a : Fin r) (b : γ) :
    K y W x a b = ∑ j,x j*flatten y W (a,j) b := by
  simp only [K,ip,Matrix.of_apply,flatten,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

lemma K_gram (y : ι → Vec r) (W : Matrix γ ι ℝ) (x : Vec r) (a b : Fin r) :
    (K y W x*(K y W x)ᵀ) a b = quad (form y W a b) x := by
  simp only [mul_apply,transpose_apply,K_entry,sum_mul_sum,quad,form,Matrix.of_apply]
  simp only [mul_sum]
  rw [sum_turn (fun h i j => (x i*flatten y W (a,i) h)*(x j*flatten y W (b,j) h))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  ring

lemma form_sum (y : ι → Vec r) (W : Matrix γ ι ℝ) :
    (∑ a,∑ b,energy (form y W a b))=energy ((flatten y W)ᵀ*flatten y W) := by
  rw [← energy_gram]
  simp only [energy,Fintype.sum_prod_type,form,Matrix.of_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

def overall (y : ι → Vec r) (W : Matrix γ ι ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of (fun a b => ∑ i,quad (form y W a b) (y i))

theorem Frame.fourth_bound (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (W : Matrix γ ι ℝ) :
    (∑ i,energy (K y W (y i)*(K y W (y i))ᵀ)) ≤
      β*energy ((flatten y W)ᵀ*flatten y W)+energy (overall y W)/N := by
  have hc := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => h.quad_bound hs (form y W a b)
  simp only [sum_add_distrib,← mul_sum,← sum_div,form_sum] at hc
  conv_lhs => simp only [energy,K_gram]
  rw [sum_turn (fun i a b => quad (form y W a b) (y i)^2)]
  exact hc

end Gerzon.SpanBounds

/-! Projection of the mixed columns away from their sum. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι γ : Type} [Fintype ι] [Fintype γ] {d r t : ℕ}
  {q k M β N α T ℓ z : ℝ} {v : ι → Vec d}
  {y : ι → Vec r} {u : ι → Vec t}

def act (W : Matrix γ ι ℝ) (a : ι → ℝ) (h : γ) := ∑ i,a i*W h i
def power (W : Matrix γ ι ℝ) (a : ι → ℝ) := ∑ h,act W a h^2
def corr (W : Matrix γ ι ℝ) (i : ι) := ∑ h,W h i*act W 1 h
def projectW (W : Matrix γ ι ℝ) : Matrix γ ι ℝ :=
  Matrix.of (fun h i => W h i-(corr W i/power W 1)*act W 1 h)

lemma power_gram (W : Matrix γ ι ℝ) (a : ι → ℝ) : quad (Wᵀ*W) a=power W a := by
  simpa only [transpose_transpose,transpose_apply,act,power] using quad_gram Wᵀ a

lemma power_block (y : ι → Vec r) (u : ι → Vec t) (a : ι → ℝ) :
    power (block y u) a=tensor_size a y u := by
  rw [power,tensor_size_eq,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [act,block,Matrix.of_apply,mul_comm]

lemma corr_dot (W : Matrix γ ι ℝ) (a : ι → ℝ) :
    dot a (corr W)=∑ h,act W a h*act W 1 h := by
  simp only [dot,corr,act,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma projectW_act (W : Matrix γ ι ℝ) (a : ι → ℝ) (h : γ) :
    act (projectW W) a h=act W a h-dot a (corr W)/power W 1*act W 1 h := by
  simp only [act,projectW,dot,Matrix.of_apply,mul_sub,sum_sub_distrib,
    ← mul_assoc,← mul_div_assoc,← sum_mul,← sum_div]

lemma projectW_zero (W : Matrix γ ι ℝ) (h : γ) : ∑ i,projectW W h i=0 := by
  have ht := projectW_act W 1 h
  have hd : dot (1 : ι → ℝ) (corr W)=power W 1 := by
    rw [corr_dot]
    simp only [power,sq]
  have hh : act (projectW W) 1 h=0 := by
    rw [ht,hd]
    by_cases hz : power W 1=0
    · have h1 : act W 1 h^2 ≤ power W 1 :=
        single_le_sum (f := fun j => act W 1 j^2) (fun _ _ => sq_nonneg _) (mem_univ h)
      have he : act W 1 h=0 := by nlinarith only [hz,h1]
      rw [he,mul_zero,sub_zero]
    rw [div_self hz,one_mul,sub_self]
  simpa only [act,Pi.one_apply,one_mul] using hh

lemma projectW_eq (W : Matrix γ ι ℝ) (a : ι → ℝ) (ha : dot a (corr W)=0) :
    power (projectW W) a=power W a := by
  simp only [power,projectW_act,ha,zero_div,zero_mul,sub_zero]

lemma projectW_le (W : Matrix γ ι ℝ) (a : ι → ℝ) :
    power (projectW W) a ≤ power W a := by
  let b := dot a (corr W)/power W 1
  have ht : power (projectW W) a=power W a-2*b*dot a (corr W)+b^2*power W 1 := by
    rw [corr_dot,power,power,power,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [projectW_act]
    unfold b
    ring
  have he : b^2*power W 1=b*dot a (corr W) := by
    by_cases hz : power W 1=0
    · simp [b,hz]
    unfold b
    field_simp
    ring
  have h0 : 0 ≤ power W 1 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ht,he,mul_nonneg (sq_nonneg b) h0]

lemma projectW_energy (W : Matrix γ ι ℝ) :
    energy (projectW W*(projectW W)ᵀ) ≤ energy (W*Wᵀ) := by
  rw [energy_gram,energy_gram]
  have hh := energy_monotone (projectW W)ᵀ (Wᵀ*W)
    (by rw [transpose_mul,transpose_transpose])
  rw [transpose_transpose] at hh
  exact hh (fun x => by rw [power_gram,power_gram]; exact projectW_le W x)

lemma projected_K_energy (y : ι → Vec r) (W : Matrix γ ι ℝ) (x : Vec r) :
    energy (K y (projectW W) x) ≤ energy (K y W x) :=
  sum_le_sum fun a _ => projectW_le W (fun i => ip (y i) x*y i a)

lemma flatten_power (y : ι → Vec r) (W : Matrix γ ι ℝ) (x : γ → ℝ) :
    quad ((flatten y W)ᵀ*flatten y W) x =
      tensor_size (act Wᵀ x) y y := by
  rw [power_gram,tensor_size_eq,power,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [act,flatten,Matrix.of_apply,mul_sum,sum_mul,transpose_apply]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma Frame.flatten_energy (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (W : Matrix γ ι ℝ) :
    energy ((flatten y (projectW W))ᵀ*flatten y (projectW W)) ≤ β^2*energy (W*Wᵀ) := by
  let F := flatten y (projectW W)
  let A := projectW W
  have hh := energy_monotone Fᵀ (β • (A*Aᵀ))
    (by rw [transpose_smul,transpose_mul,transpose_transpose])
  rw [transpose_transpose,energy_smul] at hh
  refine le_trans (hh ?_) (mul_le_mul_of_nonneg_left (projectW_energy W) (sq_nonneg β))
  intro x
  rw [quad_smul,quad_gram]
  unfold F
  rw [flatten_power]
  have hz : (∑ i,act Aᵀ x i)=0 := by
    simp only [act,transpose_apply]
    rw [sum_comm]
    simp only [A,← mul_sum,projectW_zero,mul_zero,sum_const_zero]
  have ht := h.compress hs (act Aᵀ x)
  rw [hz,zero_pow (by decide : 2≠0),add_zero] at ht
  exact ht

end Gerzon.SpanBounds


/-! Bounding the two contractions in the fourth moment. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι γ : Type} [Fintype ι] [Fintype γ] {d r t : ℕ}
  {q k M β N α T ℓ z : ℝ} {v : ι → Vec d}
  {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}

lemma tensor_split_first (hs : splitGram v y u) (a : ι → ℝ) (w : ι → Vec d) :
    tensor_size a y w ≤ tensor_size a v w := by
  have he : tensor_size a v w=tensor_size a y w+tensor_size a u w := by
    unfold splitGram at hs
    simp only [tensor_size,hs,add_mul,mul_add,sum_add_distrib]
  rw [he]
  exact le_add_of_nonneg_right (tensor_size_nonneg _ _ _)

lemma Packet.zero_cross (h : Packet q k M β N α T ℓ z v y u L)
    (x : Vec r) (b : Fin t) : ∑ i,ip (y i) x*u i b=0 := by
  simp only [ip,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [mul_right_comm (y _ a) (x a)]
  rw [← sum_mul,h.hcross,zero_mul]

lemma K_energy (x : Vec r) (v : ι → Vec d) (y : ι → Vec r) (u : ι → Vec t) :
    energy (K y (block v u) x)=∑ b,tensor_size (fun i => ip (y i) x*u i b) y v := by
  simp only [energy,Fintype.sum_prod_type,tensor_size_eq,K,block,Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

theorem Packet.K_bound (h : Packet q k M β N α T ℓ z v y u L) (x : Vec r) :
    energy (K y (projectW (block v u)) x) ≤ β*(∑ i,levers u i*ip (y i) x^2) := by
  refine (projected_K_energy _ _ _).trans ?_
  rw [K_energy]
  have hh (b : Fin t) :
      tensor_size (fun i => ip (y i) x*u i b) y v ≤ β*(∑ i,(ip (y i) x*u i b)^2) := by
    apply (tensor_split_first h.hs _ _).trans
    rw [h.toFrame.synthesis,h.zero_cross,zero_pow (by decide : 2≠0),add_zero]
  refine le_trans (sum_le_sum (s := univ) (fun b _ => hh b)) (le_of_eq ?_)
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [levers,show ip (u i) (u i)=(∑ b,u i b*u i b) by rfl,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  ring

lemma ip_cs (x w : Vec r) : ip x w^2 ≤ ip x x*ip w w := by
  simpa only [ip,sq] using sum_mul_sq_le_sq_mul_sq univ x w

lemma block_gram (v : ι → Vec d) (u : ι → Vec t) (i j : ι) :
    ((block v u)ᵀ*block v u) i j=ip (u i) (u j)*ip (v i) (v j) := by
  rw [mul_apply,Fintype.sum_prod_type,ip,ip,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [block,Matrix.of_apply,transpose_apply]
  ring

lemma Packet.block_bound (h : Packet q k M β N α T ℓ z v y u L) :
    energy (block v u*(block v u)ᵀ) ≤ z^2+β*(∑ i,levers u i^2) := by
  classical
  have hi (i j : ι) :
      ((block v u)ᵀ*block v u) i j ^2 ≤
      levers u i*levers u j+(if i=j then β*(levers u i)^2 else 0) := by
    rw [block_gram,mul_pow,h.toFrame.pair]
    by_cases hij : i=j
    · subst j
      simp only [if_pos rfl,if_true,levers]
      exact le_of_eq (by ring)
    rw [if_neg hij,if_neg hij,add_zero,zero_add,mul_one]
    exact ip_cs _ _
  rw [energy_gram]
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hi i j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul,
    levers,h.hzt,sq]
  exact le_rfl

lemma Packet.Py_bound (h : Packet q k M β N α T ℓ z v y u L) :
    energy (coeffMat y (levers u)) ≤ z^2+β*(∑ i,levers u i^2) := by
  rw [energy_coeff,add_comm,← h.hzt]
  exact h.toFrame.compress h.hs _

def aggregate (y : ι → Vec r) (W : Matrix γ ι ℝ) : Matrix (Fin r) (ι × γ) ℝ :=
  Matrix.of fun a p => K y W (y p.1) a p.2

lemma overall_gram (y : ι → Vec r) (W : Matrix γ ι ℝ) :
    overall y W=aggregate y W*(aggregate y W)ᵀ := by
  ext a b
  rw [overall,Matrix.of_apply,mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← K_gram,mul_apply]
  rfl

lemma K_symmetric (y : ι → Vec r) (W : Matrix γ ι ℝ) (x v : Vec r) (j : γ) :
    (∑ a,x a*K y W v a j)=(∑ a,v a*K y W x a j) := by
  have he (x v : Vec r) : (∑ a,x a*K y W v a j)=
      ∑ i,ip (y i) x*ip (y i) v*W j i := by
    simp only [K,Matrix.of_apply,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [show ip (y i) x=(∑ a,y i a*x a) by rfl,sum_mul,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [he,he]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma Packet.frame_eval (h : Packet q k M β N α T ℓ z v y u L) (x w : Vec r) :
    (∑ i,ip (y i) x*ip (y i) w)=∑ a,L a*x a*w a := by
  simp only [ip,sum_mul_sum]
  rw [sum_turn (fun i a b => (y i a*x a)*(y i b*w b))]
  refine sum_congr rfl fun a _ => ?_
  have he (a b : Fin r) : ∑ i,(y i a*x a)*(y i b*w b)=
      (if a=b then L a else 0)*x a*w b := by
    rw [← h.hL,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp only [he,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

lemma Packet.value_eval (h : Packet q k M β N α T ℓ z v y u L) (x : Vec r) :
    (∑ i,ip (y i) x^2)=value L x := by
  simp only [sq,h.frame_eval,mul_assoc,value]

lemma Packet.overall_dom (h : Packet q k M β N α T ℓ z v y u L)
    (W : Matrix γ ι ℝ) (x : Vec r) :
    quad (overall y W) x ≤ ℓ*energy (K y W x) := by
  rw [overall_gram,quad_gram,Fintype.sum_prod_type]
  simp only [aggregate,Matrix.of_apply,K_symmetric y W x]
  rw [sum_comm,energy,sum_comm (f := fun a b => K y W x a b^2),mul_sum]
  refine sum_le_sum fun b _ => ?_
  change (∑ i,ip (y i) ((K y W x).col b)^2) ≤ _
  rw [h.value_eval,value,mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.hLu a) (sq_nonneg _)

theorem Packet.overall_bound (h : Packet q k M β N α T ℓ z v y u L) :
    energy (overall y (projectW (block v u))) ≤
      (ℓ*β)^2*(z^2+β*(∑ i,levers u i^2)) := by
  let W := projectW (block v u)
  let A := coeffMat y (levers u)
  have ht : ((ℓ*β) • A)ᵀ=(ℓ*β) • A := by
    ext i j
    simp only [A,transpose_apply,Matrix.smul_apply,coeffMat,Matrix.of_apply,mul_comm]
  have hh := energy_monotone (aggregate y W) _ ht
  rw [← overall_gram,energy_smul] at hh
  refine le_trans (hh ?_) (mul_le_mul_of_nonneg_left h.Py_bound (sq_nonneg _))
  intro x
  rw [quad_smul,quad_coeff,mul_assoc]
  have hℓ := (h.toParameters.basic_ceiling h.hl).1
  exact (h.overall_dom W x).trans (mul_le_mul_of_nonneg_left (h.K_bound x) hℓ.le)

end Gerzon.SpanBounds


noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι γ : Type} [Fintype ι] [Fintype γ] {d r t : ℕ}
  {q k M β N α T ℓ z : ℝ} {v : ι → Vec d}
  {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}

lemma Packet.lever_pos (h : Packet q k M β N α T ℓ z v y u L) (i : ι) :
    0 ≤ levers u i := by unfold levers ip; exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma Packet.py_num (h : Packet q k M β N α T ℓ z v y u L) (hz : q<z) :
    z^2+β*(∑ i,levers u i^2) ≤ 17*z^2 := by
  obtain ⟨hq,_,hb,_⟩ := h.toParameters.sizes
  have hp : (∑ i,levers u i^2) ≤ 16*z/q := h.hp2
  have hs := mul_le_mul (by linarith [h.hb] : β ≤ q^2) hp
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg q)
  rw [show q^2*(16*z/q)=16*z*q by field_simp; ring] at hs
  linarith only [hs,mul_lt_mul_of_pos_right hz h.hz]

lemma Packet.fourth_num (h : Packet q k M β N α T ℓ z v y u L) (hz : q<z) :
    let W := projectW (block v u)
    (∑ i,energy (K y W (y i)*(K y W (y i))ᵀ)) ≤ N*(400*q^2*z^2) := by
  intro W
  obtain ⟨hq,_,hb,_,hN,_,hN1,_⟩ := h.toParameters.sizes
  obtain ⟨_,_,hℓ,_⟩ := h.toParameters.basic_ceiling h.hl
  have hU := h.overall_bound.trans
    (mul_le_mul_of_nonneg_left (h.py_num hz) (sq_nonneg _))
  have hV := (h.toFrame.flatten_energy h.hs (block v u)).trans
    (mul_le_mul_of_nonneg_left (h.block_bound.trans (h.py_num hz)) (sq_nonneg _))
  have hb' : β ≤ q^2 := by linarith [h.hb]
  have hb2 : β^2 ≤ q^4 := by
    linarith only [mul_le_mul hb' hb' hb.le (sq_nonneg q)]
  have hV' : β*energy ((flatten y W)ᵀ*flatten y W) ≤ 68*N*q^2*z^2 := by
    have hx := mul_le_mul_of_nonneg_left hV hb.le
    have ht := mul_le_mul hb' hb2 (sq_nonneg β) (sq_nonneg q)
    linarith only [hx,mul_le_mul_of_nonneg_right ht (sq_nonneg z),
      mul_le_mul_of_nonneg_right hN1 (show 0 ≤ q^2*z^2 by positivity)]
  have hU' : energy (overall y W)/N ≤ 272*N*q^2*z^2 := by
    rw [div_le_iff₀ hN]
    have ht := mul_le_mul hℓ (show β^2 ≤ 4*N by linarith only [hb2,hN1])
      (sq_nonneg β) (by positivity)
    linarith only [hU,mul_le_mul_of_nonneg_right ht (sq_nonneg z)]
  linarith only [h.toFrame.fourth_bound h.hs W,hU',hV',show 0 ≤ N*q^2*z^2 by positivity]

lemma Packet.j_choice (h : Packet q k M β N α T ℓ z v y u L) :
    let W := projectW (block v u)
    ∃ j,levers u j*q^4 ≤ 16*z ∧
      (q < z → energy (K y W (y j)*(K y W (y j))ᵀ) ≤ 1600*q^2*z^2) := by
  intro W
  obtain ⟨hq,_,_,_,hN,_,hN1,_⟩ := h.toParameters.sizes
  have hz := h.hz
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [h.size]
    exact hN)
  let f := fun i => if q<z then energy (K y W (y i)*(K y W (y i))ᵀ) else 0
  have hf (i : ι) : 0 ≤ f i := by
    unfold f
    split
    · exact energy_nonneg _
    · exact le_rfl
  have ht : ∑ i,f i ≤ (Fintype.card ι:ℝ)*(400*q^2*z^2) := by
    rw [h.size]
    by_cases he : q<z
    · simpa only [f,if_pos he] using h.fourth_num he
    simp only [f,if_neg he,sum_const_zero]
    positivity
  obtain ⟨j,hj,hf'⟩ := simultaneous_choice (levers u) f z (400*q^2*z^2)
    hz (by positivity) h.lever_pos hf h.hzt ht
  rw [h.size] at hj
  refine ⟨j,?_,?_⟩
  · linarith only [hj,mul_le_mul_of_nonneg_right hN1 (h.lever_pos j)]
  intro he
  simp only [f,if_pos he] at hf'
  linarith only [hf']

lemma Packet.yle (h : Packet q k M β N α T ℓ z v y u L) (i : ι) :
    ip (y i) (y i) ≤ q := by
  rw [h.toFrame.split_norm h.hs]
  exact sub_le_self _ (h.lever_pos i)

lemma Packet.yip (h : Packet q k M β N α T ℓ z v y u L) (i j : ι) (hne : i ≠ j) :
    ip (y i) (y j)^2 ≤ 4 := by
  have hq := h.toParameters.sizes.1
  have hu (a : ι) : levers u a ≤ 1 :=
    (h.hp a).trans ((div_le_one hq).mpr (by linarith [h.lower]))
  have hz : ip (u i) (u j)^2 ≤ 1 := by
    have hh := mul_le_mul (hu i) (hu j) (h.lever_pos j) zero_le_one
    rw [one_mul] at hh
    exact (ip_cs _ _).trans hh
  have hv := h.angle i j hne
  rw [h.hs] at hv
  nlinarith only [hz,hv,sq_nonneg (ip (y i) (y j)+2*ip (u i) (u j))]

theorem Packet.j_K (h : Packet q k M β N α T ℓ z v y u L) (j : ι)
    (hj : levers u j*q^4 ≤ 16*z) :
    energy (K y (projectW (block v u)) (y j)) ≤ 5*q^2*z := by
  classical
  obtain ⟨hq,_,hb,_⟩ := h.toParameters.sizes
  have hq2 : 16 ≤ q^2 := by nlinarith [h.lower]
  have hi (i : ι) : levers u i*ip (y i) (y j)^2 ≤
      4*levers u i + (if i=j then q^2*levers u j else 0) := by
    by_cases hij : i=j
    · subst i
      rw [if_pos rfl,mul_comm]
      have hh := (sq_le_sq₀ (show 0 ≤ ip (y j) (y j) from
        sum_nonneg fun _ _ => mul_self_nonneg _) hq.le).mpr (h.yle j)
      linarith only [mul_le_mul_of_nonneg_right hh (h.lever_pos j),h.lever_pos j]
    rw [if_neg hij,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.yip i j hij) (h.lever_pos i)
  have hu := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_univ _)] at hu
  have hz : q^2*levers u j ≤ z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [hj,mul_le_mul_of_nonneg_right hq2 h.hz.le]
  have ht : ∑ i,levers u i=z := h.hzt
  rw [ht] at hu
  refine (h.K_bound _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu hb.le,mul_le_mul_of_nonneg_left hz hb.le,
    mul_le_mul_of_nonneg_right (by linarith [h.hb] : β≤q^2) h.hz.le]

end Gerzon.SpanBounds


/-! Apply both the ordinary and fourth-moment bounds at the same index. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι γ : Type} [Fintype ι] [Fintype γ] {d r t n : ℕ}
  {q k M β N α T ℓ z : ℝ} {v : ι → Vec d}
  {y : ι → Vec r} {u : ι → Vec t} {L : Fin r → ℝ}

lemma Packet.loss (h : Packet q k M β N α T ℓ z v y u L) (a : ι → ℝ) :
    2*Gerzon.SpanBounds.loss q y u a ≤ β*(∑ i,a i^2) := by
  have hy : orthRows y := by
    intro i j hij
    rw [h.hL,if_neg hij]
  apply h.toFrame.small_loss h.hs hy h.hu h.hl h.hz.le h.hz' h.hp2 _ a
  intro p
  have hu' : (∑ i,u i p.1*u i p.1) ≤ z := by
    rw [← h.hzt]
    simp only [ip]
    exact sum_le_sum fun i _ => single_le_sum (f := fun a => u i a*u i a)
      (fun _ _ => mul_self_nonneg _) (mem_univ _)
  unfold products avg
  rw [h.hL,if_pos rfl,div_mul_eq_mul_div]
  have hN := h.toParameters.sizes.2.2.2.2.1
  exact (div_le_div_iff_of_pos_right hN).mpr (mul_le_mul hu' (h.hLu _) (h.hL0 _) h.hz.le)

lemma Packet.dimension (h : Packet q k M β N α T ℓ z v y u L) :
    q^2=(r:ℝ)+2 := by linarith only [h.hm',h.hm]

lemma tests_energy (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) :
    energy (W*Wᵀ)=(n:ℝ) := by
  rw [energy_gram,hw,energy_trace,transpose_one,Matrix.one_mul,trace_one,Fintype.card_fin]

lemma tests_card (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) : n ≤ r := by
  have hh := rank_mul_le_right Wᵀ W
  rw [hw,rank_one,Fintype.card_fin] at hh
  exact hh.trans (by simpa using rank_le_card_height W)

lemma tests_normal (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) (i : Fin n) :
    ip (W.col i) (W.col i)=1 := by
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) hw
  simpa only [mul_apply,transpose_apply,one_apply_eq,ip,Matrix.col] using hh

lemma K_power (W : Matrix γ ι ℝ) (y : ι → Vec r) (V w : Vec r) :
    power W (evals y V w)=quad (K y W V*(K y W V)ᵀ) w := by
  rw [quad_gram]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  simp only [act,evals,ip,K,Matrix.of_apply,mul_sum,sum_mul]
  -- Exchange the row contraction with the column sum.
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma tests_K (y : ι → Vec r) (V : Vec r)
    (A : Matrix γ ι ℝ) (W : Matrix (Fin r) (Fin n) ℝ) (hw : Wᵀ*W=1) :
    let X := K y A V
    let E := ∑ l,power A (evals y V (W.col l))
    E ≤ energy X ∧ E ≤ Real.sqrt n*Real.sqrt (energy (X*Xᵀ)) := by
  intro X E
  have ht : E=((X*Xᵀ)*(W*Wᵀ)).trace := by
    rw [trace_quad]
    exact sum_congr rfl fun j _ => K_power A y V _
  rw [ht]
  constructor
  · rw [← energy_transpose X]
    refine le_trans (le_of_eq ?_) (energy_compress Xᵀ W hw)
    rw [energy_trace,transpose_mul,transpose_transpose,
      Matrix.mul_assoc X Xᵀ,← Matrix.mul_assoc Xᵀ W Wᵀ,trace_mul_comm X,Matrix.mul_assoc (Xᵀ*W)]
  rw [trace_mul_comm]
  have hc := trace_cauchy (W*Wᵀ) (X*Xᵀ)
  rw [tests_energy W hw] at hc
  exact hc

theorem Packet.local_tests (h : Packet q k M β N α T ℓ z v y u L)
    (j : ι) (W : Matrix (Fin r) (Fin n) ℝ)
    (ht : Tests y (levers u) (corr (block v u)) (y j) W) :
    (∑ l,test β y (y j) (W.col l)) ≤
      4*(∑ l,power (projectW (block v u)) (evals y (y j) (W.col l)))/β^2 := by
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro l _
  obtain ⟨a,hrep,ha,hc,hW⟩ := ht.rep l
  rw [projectW_eq _ _ hW,power_block]
  exact h.toFrame.local_test h.hs h.dimension _ _ a hrep ha hc h.loss

end Gerzon.SpanBounds


/-! From an excessive rank to a positive tail, with the exact trace
relations needed by the compression argument. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {q k M β N α T ℓ : ℝ} {v : ι → Vec d}

def slice (v : ι → Vec d) (I : Finset ι) (a : Fin I.card) :=
  eig v (enumerateFin I a).val

lemma slice_rows (v : ι → Vec d) (I : Finset ι) (a b : Fin I.card) :
    (∑ i,part v I i a*part v I i b)=if a=b then slice v I a else 0 := by
  by_cases hab : a=b
  · subst b
    rw [if_pos rfl]
    unfold part slice
    rw [orth_components,if_pos rfl]
  rw [if_neg hab]
  exact part_orth v I a b hab

lemma slice_value (v : ι → Vec d) (I : Finset ι) (i : ι) :
    value (slice v I) (part v I i)=∑ a ∈ I,eig v a*component v i a^2 :=
  sum_enum I (fun a => eig v a*component v i a^2)

lemma slice_squares (v : ι → Vec d) (I : Finset ι) (i : ι) :
    (∑ j,ip (part v I i) (part v I j)^2)=value (slice v I) (part v I i) := by
  let y := part v I
  change (∑ j,ip (y i) (y j)^2)=value (slice v I) (y i)
  simp only [ip,sq,sum_mul_sum]
  rw [sum_turn (fun j a b => y i a*y j a*(y i b*y j b))]
  have he (a b : Fin I.card) :
      (∑ j,y i a*y j a*(y i b*y j b))=
        (if a=b then slice v I a else 0)*y i a*y i b := by
    rw [← slice_rows,sum_mul,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold y
    ring
  simp only [he,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,value,sq]
  simp only [mul_assoc]

lemma strict_tail (v : ι → Vec d) {I J : Finset ι}
    (hrk : I.card < (columns v).rank) (hu : I ∪ J=univ) :
    0 < ∑ a ∈ J,eig v a := by
  have hc : (univ.filter (fun i => eig v i ≠ 0)).card = (columns v).rank := by
    rw [← rank_transpose_mul_self (columns v)]
    change _=(G v).rank
    rw [(gpsd v).1.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  apply sum_pos'
  · exact fun a _ => (gpsd v).eigenvalues_nonneg _
  by_contra! hbad
  have hsub : univ.filter (fun i => eig v i ≠ 0) ⊆ I := by
    intro a ha
    have hh : a ∈ I ∪ J := by rw [hu]; exact mem_univ _
    rcases mem_union.mp hh with hi | hj
    · exact hi
    exact False.elim ((mem_filter.mp ha).2
      (le_antisymm (hbad a hj) ((gpsd v).eigenvalues_nonneg _)))
  exact (not_le_of_gt hrk) (hc.symm.trans_le (card_le_card hsub))

lemma Frame.cost_moment (h : Frame q k M β N α T v)
    (I J : Finset ι) (hcard : (I.card:ℝ)=M) (hd : Disjoint I J) (hu : I ∪ J=univ) :
    (∑ a ∈ I,(α-eig v a)^2) ≤ β*k+k^2+2*α*(∑ a ∈ J,eig v a) := by
  obtain ⟨hs,ht⟩ := h.sums
  rw [← hu,sum_union hd] at hs ht
  have he : M*α^2-2*α*(q*N)+N*T=β*k+k^2 := by
    rw [h.hB,h.hn,h.ha,h.hm,h.hb]
    ring
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    hcard,← mul_sum]
  have hn : 0 ≤ ∑ a ∈ J,eig v a^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ht,he,hn,congrArg (fun t => 2*α*t) hs]

theorem Frame.packet_of_large (h : Frame q k M β N α T v)
    (hrk : ((columns v).rank:ℝ) ≤ 2*q^2)
    (hr : (10:ℝ)^30*q ≤ M-k) (m : ℕ) (hm : (m:ℝ)=M)
    (hbad : m < (columns v).rank) :
    ∃ (r t : ℕ) (ℓ z : ℝ) (y : ι → Vec r) (u : ι → Vec t) (L : Fin r → ℝ),
      Packet q k M β N α T ℓ z v y u L := by
  let ℓ := α+α*β*k/(N*T)
  obtain ⟨hq,_,_,_,_,_,_,_,_,_,hal,_⟩ := h.toParameters.sizes
  have hR : (64*50000)^2 ≤ M-k := by linarith only [hr,h.lower]
  obtain ⟨I,J,hI,hd,hu,_,s,hs,_,hsr,hdef,hz,h2z,hp,hp2⟩ :=
    h.split_scale hrk hR m hm (show ℓ=_ by rfl)
  let z := ∑ a ∈ J,eig v a
  have hcard : (I.card:ℝ)=M := by rw [hI,hm]
  have hlarge : I.card < (columns v).rank := hI.trans_lt hbad
  have hz0 : 0 < z := strict_tail v hlarge hu
  have hs1 : s ≤ 1/131072 := by
    have hl : (131072*50000)^2 ≤ M-k := by linarith only [hr,h.lower]
    apply (sq_le_sq₀ hs (by norm_num : (0:ℝ) ≤ 1/131072)).mp
    linarith only [hsr,mul_le_mul_of_nonneg_right hl (sq_nonneg s)]
  obtain ⟨hℓ,hℓ3,_⟩ := h.toParameters.basic_ceiling (show ℓ=_ by rfl)
  have hz' : 4096*z ≤ ℓ := by
    change z ≤ 32*s*ℓ at hz
    have ht : 4096*(32*s) ≤ 1 := by linarith only [hs1]
    calc
      4096*z ≤ 4096*(32*s*ℓ) := mul_le_mul_of_nonneg_left hz (by norm_num)
      _ = (4096*(32*s))*ℓ := by ring
      _ ≤ ℓ := mul_le_of_le_one_left hℓ.le ht
  have hza : z ≤ α := by linarith only [hz',hℓ3,hal,hz0]
  have hL (a : Fin I.card) : slice v I a ≤ ℓ := h.frame_upper hrk _
  refine ⟨I.card,J.card,ℓ,z,part v I,part v J,slice v I,h,hcard,hr,part_split v I J hd hu,
    slice_rows v I,fun a => (gpsd v).eigenvalues_nonneg _,hL,?_,part_orth v J,?_,rfl,
    hz0,hza,part_sum v J,hz',hp,hp2,?_⟩
  · intro a b
    have hne : (enumerateFin I a).val ≠ (enumerateFin J b).val := by
      intro he
      exact disjoint_left.mp hd (enumerateFin I a).property
        (he.symm ▸ (enumerateFin J b).property)
    unfold part
    rw [orth_components,if_neg hne]
  · intro i
    rw [slice_squares,slice_value,slice_value,← sum_union hd,hu,h.weighted_norm]
  · intro a
    have ha := (enumerateFin I a).property
    have hf : (α-slice v I a)^2 ≤ β*k+k^2+2*α*z :=
      le_trans (single_le_sum (f := fun i => (α-eig v i)^2) (fun _ _ => sq_nonneg _) ha)
        (h.cost_moment I J hcard hd hu)
    exact h.toParameters.cost_upper rfl hr hz0 hs hsr (hL a)
      (hdef (enumerateFin I a).val ha) hf

end Gerzon.SpanBounds
