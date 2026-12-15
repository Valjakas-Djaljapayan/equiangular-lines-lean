import Packet

/-! §8. A trace estimate for the mixed matrix on the nullspace of a
compression. This replaces counting the two exceptional eigenspaces. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix
variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]

def energy (A : Matrix α ι ℝ) : ℝ := ∑ i, ∑ j,A i j ^ 2

lemma energy_nonneg (A : Matrix α ι ℝ) : 0 ≤ energy A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma energy_trace (A : Matrix α ι ℝ) : energy A = (A*Aᵀ).trace := by
  simp only [energy,Matrix.trace,diag_apply,mul_apply,transpose_apply,sq]

lemma trace_cauchy (A B : Matrix α α ℝ) :
    (A*B).trace ≤ Real.sqrt (energy A)*Real.sqrt (energy B) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ
    (fun p : α × α => A p.1 p.2) (fun p : α × α => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at hc
  rw [sum_comm (f := fun i j => B j i ^2)] at hc
  change (A*B).trace^2 ≤ energy A*energy B at hc
  have hs : (A*B).trace^2 ≤ (Real.sqrt (energy A)*Real.sqrt (energy B))^2 := by
    rw [mul_pow,Real.sq_sqrt (energy_nonneg A),Real.sq_sqrt (energy_nonneg B)]
    exact hc
  have hd := sq_le_sq.mp hs
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (energy A)*Real.sqrt (energy B))] at hd
  exact (le_abs_self _).trans hd

lemma split_energy [DecidableEq κ] (C : Matrix α ι ℝ) (V : Matrix ι κ ℝ)
    (hv : Vᵀ*V=1) :
    C*Cᵀ=(C*V)*(C*V)ᵀ+(C-C*V*Vᵀ)*(C-C*V*Vᵀ)ᵀ := by
  let A := C*V
  let D := C-A*Vᵀ
  have hd : D*V=0 := by
    unfold D
    rw [Matrix.sub_mul,Matrix.mul_assoc A,hv,Matrix.mul_one]
    exact sub_self A
  have he : D*Dᵀ=D*Cᵀ := by
    conv_lhs => arg 2; unfold D
    rw [transpose_sub,transpose_mul,transpose_transpose,Matrix.mul_sub,
      ← Matrix.mul_assoc,hd,Matrix.zero_mul,sub_zero]
  change C*Cᵀ=A*Aᵀ+D*Dᵀ
  rw [he]
  unfold D
  rw [Matrix.sub_mul,Matrix.mul_assoc A Vᵀ]
  have ha : Vᵀ*Cᵀ=Aᵀ := (transpose_mul C V).symm
  rw [ha,add_comm,sub_add_cancel]

lemma energy_compress [DecidableEq κ] (C : Matrix α ι ℝ) (V : Matrix ι κ ℝ)
    (hv : Vᵀ*V=1) : energy (C*V) ≤ energy C := by
  rw [energy_trace,energy_trace,split_energy C V hv,trace_add]
  exact le_add_of_nonneg_right (by rw [← energy_trace]; exact energy_nonneg _)

lemma trace_product_nonneg (A : Matrix α κ ℝ) (D : Matrix α ι ℝ) :
    0 ≤ ((A*Aᵀ)*(D*Dᵀ)).trace := by
  rw [← Matrix.mul_assoc,trace_mul_cycle _ D Dᵀ,← Matrix.mul_assoc Dᵀ A Aᵀ, Matrix.mul_assoc (Dᵀ*A) Aᵀ D]
  have he : Dᵀ*A=(Aᵀ*D)ᵀ := by rw [transpose_mul,transpose_transpose]
  rw [he,trace_mul_comm,← energy_trace]
  exact energy_nonneg _

lemma mixed_scalar {a e r t m : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hm : 0 ≤ m)
    (h1 : t^2 ≤ r*a) (h2 : a ≤ m*t+Real.sqrt a*Real.sqrt e) :
    t ≤ r*m+Real.sqrt r*Real.sqrt e := by
  have h3 : t ≤ Real.sqrt r*Real.sqrt a := by
    apply (sq_le_sq₀ ht (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hr,Real.sq_sqrt ha]
    exact h1
  have hh : Real.sqrt a ≤ m*Real.sqrt r + Real.sqrt e := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h,Real.sqrt_zero]; positivity
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
    linarith only [h2,mul_le_mul_of_nonneg_left h3 hm,Real.sq_sqrt ha]
  have h4 := h3.trans (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  linarith only [h4,congrArg (fun u : ℝ => u*m) (Real.sq_sqrt hr)]

theorem mixed_trace [DecidableEq α] [DecidableEq κ] (C : Matrix α ι ℝ)
    (V : Matrix ι κ ℝ) (hv : Vᵀ*V=1)
    (d : α → ℝ) {m : ℝ} (hm : 0 ≤ m) (hd : ∀ i,d i ≤ m) :
    energy (C*V) ≤ (Fintype.card κ:ℝ)*m+
      Real.sqrt (Fintype.card κ)*Real.sqrt (energy (C*Cᵀ-diagonal d)) := by
  let X := C*V
  let W := X*Xᵀ
  let D := C-C*V*Vᵀ
  have hs : Wᵀ=W := by unfold W; rw [transpose_mul,transpose_transpose]
  have hherm : W.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,hs]
  have hww : energy W = (W*W).trace := by rw [energy_trace,hs]
  have hw : W.trace = energy X := (energy_trace X).symm
  have htr : (energy X)^2 ≤ (Fintype.card κ:ℝ)*energy W := by
    have hr : W.rank ≤ Fintype.card κ :=
      le_trans (rank_mul_le_left X Xᵀ) (rank_le_card_width X)
    have h := trace_rank W hherm
    rw [← hww,hw] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (energy_nonneg W))
  have hdiag : (W*diagonal d).trace ≤ m*energy X := by
    rw [← hw,Matrix.trace,Matrix.trace,mul_sum]
    apply sum_le_sum
    intro i _
    have hpos : 0 ≤ W i i := by
      unfold W
      rw [mul_apply]
      exact sum_nonneg fun j _ => mul_self_nonneg _
    rw [diag_apply,diag_apply,mul_diagonal,mul_comm]
    exact mul_le_mul_of_nonneg_right (hd i) hpos
  have hbd : energy W ≤ m*energy X+Real.sqrt (energy W)*Real.sqrt (energy (C*Cᵀ-diagonal d)) := by
    have hh := trace_cauchy W (C*Cᵀ-diagonal d)
    rw [Matrix.mul_sub,trace_sub] at hh
    have he : C*Cᵀ=W+D*Dᵀ := split_energy C V hv
    have hc : (W*(C*Cᵀ)).trace=(W*W).trace+(W*(D*Dᵀ)).trace := by
      rw [he,Matrix.mul_add,trace_add]
    have hn : 0 ≤ (W*(D*Dᵀ)).trace := trace_product_nonneg X D
    linarith only [hh,hdiag,hc,hn,hww]
  exact mixed_scalar (energy_nonneg W) (energy_nonneg _) (Nat.cast_nonneg _)
    (energy_nonneg X) hm htr hbd
end Gerzon.SpanBounds

noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d r t : ℕ}
  {q k M β N α T : ℝ} {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}

def block (y : ι → Vec r) (u : ι → Vec t) : Matrix (Fin t × Fin r) ι ℝ :=
  Matrix.of (fun w i => u i w.1 * y i w.2)

lemma block_energy (y : ι → Vec r) (u : ι → Vec t) (V : Matrix ι κ ℝ) :
    energy (block y u*V)=∑ j,tensor_size (fun i => V i j) y u := by
  unfold energy
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [tensor_size_eq,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
  rw [mul_apply]
  apply congrArg (fun x : ℝ => x^2)
  refine sum_congr rfl fun i _ => ?_
  simp only [block,Matrix.of_apply]
  ring

lemma tail_energy (u : ι → Vec t) :
    energy (block u u)=∑ i,ip (u i) (u i)^2 := by
  unfold energy
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,ip,sq,sum_mul_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
  simp only [block,Matrix.of_apply]
  ring

lemma tensor_zero {a : ι → ℝ} (he : ∑ i,a i • P (y i)=0) : tensor_size a y y = 0 := by
  rw [tensor_size_eq]
  apply sum_eq_zero
  intro h _
  apply sum_eq_zero
  intro l _
  have hh : ∑ i,a i*(y i h*y i l)=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entryP,Pi.zero_apply]
      using congrFun he s(h,l)
  rw [hh]
  norm_num

lemma Frame.kernel_estimate [DecidableEq κ] (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (V : Matrix ι κ ℝ) (hv : Vᵀ*V=1)
    (he : ∀ j, ∑ i,V i j • P (y i)=0) :
    (Fintype.card κ:ℝ)*β ≤ 2*energy (block y u*V)+∑ i,ip (u i) (u i)^2 := by
  have hh (j : κ) : β ≤ 2*tensor_size (fun i => V i j) y u +
      tensor_size (fun i => V i j) u u := by
    let a := fun i => V i j
    have hu : ∑ i,a i^2=1 := by
      have he' := congrArg (fun A : Matrix κ κ ℝ => A j j) hv
      simpa only [mul_apply,transpose_apply,one_apply_eq,a,sq] using he'
    have hc : tensor_size a v v =
        tensor_size a y y + 2*tensor_size a y u + tensor_size a u u := by
      simp only [tensor_size,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [hs]
      ring
    rw [h.synthesis,hu,mul_one,tensor_zero (he j),zero_add] at hc
    exact (le_add_of_nonneg_right (sq_nonneg (∑ i,a i))).trans hc.le
  have ha := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,
      ← block_energy,← block_energy] at ha
  have hb := energy_compress (block u u) V hv
  rw [tail_energy] at hb
  linarith only [ha,hb]

def orthRows (y : ι → Vec r) : Prop :=
  ∀ a b, a ≠ b → (∑ i,y i a*y i b)=0

def products (N : ℝ) (y : ι → Vec r) (u : ι → Vec t) (p : Fin t × Fin r) :=
  avg N (fun i => u i p.1*u i p.1) * (∑ i,y i p.2*y i p.2)

lemma Frame.energy_bound (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (hy : orthRows y) (hu : orthRows u) :
    energy (block y u*(block y u)ᵀ-diagonal (products N y u)) ≤
      β*(∑ i,ip (u i) (u i)^2) := by
  have he (l j : Fin t) (a b : Fin r) :
      diagonal (products N y u) (l,a) (j,b) =
      avg N (fun i => u i l*u i j)*(∑ i,y i a*y i b) := by
    by_cases hl : l=j
    · subst j
      by_cases ha : a=b
      · subst b
        rw [diagonal_apply_eq]
        rfl
      · rw [diagonal_apply_ne _ (by simp [ha] : (l,a) ≠ (l,b)),hy a b ha,mul_zero]
    · rw [diagonal_apply_ne _ (by simp [hl] : (l,a) ≠ (j,b)),avg,hu l j hl,
        zero_div,zero_mul]
  apply le_trans _ (h.mixed hs)
  apply le_of_eq
  unfold energy
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sub_apply,he,mul_apply]
  simp only [transpose_apply,block,Matrix.of_apply]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

theorem Frame.subspace_trace [DecidableEq κ] (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (hy : orthRows y) (hu : orthRows u)
    (V : Matrix ι κ ℝ) (hv : Vᵀ*V=1)
    (he : ∀ j, ∑ i,V i j • P (y i)=0)
    {m : ℝ} (hm : 0 ≤ m) (hd : ∀ p,products N y u p ≤ m) :
    let p2 := ∑ i,ip (u i) (u i)^2
    (Fintype.card κ:ℝ)*(β-2*m) ≤
      2*Real.sqrt (Fintype.card κ)*Real.sqrt (β*p2)+p2 := by
  intro p2
  have h1 := h.kernel_estimate hs V hv he
  have h2 := mixed_trace (block y u) V hv (products N y u) hm hd
  have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.energy_bound hs hy hu))
    (Real.sqrt_nonneg (Fintype.card κ))
  unfold p2
  linarith only [h1,h2,h3]

end Gerzon.SpanBounds

noncomputable section
namespace Gerzon.SpanBounds
open Matrix Finset Gerzon.Geometry Module
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] {d r t : ℕ}
  {q k M β N α T : ℝ} {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}

def projectors (y : ι → Vec r) : EuclideanSpace ℝ ι →ₗ[ℝ] Symm r where
  toFun a := ∑ i,a i • P (y i)
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' c a := by simp [smul_sum,MulAction.mul_smul]

lemma matrix_orthonormal {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (e : OrthonormalBasis (Fin n) ℝ K) :
    let V : Matrix ι (Fin n) ℝ := Matrix.of (fun i j => (e j).val i)
    Vᵀ*V=1 := by
  intro V
  ext i j
  have hh := orthonormal_iff_ite.mp e.orthonormal j i
  change ⟪(e j).val,(e i).val⟫ = (if j=i then 1 else 0) at hh
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
  simp only [Pi.star_apply,star_trivial,dotProduct] at hh
  rw [mul_apply,one_apply]
  by_cases he : i=j
  · subst i
    rw [if_pos rfl]
    rw [if_pos rfl] at hh
    exact hh
  · rw [if_neg he]
    rw [if_neg (Ne.symm he)] at hh
    exact hh

/-- Nullity bound and an orthonormal matrix of null vectors. -/
theorem null_columns (y : ι → Vec r) :
    ∃ n : ℕ, Fintype.card ι ≤ (r+1).choose 2+n ∧
      ∃ V : Matrix ι (Fin n) ℝ, Vᵀ*V=1 ∧ ∀ j, ∑ i,V i j • P (y i)=0 := by
  let L := projectors y
  let K := LinearMap.ker L
  let n := finrank ℝ K
  have hd := L.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace] at hd
  have hl := (LinearMap.range L).finrank_le
  simp only [Symm,finrank_fintype_fun_eq_card,Sym2.card,Fintype.card_fin] at hl
  let e := stdOrthonormalBasis ℝ K
  let V : Matrix ι (Fin n) ℝ := Matrix.of (fun i j => (e j).val i)
  exact ⟨n,hd.ge.trans (Nat.add_le_add_right hl _),V,matrix_orthonormal K e,fun j => (e j).property⟩

theorem Frame.locate [DecidableEq ι] (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (hy : orthRows y) (hu : orthRows u)
    {m : ℝ} (hm : 0 ≤ m) (hd : ∀ p,products N y u p ≤ m) :
    let p2 := ∑ i,ip (u i) (u i)^2
    ∃ n : ℕ, Fintype.card ι ≤ (r+1).choose 2+n ∧
      (n:ℝ)*(β-2*m) ≤ 2*Real.sqrt n*Real.sqrt (β*p2)+p2 := by
  intro p2
  obtain ⟨n,hn,V,hv,he⟩ := null_columns y
  refine ⟨n,hn,?_⟩
  simpa only [Fintype.card_fin] using h.subspace_trace hs hy hu V hv he hm hd

end Gerzon.SpanBounds


/-! The coordinates of an actual spectral split, obtained directly from
the Gram eigensystem. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {q k M β N α T ℓ : ℝ} {v : ι → Vec d}

def component (v : ι → Vec d) (i j : ι) : ℝ :=
  (unit v : Matrix ι ι ℝ) i j * Real.sqrt (eig v j)

lemma spectral_components (v : ι → Vec d) (i j : ι) :
    ip (v i) (v j) = ∑ a,component v i a*component v j a := by
  change G v i j=_
  rw [spectral_G,spectral,mul_apply]
  apply sum_congr rfl
  intro a _
  simp only [mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,star_trivial,component]
  have hh := Real.sq_sqrt (show 0 ≤ eig v a from (gpsd v).eigenvalues_nonneg a)
  change Real.sqrt (eig v a)^2 = eig v a at hh
  rw [show (unit v : Matrix ι ι ℝ) i a * Real.sqrt (eig v a) *
        ((unit v : Matrix ι ι ℝ) j a * Real.sqrt (eig v a)) =
        (unit v : Matrix ι ι ℝ) i a * (unit v : Matrix ι ι ℝ) j a *
        Real.sqrt (eig v a)^2 by ring,hh]
  ring

lemma orth_components (v : ι → Vec d) (a b : ι) :
    (∑ i,component v i a*component v i b)=if a=b then eig v a else 0 := by
  let U := (unit v : Matrix ι ι ℝ)
  have he : star U*U=1 := unitary.coe_star_mul_self (unit v)
  have hh := congrArg (fun A : Matrix ι ι ℝ => A a b) he
  simp only [mul_apply,one_apply,star_eq_conjTranspose,conjTranspose_apply,star_trivial] at hh
  calc
    _ = (∑ i,U i a*U i b)*(Real.sqrt (eig v a)*Real.sqrt (eig v b)) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold component U
      ring
    _ = _ := by
      rw [hh]
      by_cases h : a=b
      · subst b
        rw [if_pos rfl,if_pos rfl,one_mul,← sq,Real.sq_sqrt (show 0 ≤ eig v a from (gpsd v).eigenvalues_nonneg a)]
      · simp only [if_neg h,zero_mul]

lemma Frame.weighted_norm (h : Frame q k M β N α T v) (i : ι) :
    (∑ a,eig v a*component v i a^2) = T := by
  have hg := h.square_diag i
  rw [spectral_G,spectral_mul,spectral,mul_apply] at hg
  refine Eq.trans ?_ hg
  apply sum_congr rfl
  intro a _
  simp only [component,mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,star_trivial]
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ eig v a from (gpsd v).eigenvalues_nonneg a)]
  ring

lemma Frame.shortfall (h : Frame q k M β N α T v) (i : ι) (J : Finset ι)
    (hl : ∀ a,eig v a ≤ ℓ) :
    ∑ a ∈ J,(ℓ-eig v a)*component v i a^2 ≤ q*ℓ-T := by
  have hh : ∑ a,component v i a^2=q := by
    simp only [sq,← spectral_components,h.norm]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun a _ _ => mul_nonneg (sub_nonneg.mpr (hl a)) (sq_nonneg _))) ?_
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hh,h.weighted_norm]
  rw [mul_comm]

def enumerateFin (I : Finset ι) : Fin I.card ≃ I :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm

def part (v : ι → Vec d) (I : Finset ι) (i : ι) : Vec I.card :=
  fun j => component v i (enumerateFin I j).val

lemma sum_enum (I : Finset ι) (f : ι → ℝ) :
    (∑ j,f (enumerateFin I j).val) = ∑ a ∈ I,f a := by
  rw [← sum_attach I]
  exact Fintype.sum_equiv (enumerateFin I) _ _ (fun _ => rfl)

lemma part_ip (v : ι → Vec d) (I : Finset ι) (i j : ι) :
    ip (part v I i) (part v I j) = ∑ a ∈ I,component v i a*component v j a :=
  sum_enum I (fun a => component v i a*component v j a)

lemma part_split (v : ι → Vec d) (I J : Finset ι)
    (hd : Disjoint I J) (hu : I ∪ J=univ) : splitGram v (part v I) (part v J) := by
  intro i j
  rw [part_ip,part_ip,← sum_union hd,hu,spectral_components]

lemma part_orth (v : ι → Vec d) (I : Finset ι) : orthRows (part v I) := by
  intro a b hab
  have hn : (enumerateFin I a).val ≠ (enumerateFin I b).val :=
    fun he => hab ((enumerateFin I).injective (Subtype.ext he))
  unfold part
  rw [orth_components,if_neg hn]

lemma part_sum (v : ι → Vec d) (I : Finset ι) :
    (∑ i,ip (part v I i) (part v I i))=∑ a ∈ I,eig v a := by
  simp_rw [part_ip]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (orth_components v a a).trans (if_pos rfl)

lemma Frame.prod_upper (h : Frame q k M β N α T v)
    (I J : Finset ι) (hl : ∀ a,eig v a ≤ ℓ)
    {b : ℝ} (hb : 0 ≤ b) (hJ : ∀ a ∈ J,eig v a ≤ b) (p : Fin J.card × Fin I.card) :
    products N (part v I) (part v J) p ≤ b*ℓ/N := by
  obtain ⟨_,_,_,_,hN,_⟩ := h.toParameters.sizes
  unfold products avg part
  rw [orth_components,if_pos rfl,orth_components,if_pos rfl,div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right hN).mpr (mul_le_mul
    (hJ _ (enumerateFin J p.1).property) (hl _) ((gpsd v).eigenvalues_nonneg _) hb)

lemma ordered_head (f : ι → ℝ) (n : ℕ) (hn : n ≤ Fintype.card ι) :
    ∃ I J : Finset ι,I.card=n ∧ Disjoint I J ∧ I ∪ J=univ ∧
      ∀ i ∈ I,∀ j ∈ J,f j ≤ f i := by
  induction n with
  | zero => exact ⟨∅,univ,by simp⟩
  | succ n ih =>
    obtain ⟨I,J,hI,hd,hu,ho⟩ := ih (by omega)
    have hc := card_union_of_disjoint hd
    rw [hu,card_univ] at hc
    obtain ⟨j,hj,hmax⟩ := exists_max_image J f (card_pos.mp (by omega))
    have hj' : j ∉ I := fun hi => disjoint_left.mp hd hi hj
    refine ⟨insert j I,J.erase j,by rw [card_insert_of_not_mem hj',hI],?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp ha with rfl | ha
      · exact (mem_erase.mp hb).1 rfl
      exact disjoint_left.mp hd ha (mem_erase.mp hb).2
    · apply eq_univ_of_forall
      intro a
      by_cases ha : a=j
      · exact mem_union_left _ (mem_insert.mpr (.inl ha))
      have ha' : a ∈ I ∪ J := by rw [hu]; exact mem_univ _
      rcases mem_union.mp ha' with h | h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · exact mem_union_right _ (mem_erase.mpr ⟨ha,h⟩)
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha
      · exact hmax b (mem_erase.mp hb).2
      exact ho a ha b (mem_erase.mp hb).2

end Gerzon.SpanBounds


/-! A weighted argument for the fourth powers of the projected lengths.
The weighting by the eigenvalue avoids a second split at ℓ/2. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] {d : ℕ}
  {q k M β N α T ℓ : ℝ} {v : ι → Vec d}

lemma Parameters.basic_ceiling (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T)) :
    0 < ℓ ∧ ℓ ≤ q^3 ∧ ℓ^2 ≤ 4*q^2*N ∧ ℓ^2 ≤ α^2+16*q^2 := by
  obtain ⟨hq,_,_,ha,hN,_,hN1,_,_,_,_,hau,_⟩ := h.sizes
  obtain ⟨hl0,hl1,_,_⟩ := h.ceiling hl
  have hp := ha.trans_le hl0
  have hq2 : 16 ≤ q^2 := by nlinarith [h.lower]
  have hq3 : q ≤ q^3/2 := by linarith only [mul_le_mul_of_nonneg_right hq2 hq.le,hq]
  have hh : 8/q ≤ q := (div_le_iff₀ hq).mpr (by nlinarith only [hq2])
  have hl2 : ℓ ≤ q^3 := by linarith only [hh,hq3,hau,hl1]
  have hl3 : ℓ^2 ≤ 4*q^2*N := by
    have ht := (sq_le_sq₀ hp.le (show 0 ≤ q^3 by positivity)).mpr hl2
    linarith only [ht,mul_le_mul_of_nonneg_right hN1 (sq_nonneg q)]
  refine ⟨hp,hl2,hl3,?_⟩
  have hb : (ℓ-α)*q ≤ 8 := (le_div_iff₀ hq).mp (by linarith only [hl1])
  apply le_of_mul_le_mul_right _ hq
  linarith only [mul_le_mul hb (by linarith only [hl2,hau,hq3,hq] : ℓ+α ≤ 2*q^3)
    (by positivity) (by norm_num)]

lemma Parameters.variance_limit (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T)) {p₂ z e D : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 33*ℓ) (hp : 0 ≤ p₂)
    (he : 0 ≤ e) (he' : e ≤ ℓ*z)
    (hcs : D^2 ≤ e*(β*p₂))
    (hi : ℓ*p₂ ≤ (q*ℓ-T)*z + D + (z/N)*e) :
    p₂ ≤ 10000*q^2 := by
  obtain ⟨hq,_,hb,_,hN,_⟩ := h.sizes
  obtain ⟨hℓ,_,hℓ2,_⟩ := h.basic_ceiling hl
  have hshort : q*ℓ-T ≤ 2*q^2 := by
    have hq2 : 8 ≤ q^2 := by nlinarith [h.lower]
    linarith only [h.ceiling hl |>.2.2.2,hq2]
  have he2 : e ≤ 33*ℓ^2 := by linarith only [he',mul_le_mul_of_nonneg_left hz' hℓ.le]
  have hD : D ≤ ℓ*(p₂+33*β)/2 := by
    have hu : (2*D)^2 ≤ (ℓ*(p₂+33*β))^2 := by
      linarith only [hcs,mul_le_mul_of_nonneg_right he2 (mul_nonneg hb.le hp),
        sq_nonneg (ℓ*(p₂-33*β))]
    have hh := sq_le_sq.mp hu
    rw [abs_of_nonneg (by positivity : 0 ≤ ℓ*(p₂+33*β))] at hh
    linarith only [hh,le_abs_self (2*D)]
  have hE : z/N*e ≤ 4356*ℓ*q^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hN]
    linarith only [mul_le_mul hz' he2 he (by positivity),
      mul_le_mul_of_nonneg_right hℓ2 hℓ.le]
  apply le_of_mul_le_mul_left _ hℓ
  linarith only [hE,hD,hi,mul_le_mul hshort hz' hz (by positivity),
    congrArg (fun a => (a:ℝ)*ℓ) h.hb,hℓ,mul_nonneg hℓ.le (sq_nonneg q)]

lemma Frame.centered_diagonal {r t : ℕ} {y : ι → Vec r} {u : ι → Vec t}
    (h : Frame q k M β N α T v) (hs : splitGram v y u) (p : ι → ℝ) :
    (∑ a,((∑ i,p i*(y i a*y i a))-avg N p*(∑ i,y i a*y i a))^2) ≤
    β*(∑ i,p i^2) := by
  refine le_trans ?_ (h.centered_compress hs p)
  apply sum_le_sum
  intro a _
  exact single_le_sum (f := fun b => ((∑ i,p i*(y i a*y i b))-avg N p*(∑ i,y i a*y i b))^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

variable [DecidableEq ι]

lemma Frame.tail_moment (h : Frame q k M β N α T v)
    (hl : ℓ=α+α*β*k/(N*T)) (hEV : ∀ a,eig v a ≤ ℓ)
    (I J : Finset ι) (hd : Disjoint I J) (hu : I ∪ J=univ)
    (hz' : (∑ a ∈ J,eig v a) ≤ 33*ℓ) :
    ∑ i,ip (part v J i) (part v J i)^2 ≤ 10000*q^2 := by
  let u := part v J
  let p := fun i => ip (u i) (u i)
  let z := ∑ i,p i
  let L := fun a => eig v (enumerateFin J a).val
  let c := fun a => (∑ i,p i*(u i a*u i a))-avg N p*L a
  have hz : z=∑ a ∈ J,eig v a := part_sum v J
  have hz0 : 0 ≤ z := by rw [hz]; exact sum_nonneg fun a _ => (gpsd v).eigenvalues_nonneg a
  have hp (i : ι) : 0 ≤ p i := sum_nonneg fun _ _ => mul_self_nonneg _
  have hL (a : Fin J.card) : L a=∑ i,u i a*u i a := by
    unfold u part L
    rw [orth_components,if_pos rfl]
  have he : ∑ a,L a^2 ≤ ℓ*z := by
    rw [hz,← sum_enum J (eig v),mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hEV _) ((gpsd v).eigenvalues_nonneg _)
  have hcs : (∑ a,L a*c a)^2 ≤ (∑ a,L a^2)*(β*(∑ i,p i^2)) := by
    apply le_trans (sum_mul_sq_le_sq_mul_sq univ L c)
    apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
    have hs := part_split v J I hd.symm (by rw [union_comm,hu])
    unfold c
    simp_rw [hL]
    exact h.centered_diagonal hs p
  have hi (i : ι) : ℓ*p i^2 ≤ (q*ℓ-T)*p i+(∑ a,L a*(p i*(u i a*u i a))) := by
    have hh : ℓ*p i-(∑ a,L a*(u i a*u i a)) ≤ q*ℓ-T := by
      change ℓ*(∑ a,u i a*u i a)-_ ≤ _
      rw [mul_sum,← sum_sub_distrib]
      have h1 : (∑ a,(ℓ*(u i a*u i a)-L a*(u i a*u i a))) =
          (∑ a ∈ J,(ℓ-eig v a)*component v i a^2) := by
        rw [← sum_enum J (fun a => (ℓ-eig v a)*component v i a^2)]
        refine sum_congr rfl fun a _ => ?_
        unfold L u part
        ring
      exact h1.trans_le (h.shortfall i J hEV)
    have h2 : ∑ a,L a*(p i*(u i a*u i a))=(∑ a,L a*(u i a*u i a))*p i := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      ring
    linarith only [h2,mul_le_mul_of_nonneg_right hh (hp i)]
  have hb := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (f := fun i a => L a*(p i*(u i a*u i a)))] at hb
  have heq : (∑ a,L a*c a) + z/N*(∑ a,L a^2) =
      ∑ a,∑ i,L a*(p i*(u i a*u i a)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [← mul_sum]
    unfold c avg z
    ring
  apply h.toParameters.variance_limit hl hz0 (hz.trans_le hz')
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) he hcs
  rw [add_assoc,heq]
  exact hb

end Gerzon.SpanBounds

/-! The order statistic estimate in the span argument. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] {d : ℕ}
  {q k M β N α T ℓ : ℝ} {v : ι → Vec d}

lemma Parameters.excess (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T)) :
    2*ℓ^2 ≤ β*N+12*N := by
  obtain ⟨hq,_,hb,_,hN,_,hN1,_⟩ := h.sizes
  have he : 2*α^2=β*N+β^2+β*k := by
    rw [h.hn,h.ha,h.hm,h.hb]; ring
  have hq2 : 32 ≤ q^2 := by nlinarith [h.lower]
  have hb2 : β ≤ q^2 := by linarith [h.hb]
  linarith only [he,(h.basic_ceiling hl).2.2.2,hN1,
    mul_le_mul hb2 hb2 hb.le (sq_nonneg q),
    mul_le_mul hb2 h.k1 h.k0 (sq_nonneg q),
    mul_le_mul_of_nonneg_right hq2 (sq_nonneg q)]

lemma Parameters.mixed_gap (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T)) {s μ : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hμ : μ=(1-s)*ℓ) :
    s*q^2/2-12 ≤ β-2*(μ*ℓ/N) := by
  obtain ⟨_,_,hb,_,hN,_⟩ := h.sizes
  have hq2 : 2 ≤ q^2 := by nlinarith [h.lower]
  have hb' : q^2/2 ≤ β := by linarith [h.hb]
  have ht : 2*(μ*ℓ/N) ≤ (1-s)*(β+12) := by
    rw [← mul_div_assoc,div_le_iff₀ hN,hμ]
    linarith only [mul_le_mul_of_nonneg_left (h.excess hl) (sub_nonneg.mpr hs1)]
  linarith only [ht,mul_le_mul_of_nonneg_right hb' hs,hs]

lemma Parameters.deficit_rate (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T)) {s μ p n : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hμ : μ=(1-s)*ℓ)
    (hp : 0 ≤ p) (hpu : p ≤ 10000*q^2)
    (hr : 1 ≤ M-k) (hn : M-k ≤ n)
    (ht : n*(β-2*(μ*ℓ/N)) ≤ 2*Real.sqrt n*Real.sqrt (β*p)+p) :
    (M-k)*s^2 ≤ 50000^2 := by
  obtain ⟨hq,_,hb,_⟩ := h.sizes
  have hq2 := sq_pos_of_pos hq
  have h0 : 1 ≤ n := hr.trans hn
  have hn0 : 0 < n := by linarith
  have hN : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt h0
  have hrN : 0 < Real.sqrt n := by linarith
  have hroot : Real.sqrt (β*p) ≤ 100*q^2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hb.le hp)]
    linarith only [mul_le_mul (by linarith [h.hb] : β ≤ q^2) hpu hp hq2.le]
  rcases le_or_gt (s*q^2) 48 with hsmall|hlarge
  · have h1 : M-k ≤ q^2 := by linarith [h.hm,h.k0]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg s),
      mul_le_mul_of_nonneg_right hsmall hs,hs1]
  have hg : s*q^2/4 ≤ β-2*(μ*ℓ/N) := by
    linarith only [h.mixed_gap hl hs hs1 hμ,hlarge]
  have ht' : n*s ≤ 40800*Real.sqrt n := by
    apply le_of_mul_le_mul_right _ hq2
    linarith only [mul_le_mul_of_nonneg_left hg hn0.le,ht,hpu,
      mul_le_mul_of_nonneg_left hroot hrN.le,mul_le_mul_of_nonneg_right hN hq2.le]
  have ht'' : Real.sqrt n*s ≤ 40800 := by
    apply le_of_mul_le_mul_left _ hrN
    linarith only [ht',congrArg (fun t => t*s) (Real.sq_sqrt hn0.le)]
  have hs2 := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt n*s)
    (by norm_num : (0:ℝ) ≤ 40800)).mpr ht''
  rw [mul_pow,Real.sq_sqrt hn0.le] at hs2
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg s),hs2]

variable [DecidableEq ι]

theorem Frame.locate_m (h : Frame q k M β N α T v)
    (hl : ℓ=α+α*β*k/(N*T)) (hEV : ∀ a,eig v a ≤ ℓ)
    (hr : 1 ≤ M-k) (I J : Finset ι)
    (hcard : (I.card : ℝ)+1=M) (hd : Disjoint I J) (hu : I ∪ J=univ)
    {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ ℓ) (hJ : ∀ a ∈ J,eig v a ≤ μ)
    (hz' : (∑ a ∈ J,eig v a) ≤ 33*ℓ) :
    (M-k)*deficit ℓ μ^2 ≤ 50000^2 := by
  have hℓ := (h.toParameters.basic_ceiling hl).1
  have hN := h.toParameters.sizes.2.2.2.2.1
  have hp := h.tail_moment hl hEV I J hd hu hz'
  have hh := h.locate (part_split v I J hd hu) (part_orth v I) (part_orth v J)
    (show 0 ≤ μ*ℓ/N by positivity) (h.prod_upper I J hEV hμ hJ)
  obtain ⟨n,hn,ht⟩ := hh
  have hcard' : N ≤ (((I.card+1).choose 2:ℕ):ℝ)+n := by
    rw [← h.size]
    exact_mod_cast hn
  have hn' : M-k ≤ (n:ℝ) := by
    have he : β=M+1 := by linarith [h.hb,h.hm]
    have he' := h.hn
    rw [he,← hcard] at he'
    linarith only [hcard,hcard',cast_choose I.card,he']
  have hs : 0 ≤ deficit ℓ μ := sub_nonneg.mpr ((div_le_one hℓ).mpr hμ')
  have hs1 : deficit ℓ μ ≤ 1 := sub_le_self _ (div_nonneg hμ hℓ.le)
  have hμ'' : μ=(1-deficit ℓ μ)*ℓ := by
    unfold deficit
    rw [sub_sub_cancel,div_mul_cancel₀ _ hℓ.ne']
  exact h.toParameters.deficit_rate hl hs hs1 hμ''
    (sum_nonneg fun _ _ => sq_nonneg _) hp hr hn' ht

end Gerzon.SpanBounds


/-! The order statistic and both tail scales, from the original vector
hypotheses. The threshold below is intentionally conservative. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {q k M β N α T ℓ : ℝ} {v : ι → Vec d}

lemma Frame.dim_range (h : Frame q k M β N α T v) (m : ℕ) (hm : (m:ℝ)=M) :
    0 < m ∧ m ≤ Fintype.card ι := by
  obtain ⟨hq,hM,_,_,_,_,hN,_⟩ := h.toParameters.sizes
  have hc : 4 ≤ q^2 := by nlinarith [h.lower]
  constructor
  · exact_mod_cast (show (0:ℝ)<m by linarith)
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [h.size,hm,h.hm]
    linarith only [hN,mul_le_mul_of_nonneg_right hc (sq_nonneg q)]

lemma erase_split (I J : Finset ι) (a : ι) (ha : a ∈ I) (hd : Disjoint I J)
    (hu : I ∪ J=univ) :
    Disjoint (I.erase a) (insert a J) ∧ I.erase a ∪ insert a J=univ := by
  constructor
  · apply disjoint_left.mpr
    intro j hi hj
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    rcases mem_insert.mp hj with he | h
    · exact hne he
    · exact disjoint_left.mp hd hi h
  · apply eq_univ_of_forall
    intro i
    by_cases hi : i=a
    · exact mem_union_right _ (mem_insert.mpr (.inl hi))
    have hh : i ∈ I ∪ J := by rw [hu]; exact mem_univ _
    rcases mem_union.mp hh with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_insert_of_mem h)

theorem Frame.tail_rate (h : Frame q k M β N α T v)
    (hrk : ((columns v).rank:ℝ) ≤ 2*q^2) (hr : 1 ≤ M-k)
    (hl : ℓ=α+α*β*k/(N*T))
    (I J : Finset ι) (hcard : (I.card : ℝ)=M) (hd : Disjoint I J) (hu : I ∪ J=univ)
    (horder : ∀ i ∈ I, ∀ j ∈ J, eig v j ≤ eig v i) :
    ∃ s : ℝ,0 ≤ s ∧ s ≤ 1 ∧ (M-k)*s^2 ≤ 50000^2 ∧
      (∀ a ∈ I,deficit ℓ (eig v a) ≤ s) ∧
      (s ≤ 1/2 → (∑ a ∈ J,eig v a) ≤ 32*s*ℓ) := by
  have hℓ := (h.toParameters.basic_ceiling hl).1
  have hc := (h.dim_range I.card hcard).1
  obtain ⟨a,ha,hmin⟩ := exists_min_image I (eig v) (card_pos.mp hc)
  have ha' : a ∉ J := fun ha' => disjoint_left.mp hd ha ha'
  let t := fun i => deficit ℓ (eig v i)
  have hh := h.first_estimates hrk
  have ht := h.tail_estimates hrk I J hcard hd hu horder
  rw [← hl] at hh ht
  obtain ⟨hEV,_,h0,hmix,_⟩ := hh
  have he : (∑ i ∈ J,eig v i)=ℓ*(∑ i ∈ J,(1-t i)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold t deficit
    rw [sub_sub_cancel,mul_div_cancel₀ _ hℓ.ne']
  have hz : (∑ i ∈ J,eig v i) ≤ 32*ℓ := by
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right ht.2 hℓ.le
  have hrate : (M-k)*t a^2 ≤ 50000^2 := by
    obtain ⟨hd',hu'⟩ := erase_split I J a ha hd hu
    have hcard' : ((I.erase a).card:ℝ)+1=M := by
      rw [← hcard,← Nat.cast_one (R := ℝ),← Nat.cast_add,card_erase_add_one ha]
    apply h.locate_m hl hEV hr _ _ hcard' hd' hu' ((gpsd v).eigenvalues_nonneg a) (hEV a)
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact horder a ha i hi
    · rw [sum_insert ha']
      linarith only [hz,hEV a]
  have hI (i : ι) (hi : i ∈ I) : t i ≤ t a :=
    sub_le_sub_left ((div_le_div_iff_of_pos_right hℓ).mpr (hmin i hi)) 1
  refine ⟨t a,(h0 a).1,(h0 a).2,hrate,hI,?_⟩
  intro hsmall
  apply tail_decay I t (h0 a).1 hsmall hℓ (fun i hi => ⟨(h0 i).1,hI i hi⟩)
  · exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (fun i _ _ => mul_nonneg (h0 i).1 (sub_nonneg.mpr (h0 i).2))) hmix
  · rw [he]
    exact mul_le_mul_of_nonneg_left ht.1 hℓ.le

theorem Frame.split_scale (h : Frame q k M β N α T v)
    (hrk : ((columns v).rank:ℝ) ≤ 2*q^2)
    (hr : (64*50000)^2 ≤ M-k) (m : ℕ) (hm : (m:ℝ)=M)
    (hl : ℓ=α+α*β*k/(N*T)) :
    ∃ I J : Finset ι, I.card=m ∧ Disjoint I J ∧ I ∪ J=univ ∧
      (∀ i ∈ I, ∀ j ∈ J, eig v j ≤ eig v i) ∧
      ∃ s : ℝ,0 ≤ s ∧ s ≤ 1/64 ∧ (M-k)*s^2 ≤ 50000^2 ∧
      (∀ a ∈ I,deficit ℓ (eig v a) ≤ s) ∧
      let z := ∑ a ∈ J,eig v a
      let p := fun i => ip (part v J i) (part v J i)
      z ≤ 32*s*ℓ ∧ 2*z ≤ ℓ ∧ (∀ i,p i ≤ 16/q) ∧ ∑ i,p i^2 ≤ 16*z/q := by
  obtain ⟨I,J,hI,hd,hu,ho⟩ := ordered_head (eig v) m (h.dim_range m hm).2
  have hcard : (I.card:ℝ)=M := by rw [hI,hm]
  obtain ⟨s,hs,_,hsr,hdef,ht⟩ := h.tail_rate hrk (by linarith only [hr]) hl I J hcard hd hu ho
  have hs1 : s ≤ 1/64 := by
    apply (sq_le_sq₀ hs (by norm_num : (0:ℝ) ≤ 1/64)).mp
    linarith only [hsr,mul_le_mul_of_nonneg_right hr (sq_nonneg s)]
  refine ⟨I,J,hI,hd,hu,ho,s,hs,hs1,hsr,hdef,?_⟩
  intro z p
  have hz : z ≤ 32*s*ℓ := ht (by linarith only [hs1])
  have hℓ := (h.toParameters.basic_ceiling hl).1
  have hz' : 2*z ≤ ℓ := by linarith only [hz,mul_le_mul_of_nonneg_right hs1 hℓ.le]
  refine ⟨hz,hz',compression_scale p h.toParameters hl hz'
    (fun i => sum_nonneg fun _ _ => mul_self_nonneg _) ?_ (part_sum v J)⟩
  intro i
  have hEV : ∀ j,eig v j ≤ ℓ := by rw [hl]; exact h.frame_upper hrk
  refine le_trans ?_ (h.shortfall i J hEV)
  unfold p
  rw [part_ip,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [← sq]
  have ha' : eig v a ≤ z :=
    single_le_sum (fun j _ => (gpsd v).eigenvalues_nonneg j) ha
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left ha' _) (sq_nonneg _)

end Gerzon.SpanBounds


/-! §8. Positivity can be proved by completing a square in the metric g.
On the test subspace, a second completed square bounds the local error.
This avoids both the inverse of the compressed Gram matrix and explicit
coordinates of a basis of its complementary space. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Gerzon.Hole
variable {ι : Type} [Fintype ι] {d r t : ℕ} {q k M β N α T : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}

def syn (y : ι → Vec r) (a : ι → ℝ) := ∑ i,a i • P (y i)
def inverseMix (v w : Vec r) := mix v w + (tr (mix v w)/2) • eye r
def loss (q : ℝ) (y : ι → Vec r) (u : ι → Vec t) (a : ι → ℝ) :=
  2*tensor_size a y u + tensor_size a u u + dot a (levers u)^2/q^2
lemma loss_nonneg (q : ℝ) (y : ι → Vec r) (u : ι → Vec t) (a : ι → ℝ) :
    0 ≤ loss q y u a := by
  have h1 := tensor_size_nonneg a y u
  have h2 := tensor_size_nonneg a u u
  unfold loss
  positivity

lemma syn_norm (y : ι → Vec r) (a : ι → ℝ) :
    frob (syn y a) (syn y a) = tensor_size a y y := by
  unfold syn tensor_size
  rw [frob_sum]
  apply sum_congr rfl
  intro i _
  rw [frob_smul,frob_comm,frob_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [frob_smul,frob_P,Gerzon.Hole.symm (y j)]
  ring

lemma Frame.split_norm (h : Frame q k M β N α T v) (hs : splitGram v y u) (i : ι) :
    ip (y i) (y i)=q-levers u i := by
  rw [← h.norm i,hs,levers,add_sub_cancel_right]

lemma Frame.syn_g (h : Frame q k M β N α T v) (hs : splitGram v y u) (a : ι → ℝ) :
    g q (syn y a) (syn y a) =
    β*(∑ i,a i^2) + 2*(∑ i,a i)*dot a (levers u)/q - loss q y u a := by
  have hq := h.toParameters.sizes.1
  have he : tensor_size a v v =
      tensor_size a y y + 2*tensor_size a y u + tensor_size a u u := by
    simp only [tensor_size,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs]
    ring
  rw [h.synthesis] at he
  have ht : tr (syn y a)=(∑ i,a i)*q-dot a (levers u) := by
    simp only [syn,tr_sum,tr_smul,trP,h.split_norm hs,mul_sub,sum_sub_distrib,
      ← sum_mul,dot]
  rw [g,syn_norm,ht,loss]
  field_simp
  linarith only [congrArg (fun x => (x:ℝ)*q^5) he]

lemma g_positive (hd : q^2=(r:ℝ)+2) (A : Symm r) : 0 ≤ g q A A := by
  have h0 : 0 ≤ frob A A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  rw [g,hd,sub_nonneg,div_le_iff₀ (by positivity : 0<(r:ℝ)+2)]
  linarith only [trace_sq_bound A,h0]

lemma g_sub (q : ℝ) (A B C : Symm r) : g q (A-B) C = g q A C-g q B C := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B,g_add,g_smul]
  ring

lemma mix_trace (v w : Vec r) : tr (mix v w)=ip v w := by
  apply sum_congr rfl
  intro i _
  change (v i*w i+w i*v i)/2=v i*w i
  ring

lemma inverse_g (hd : q^2=(r:ℝ)+2) (v w : Vec r) (A : Symm r) :
    g q (inverseMix v w) A=frob (mix v w) A := by
  rw [inverseMix,g_add,g_smul,g,g,tr_eye,frob_eye,hd]
  have hn : (r:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

lemma inverse_norm (hd : q^2=(r:ℝ)+2) (v w : Vec r) :
    g q (inverseMix v w) (inverseMix v w)=ip v v*ip w w/2+ip v w^2 := by
  rw [inverse_g hd,frob_comm,inverseMix]
  have hadd (A B C : Symm r) : frob (A+B) C=frob A C+frob B C := by
    simp only [frob,Pi.add_apply,add_mul,sum_add_distrib]
  rw [hadd,mix_norm,frob_smul,frob_eye,mix_trace]
  ring

lemma inverse_syn (hd : q^2=(r:ℝ)+2) (y : ι → Vec r) (v w : Vec r) (a : ι → ℝ) :
    g q (inverseMix v w) (syn y a)=dot a (evals y v w) := by
  rw [inverse_g hd,frob_comm,syn,frob_sum]
  simp only [frob_smul,mix_ip,dot,evals]

/-- Pointwise nonnegativity of Ψ on rank-one inputs and tests.
The expression on the left is wᵀΨ(VVᵀ)w. -/
theorem Frame.positive_test (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (hd : q^2=(r:ℝ)+2) (V w : Vec r) :
    0 ≤ test β y V w + adjust q β y u V w := by
  let c := evals y V w
  let A := inverseMix V w
  let B := syn y c
  obtain ⟨hq,_,hb,_⟩ := h.toParameters.sizes
  have hh := g_positive hd (β • A-B)
  rw [g_sub,g_smul,g_comm q A,g_sub,g_smul,g_comm q B (β • A-B),g_sub,g_smul,g_comm q B A] at hh
  unfold A B at hh
  rw [inverse_norm hd,inverse_syn hd,h.syn_g hs] at hh
  have hc : dot c (evals y V w)=(∑ i,c i^2) := by simp only [c,dot,sq]
  rw [hc] at hh
  change 0 ≤ ip V V*ip w w/2+ip V w^2-(∑ i,c i^2)/β+
    2*(∑ i,c i)*dot c (levers u)/(q*β^2)
  have he : β^2*(ip V V*ip w w/2+ip V w^2-(∑ i,c i^2)/β+
      2*(∑ i,c i)*dot c (levers u)/(q*β^2)) =
      β*(β*(ip V V*ip w w/2+ip V w^2)-(∑ i,c i^2))-
      (β*(∑ i,c i^2)-(β*(∑ i,c i^2)+2*(∑ i,c i)*dot c (levers u)/q-loss q y u c))+
      loss q y u c := by field_simp; ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  rw [mul_zero,he]
  exact add_nonneg hh (loss_nonneg q y u c)

lemma tensor_add_bound (y : ι → Vec r) (u : ι → Vec t) (a c : ι → ℝ) :
    tensor_size (a+c) y u ≤ 2*tensor_size a y u+2*tensor_size c y u := by
  simp only [tensor_size_eq,Pi.add_apply,add_mul,sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]
  rw [sum_add_distrib]
  exact hh _ _

lemma loss_add_bound (q : ℝ) (y : ι → Vec r) (u : ι → Vec t) (a c : ι → ℝ) :
    loss q y u (a+c) ≤ 2*loss q y u a+2*loss q y u c := by
  have he : dot (a+c) (levers u)=dot a (levers u)+dot c (levers u) := by
    simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
  have hh (x y : ℝ) : (x+y)^2/q^2 ≤ 2*(x^2/q^2)+2*(y^2/q^2) := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg q)
  unfold loss
  rw [he]
  linarith only [tensor_add_bound y u a c,tensor_add_bound u u a c,
    hh (dot a (levers u)) (dot c (levers u))]

lemma tensor_scale (y : ι → Vec r) (u : ι → Vec t) (β : ℝ) (a : ι → ℝ) :
    tensor_size (β • a) y u=β^2*tensor_size a y u := by
  simp only [tensor_size,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma loss_scale (q β : ℝ) (y : ι → Vec r) (u : ι → Vec t) (a : ι → ℝ) :
    loss q y u (β • a)=β^2*loss q y u a := by
  have he : dot (β • a) (levers u)=β*dot a (levers u) := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  rw [loss,loss,tensor_scale,tensor_scale,he]
  ring

lemma loss_mixed (q : ℝ) (hs : splitGram v y u)
    (a : ι → ℝ) (ha : dot a (levers u)=0) :
    loss q y u a ≤ 2*tensor_size a v u := by
  have he : tensor_size a v u=tensor_size a y u+tensor_size a u u := by
    unfold splitGram at hs
    simp only [tensor_size,hs,add_mul,mul_add,sum_add_distrib]
  rw [loss,ha,zero_pow (by decide : 2 ≠ 0),zero_div,he]
  linarith only [tensor_size_nonneg a u u]

/-- Local estimate on any test vector satisfying the four linear
constraints used below. It does not use a matrix inverse. -/
theorem Frame.local_test (h : Frame q k M β N α T v) (hs : splitGram v y u)
    (hd : q^2=(r:ℝ)+2) (V w : Vec r) (a : ι → ℝ)
    (hrep : inverseMix V w=syn y a) (ha : (∑ i,a i)=0)
    (hc : dot (evals y V w) (levers u)=0)
    (hsmall : ∀ l : ι → ℝ,2*loss q y u l ≤ β*(∑ i,l i^2)) :
    test β y V w ≤ 4*tensor_size (evals y V w) v u/β^2 := by
  let c := evals y V w
  let e := β • a-c
  have hh : ip V V*ip w w/2+ip V w^2=dot a c := by
    rw [← inverse_norm hd,← inverse_syn hd y V w a,hrep]
  have hg : dot a c=β*(∑ i,a i^2)-loss q y u a := by
    change dot a (evals y V w)=_
    rw [← inverse_syn hd,hrep,h.syn_g hs,ha]
    ring
  have he : (∑ i,e i^2)=β^2*(∑ i,a i^2)-2*β*dot a c+(∑ i,c i^2) := by
    unfold dot
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [e,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hl := loss_add_bound q y u e c
  rw [show e+c=β • a by exact sub_add_cancel _ _,loss_scale] at hl
  have hm := loss_mixed q hs c hc
  have hb := h.toParameters.sizes.2.2.1
  change ip V V*ip w w/2+ip V w^2-(∑ i,c i^2)/β ≤ 4*tensor_size c v u/β^2
  rw [hh,le_div_iff₀ (sq_pos_of_pos hb),sub_mul]
  rw [show (∑ i,c i^2)/β*β^2=(∑ i,c i^2)*β by field_simp; ring]
  linarith only [hl,hm,hsmall e,congrArg (fun t => β*t) he,
    congrArg (fun t => β^2*t) hg]

end Gerzon.SpanBounds

/-! Smallness of the quadratic correction in the compressed block. -/
noncomputable section
namespace Gerzon.SpanBounds
open Finset Gerzon.Geometry Matrix Gerzon.Hole
variable {ι : Type} [Fintype ι] {d r t : ℕ} {q k M β N α T ℓ z : ℝ}
  {v : ι → Vec d} {y : ι → Vec r} {u : ι → Vec t}

lemma dot_sq_le (a b : ι → ℝ) : dot a b^2 ≤ (∑ i,a i^2)*(∑ i,b i^2) :=
  sum_mul_sq_le_sq_mul_sq univ a b

lemma tensor_unit (a : ι → ℝ) (u : ι → Vec t)
    (ha : (∑ i,a i^2)=1) : tensor_size a u u ≤ ∑ i,levers u i^2 := by
  let V : Matrix ι Unit ℝ := Matrix.of (fun i _ => a i)
  have hv : Vᵀ*V=1 := by
    ext i j
    cases i; cases j
    simp only [mul_apply,transpose_apply,one_apply_eq,V,Matrix.of_apply,← sq,ha]
  have hh := energy_compress (block u u) V hv
  rw [tail_energy,block_energy,Fintype.sum_unique] at hh
  exact hh

lemma Frame.mixed_direction (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (hy : orthRows y) (hu : orthRows u)
    {m : ℝ} (hm : 0 ≤ m) (hd : ∀ p,products N y u p ≤ m)
    (a : ι → ℝ) (ha : (∑ i,a i^2)=1) :
    tensor_size a y u ≤ m + Real.sqrt (β*(∑ i,levers u i^2)) := by
  let V : Matrix ι Unit ℝ := Matrix.of (fun i _ => a i)
  have hv : Vᵀ*V=1 := by
    ext i j
    cases i; cases j
    simp only [mul_apply,transpose_apply,one_apply_eq,V,Matrix.of_apply,← sq,ha]
  have hh := mixed_trace (block y u) V hv (products N y u) hm hd
  rw [block_energy,Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,
    Real.sqrt_one,one_mul,one_mul] at hh
  exact hh.trans (add_le_add_left (Real.sqrt_le_sqrt (h.energy_bound hs hy hu)) _)

lemma Parameters.loss_scale_limit (h : Parameters q k M β N α T)
    (hl : ℓ=α+α*β*k/(N*T))
    (hz : 0 ≤ z) (hz' : 4096*z ≤ ℓ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 16*z/q) :
    4*(z*ℓ/N + Real.sqrt (β*p)) + 2*p + 2*p/q^2 ≤ β := by
  obtain ⟨hq,_,hb,_,hN,_⟩ := h.sizes
  obtain ⟨hℓ,hℓ3,hℓ2,_⟩ := h.basic_ceiling hl
  have hq2 : 2 ≤ q^2 := by nlinarith [h.lower]
  have hprod : z*ℓ/N ≤ q^2/1024 := by
    rw [div_le_iff₀ hN]
    linarith only [mul_le_mul_of_nonneg_right hz' hℓ.le,hℓ2]
  have hp2 : p ≤ q^2/256 := by
    refine hp'.trans ((div_le_iff₀ hq).mpr ?_)
    linarith only [hz',hℓ3]
  have hroot : Real.sqrt (β*p) ≤ q^2/16 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hb.le hp)]
    linarith only [mul_le_mul (by linarith [h.hb] : β ≤ q^2) hp2 hp (sq_nonneg q)]
  have hp3 : 2*p/q^2 ≤ p := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hq2 hp])
  linarith only [hp2,hroot,hprod,hp3,h.hb,hq2]

theorem Frame.small_loss (h : Frame q k M β N α T v)
    (hs : splitGram v y u) (hy : orthRows y) (hu : orthRows u)
    (hl : ℓ=α+α*β*k/(N*T)) (hz : 0 ≤ z) (hz' : 4096*z ≤ ℓ)
    (hp' : (∑ i,levers u i^2) ≤ 16*z/q)
    (hd : ∀ p,products N y u p ≤ z*ℓ/N) (a : ι → ℝ) :
    2*loss q y u a ≤ β*(∑ i,a i^2) := by
  let w := Real.sqrt (∑ i,a i^2)
  have hw : w^2=∑ i,a i^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hw0 with he|hw'
  · rw [← he,zero_pow (by decide : 2≠0)] at hw
    have ha (i : ι) : a i=0 := by
      have hh : a i^2 ≤ ∑ j,a j^2 :=
        single_le_sum (f := fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      nlinarith only [hh,hw]
    simp [loss,tensor_size,dot,ha]
  let c := w⁻¹ • a
  have hc : (∑ i,c i^2)=1 := by
    simp only [c,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,← hw,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hw'.ne')]
  have hc' : w • c=a := smul_inv_smul₀ hw'.ne' a
  have hn : 2*loss q y u c ≤ β := by
    have hℓ := (h.toParameters.basic_ceiling hl).1
    have hN := h.toParameters.sizes.2.2.2.2.1
    have hm := h.mixed_direction hs hy hu (by positivity) hd c hc
    have ht := tensor_unit c u hc
    have hh := dot_sq_le c (levers u)
    rw [hc,one_mul] at hh
    have hx := h.toParameters.loss_scale_limit hl hz hz'
      (sum_nonneg fun _ _ => sq_nonneg _) hp'
    unfold loss
    linarith only [ht,hm,hx,div_le_div_of_nonneg_right hh (sq_nonneg q),
      show 2*(∑ i,levers u i^2)/q^2=2*((∑ i,levers u i^2)/q^2) by ring]
  rw [← hw]
  conv_lhs => rw [← hc',loss_scale]
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg w)]

end Gerzon.SpanBounds

