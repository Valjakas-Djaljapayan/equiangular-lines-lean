import Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! §7. Analysis for an eigenvalue μ of the Gram matrix with diagonal q.
The trace inequalities here use R (even the R−1 improvement is unnecessary).
A polynomial certificate treats every real q ≥ 5 at once. -/
noncomputable section
namespace Gerzon.Hole
open Finset

def n (q : ℝ) := q^2*(q^2-3)/2
def b (q : ℝ) := q^2-1
def B (q : ℝ) := n q+b q
def c (q : ℝ) := b q/2
def L (q : ℝ) := q*c q
def extent (q : ℝ) := (q+2)^2-3

variable {q μ : ℝ}

lemma positive (hq : 5 ≤ q) :
    0 < q ∧ 0 < n q ∧ 0 < b q ∧ 0 < B q ∧ 0 < c q ∧ 0 < L q ∧ 0 < extent q := by
  have hq' : 0 < q := by linarith
  have hn : 0 < n q := by
    unfold n
    have : 0 < q^2-3 := by nlinarith
    positivity
  have hb : 0 < b q := by unfold b; nlinarith
  have hc : 0 < c q := by unfold c; positivity
  exact ⟨hq',hn,hb,by unfold B; positivity,hc,by unfold L; positivity, by unfold extent; nlinarith⟩

lemma qc_bound (hq : 5 ≤ q) : B q < q*n q := by
  have hx : 0 ≤ (q-1)*(q^2-3)-2 := by
    have := mul_le_mul (by linarith : 4 ≤ q-1) (by nlinarith : 22 ≤ q^2-3)
      (by norm_num) (by linarith)
    linarith
  unfold B n b
  linarith only [mul_nonneg (sq_nonneg q) hx]

set_option maxHeartbeats 600000 in
lemma coarse_margin (hq : 5 ≤ q) :
    extent q * B q * (q*L q+c q) < q*(q*n q-B q)^2 := by
  let t := q-5
  have ht : 0 ≤ t := by unfold t; linarith
  have hid : 4*(q*(q*n q-B q)^2-extent q*B q*(q*L q+c q)) =
      5990528 + 23451216*t + 33625372*t^2 + 26163300*t^3 + 12792840*t^4 +
      4209344*t^5 + 961487*t^6 + 153481*t^7 + 16853*t^8 + 1216*t^9 + 52*t^10+t^11 := by
    unfold t extent B n L c b
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 4 by norm_num)
  rw [hid]
  positivity

lemma coarse_gap (hq : 5 ≤ q) (hsq : μ^2 ≤ n q*B q)
    (hcs : (q*n q-μ)^2 ≤ extent q*(n q*B q-μ^2)) :
    μ*c q < q*(n q*B q - μ*(μ+L q)) := by
  obtain ⟨hq',hn,hb,hB,hc,hL,hR⟩ := positive hq
  have hμ : μ ≤ B q := by
    have h1 : n q ≤ B q := by unfold B; linarith
    nlinarith only [hB,hsq,mul_le_mul_of_nonneg_right h1 hB.le]
  have hlow : (q*n q-B q)^2 ≤ (q*n q-μ)^2 := by
    apply (sq_le_sq₀ (sub_pos.mpr (qc_bound hq)).le
      (sub_nonneg.mpr (hμ.trans (qc_bound hq).le))).mpr
    linarith
  apply lt_of_mul_lt_mul_left _ hR.le
  linarith only [mul_le_mul_of_nonneg_left (hlow.trans hcs) hq'.le,
    mul_le_mul_of_nonneg_left hμ (show 0 ≤ extent q*(q*L q+c q) by positivity), coarse_margin hq]

lemma projection_form (q μ : ℝ)
    (hp : (n q+b q/2)*B q*μ ≤ n q*B q*L q+μ^3) :
    (μ-L q)*(n q*B q-μ*(μ+L q)) ≤ μ*c q := by
  have he : (μ-L q)*(n q*B q-μ*(μ+L q)) - μ*c q =
      (n q+b q/2)*B q*μ - (n q*B q*L q+μ^3) := by
    unfold L c B n b
    ring
  linarith only [he,hp]

lemma narrow_margin (hq : 5 ≤ q) :
    (L q+q)^2*c q < n q*B q - (L q+q)*(L q+q+L q) := by
  have hq' : 0 < q := by linarith
  have ha : 0 < q^2-13 := by nlinarith
  have hb : 0 < q^4-1 := by
    have : 25 ≤ q^2 := by nlinarith
    nlinarith [sq_nonneg (q^2-25)]
  have hid : n q*B q - (L q+q)*(L q+q+L q) - (L q+q)^2*c q =
      q^2*(q^2-13)*(q^4-1)/8 := by
    unfold L c B n b
    ring
  apply sub_pos.mp
  rw [hid]
  positivity

theorem eigen_bound (hq : 5 ≤ q) (hm : 0 ≤ μ) (hsq : μ^2 ≤ n q*B q)
    (hcs : (q*n q-μ)^2 ≤ extent q*(n q*B q-μ^2))
    (hp : (n q+b q/2)*B q*μ ≤ n q*B q*L q+μ^3) :
    0 < 1+μ*(L q-μ) := by
  obtain ⟨hq',hn,hb,hB,hc,hL,hR⟩ := positive hq
  rcases le_or_gt μ (L q) with h | h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hm (sub_nonneg.mpr h))
  let E := n q*B q - μ*(μ+L q)
  have h1 := projection_form q μ hp
  have h2 := coarse_gap hq hsq hcs
  have hE : 0 < E := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hm hc.le) h2) hq'.le
  have hμ : μ ≤ L q+q := by
    have hu : (μ-L q)*E < q*E := lt_of_le_of_lt h1 h2
    linarith only [lt_of_mul_lt_mul_right hu hE.le]
  have h3 : μ^2*c q < E := by
    have hl := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hm (add_pos hL hq').le).mpr hμ) hc.le
    have hr := mul_le_mul hμ (add_le_add hμ (le_refl (L q)))
      (add_nonneg hm hL.le) (add_pos hL hq').le
    unfold E
    linarith only [narrow_margin hq,hl,hr]
  apply pos_of_mul_pos_right _ hE.le
  change (μ-L q)*E ≤ _ at h1
  linarith only [h3,mul_le_mul_of_nonneg_left h1 hm]

end Gerzon.Hole


/-! Orthogonal projection onto the span of the rank-one projectors,
followed by summation at the eigenvector. No imported spectral upper
bound is used here. -/
noncomputable section
namespace Gerzon.Hole
open Finset Gerzon.Geometry Matrix
variable {d : ℕ} {ι : Type} [Fintype ι] {q μ : ℝ} {v : ι → Vec d}

structure Data (q : ℝ) (v : ι → Vec d) : Prop where
  lower : 5 ≤ q
  size : (Fintype.card ι : ℝ) = n q
  norm : ∀ i, ip (v i) (v i) = q
  angle : ∀ i j, i ≠ j → ip (v i) (v j)^2 = 1

def G (v : ι → Vec d) := (columns v)ᵀ * columns v

omit [Fintype ι] in
lemma entry (i j : ι) : G v i j = ip (v i) (v j) := rfl

lemma symm (x y : Vec d) : ip x y = ip y x := by simp only [ip,mul_comm]

lemma Data.pair [DecidableEq ι] (h : Data q v) (i j : ι) :
    ip (v i) (v j)^2 = (if i=j then b q else 0)+1 := by
  by_cases hij : i=j
  · subst j
    rw [h.norm,if_pos rfl,b]
    ring
  · rw [h.angle i j hij, if_neg hij,zero_add]

lemma Data.expand (h : Data q v) (t : ι → ℝ) (j : ι) :
    frob (∑ i, t i • P (v i)) (P (v j)) = b q*t j + ∑ i, t i := by
  classical
  rw [frob_sum]
  simp only [frob_smul,frob_P,h.pair,mul_add,mul_ite,mul_zero,mul_one,
    sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [mul_comm]

lemma frob_comp (A W : Symm d) (k : ℝ)
    (ha : frob A A = k*frob A W) (hk : 0 < k) :
    frob A W ≤ k*frob W W := by
  have hn : 0 ≤ frob (A-k • W) (A-k • W) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  have hf (X Y Z : Symm d) : frob (X-Y) Z = frob X Z - frob Y Z := by
    simp only [frob,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [hf,frob_comm A (_-_), hf, frob_smul, frob_smul, frob_comm W A,
      frob_comm W (_-_), hf,frob_smul,ha] at hn
  apply le_of_mul_le_mul_left _ hk
  linarith only [hn]

theorem Data.bessel (h : Data q v) (W : Symm d) :
    B q*(∑ i, frob (P (v i)) W ^2) ≤
      B q*b q*frob W W + (∑ i, frob (P (v i)) W)^2 := by
  obtain ⟨_,_,hb,hB,_⟩ := positive h.lower
  let r (i : ι) := frob (P (v i)) W
  let m := (∑ i, r i) / B q
  let t (i : ι) := r i-m
  let A := ∑ i, t i • P (v i)
  have hm : m*B q = ∑ i, r i := div_mul_cancel₀ _ hB.ne'
  have ht : ∑ i, t i = b q*m := by
    unfold t
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,h.size,← hm,B]
    ring
  have hr (i : ι) : frob (P (v i)) A = b q*r i := by
    rw [frob_comm, h.expand, ht]
    unfold t
    ring
  have ha : frob A A = b q*frob A W := by
    change frob (∑ i, t i • P (v i)) A = b q*frob (∑ i, t i • P (v i)) W
    rw [frob_sum, frob_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [frob_smul, frob_smul,hr]
    unfold r
    ring
  have hsum : frob A W = (∑ i, r i^2) - m*(∑ i, r i) := by
    unfold A
    rw [frob_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [frob_smul]
    unfold t r
    ring
  have hc := mul_le_mul_of_nonneg_left (frob_comp A W (b q) ha hb) hB.le
  rw [hsum] at hc
  change B q*(∑ i, r i^2) ≤ B q*b q*frob W W + (∑ i, r i)^2
  linarith only [hc, congrArg (fun t : ℝ => t*(∑ i,r i)) hm]

def mix (x y : Vec d) : Symm d :=
  Sym2.lift ⟨fun i j => (x i*y j + y i*x j)/2,fun i j => by ring⟩

lemma mix_ip (x y z : Vec d) : frob (P z) (mix x y) = ip z x * ip z y := by
  have h : frob (P z) (mix x y) = (ip z x * ip z y + ip z y * ip z x)/2 := by
    unfold frob ip
    rw [sum_mul_sum,sum_mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib,sum_div]
    refine sum_congr rfl fun j _ => ?_
    change z i*z j*((x i*y j+y i*x j)/2)=_
    ring
  rw [h]
  ring

lemma mix_norm (x y : Vec d) :
    frob (mix x y) (mix x y) = (ip x x*ip y y + ip x y^2)/2 := by
  have h : frob (mix x y) (mix x y) =
      (ip x x * ip y y+ip y y * ip x x+2*(ip x y * ip x y))/4 := by
    unfold frob ip
    rw [sum_mul_sum,sum_mul_sum,sum_mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun j _ => ?_
    change ((x i*y j+y i*x j)/2)*((x i*y j+y i*x j)/2)=_
    ring
  rw [h]
  ring

lemma ip_sum (a : ι → ℝ) (v : ι → Vec d) (y : Vec d) :
    ip (∑ i, a i • v i) y = ∑ i, a i*ip (v i) y := by
  unfold ip
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc,mul_sum]
  exact sum_comm

lemma eigen_ip (a : ι → ℝ) (he : G v *ᵥ a = μ • a) (i : ι) :
    ip (v i) (∑ j, a j • v j) = μ*a i := by
  rw [symm,ip_sum]
  have he' := congrFun he i
  simp only [mulVec,dotProduct,entry,Pi.smul_apply,smul_eq_mul] at he'
  rw [← he']
  apply sum_congr rfl
  intro j _
  rw [symm,mul_comm]

lemma eigen_norm (a : ι → ℝ) (ha : ∑ i, a i^2=1) (he : G v *ᵥ a = μ • a) :
    ip (∑ i,a i • v i) (∑ i, a i • v i) = μ := by
  rw [ip_sum]
  have hw (i : ι) : a i*ip (v i) (∑ j,a j • v j) = μ*a i^2 := by
    rw [eigen_ip a he]
    ring
  simp_rw [hw,← mul_sum,ha,mul_one]

lemma Data.project_one (h : Data q v) (a : ι → ℝ) (ha : ∑ i, a i^2=1)
    (he : G v *ᵥ a = μ • a) (j : ι) :
    B q*(b q*(μ^2*a j^2) + μ^2) ≤
      B q*b q*((q*μ+μ^2*a j^2)/2)+(μ^2*a j)^2 := by
  classical
  let w := ∑ i,a i • v i
  have hr (i : ι) : frob (P (v i)) (mix (v j) w) = ip (v i) (v j)*(μ*a i) := by
    rw [mix_ip,eigen_ip a he]
  have ht : ∑ i, frob (P (v i)) (mix (v j) w) = μ^2*a j := by
    have he' := congrFun he j
    simp only [mulVec,dotProduct,entry,Pi.smul_apply,smul_eq_mul] at he'
    rw [sq,mul_assoc,← he',mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hr,symm]
    ring
  have hs : ∑ i, frob (P (v i)) (mix (v j) w)^2 = b q*(μ^2*a j^2) + μ^2 := by
    simp only [hr, mul_pow,h.pair,add_mul,ite_mul,zero_mul,one_mul,
      sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum,ha,mul_one]
  have hx := h.bessel (mix (v j) w)
  rw [hs,ht,mix_norm,h.norm,eigen_norm a ha he,eigen_ip a he,mul_pow] at hx
  exact hx

theorem Data.projection (h : Data q v) (a : ι → ℝ) (ha : ∑ i,a i^2=1)
    (he : G v *ᵥ a = μ • a) (hm : 0 ≤ μ) :
    (n q+b q/2)*B q*μ ≤ n q*B q*L q+μ^3 := by
  obtain ⟨_,hn,hb,hB,_,hL,_⟩ := positive h.lower
  rcases eq_or_lt_of_le hm with h0 | hp
  · rw [← h0]
    simp only [mul_zero,zero_pow (by decide : 3 ≠ 0),add_zero]
    positivity
  have hs := sum_le_sum (s := univ) (fun i _ => h.project_one a ha he i)
  simp only [mul_pow, ← mul_sum,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← sum_div,h.size,ha,mul_one] at hs
  apply le_of_mul_le_mul_left _ hp
  unfold L c
  linarith only [hs]
end Gerzon.Hole


/-! The eigenvalue estimates imply strict positivity of the shifted defect. -/
noncomputable section
namespace Gerzon.Hole
open Finset Gerzon.Geometry Matrix
variable {d : ℕ} {ι : Type} [Fintype ι] {q μ : ℝ} {v : ι → Vec d}

def defect (q : ℝ) (v : ι → Vec d) := L q • G v - G v*G v

open scoped ComplexOrder in
lemma gpsd (v : ι → Vec d) : (G v).PosSemidef := by
  simpa only [G,conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (columns v)

lemma Data.square_diag (h : Data q v) (i : ι) : (G v*G v) i i = B q := by
  classical
  have he (j : ι) : G v i j*G v j i = (if i=j then b q else 0)+1 := by
    rw [entry,entry,symm (v j),← sq,h.pair]
  rw [mul_apply]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    nsmul_eq_mul,mul_one,h.size,B,add_comm]

lemma Data.defect_diag (h : Data q v) (i : ι) : defect q v i i = 1 := by
  rw [defect,sub_apply,smul_apply,smul_eq_mul,h.square_diag,entry,h.norm]
  unfold L c B n b
  ring

section Diagonal
variable [DecidableEq ι]

def spectral (U : unitaryGroup ι ℝ) (f : ι → ℝ) :=
  (U : Matrix ι ι ℝ) * diagonal f * star (U : Matrix ι ι ℝ)

lemma spectral_mul (U : unitaryGroup ι ℝ) (f g : ι → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i*g i) := by
  unfold spectral
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (_ * diagonal f),
    unitary.coe_star_mul_self,Matrix.mul_one,Matrix.mul_assoc _ (diagonal f),diagonal_mul_diagonal]

lemma spectral_trace (U : unitaryGroup ι ℝ) (f : ι → ℝ) :
    (spectral U f).trace = ∑ i, f i := by
  unfold spectral
  rw [trace_mul_cycle,unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]

lemma spectral_sub (U : unitaryGroup ι ℝ) (f g : ι → ℝ) :
    spectral U f - spectral U g = spectral U (fun i => f i-g i) := by
  unfold spectral
  rw [← Matrix.sub_mul, ← Matrix.mul_sub,diagonal_sub]

lemma spectral_smul (U : unitaryGroup ι ℝ) (r : ℝ) (f : ι → ℝ) :
    r • spectral U f = spectral U (fun i => r*f i) := by
  change r • spectral U f = spectral U (r • f)
  unfold spectral
  rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

lemma spectral_inj (U : unitaryGroup ι ℝ) : Function.Injective (spectral U) := by
  intro f g h
  let V := (U : Matrix ι ι ℝ)
  have hu : star V*V=1 := unitary.coe_star_mul_self U
  have he (t : ι → ℝ) : star V * spectral U t * V = diagonal t := by
    change star V * (V*diagonal t*star V)*V = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  funext i
  have ht := congrArg (fun A : Matrix ι ι ℝ => star V*A*V) h
  change star V*spectral U f*V=star V*spectral U g*V at ht
  rw [he,he] at ht
  simpa only [diagonal_apply_eq] using congrArg (fun A : Matrix ι ι ℝ => A i i) ht

open scoped ComplexOrder in
lemma spectral_pd (U : unitaryGroup ι ℝ) (f : ι → ℝ)
    (hpos : ∀ i, 0 < 1+f i) : (1+spectral U f).PosDef := by
  let V := (U : Matrix ι ι ℝ)
  have hu : V*star V=1 := unitary.coe_mul_star_self U
  have hinj : Function.Injective V.vecMul := by
    intro a b hab
    have ht := congrArg (fun z => z ᵥ* star V) hab
    simpa only [vecMul_vecMul,hu,vecMul_one] using ht
  have he : 1+spectral U f = V*diagonal (fun i => 1+f i)*star V := by
    rw [← diagonal_add (fun _ => (1:ℝ)) f,diagonal_one,Matrix.mul_add,Matrix.mul_one,
        Matrix.add_mul,hu]
    <;> rfl
  rw [he,star_eq_conjTranspose]
  exact (PosDef.diagonal hpos).mul_mul_conjTranspose_same hinj

def eig (v : ι → Vec d) := (gpsd v).1.eigenvalues
def unit (v : ι → Vec d) := (gpsd v).1.eigenvectorUnitary

lemma spectral_G (v : ι → Vec d) : G v = spectral (unit v) (eig v) := by
  simpa [unit,eig,spectral] using (gpsd v).1.spectral_theorem

lemma spectral_defect (q : ℝ) (v : ι → Vec d) :
    defect q v = spectral (unit v) (fun i => eig v i*(L q-eig v i)) := by
  unfold defect
  rw [spectral_G,spectral_mul,spectral_smul,spectral_sub]
  apply congrArg (spectral (unit v))
  funext i
  ring

lemma Data.sums (h : Data q v) :
    (∑ i,eig v i) = q*n q ∧ (∑ i, eig v i^2) = n q*B q := by
  have ht : (G v).trace = q*n q := by simp [Matrix.trace,entry,h.norm,h.size,mul_comm]
  have hs : (G v*G v).trace = n q*B q := by simp [Matrix.trace,h.square_diag,h.size]
  rw [spectral_G,spectral_trace] at ht
  rw [spectral_G,spectral_mul,spectral_trace] at hs
  exact ⟨ht,by simpa only [sq] using hs⟩

lemma Data.coarse (h : Data q v) (hr : ((columns v).rank : ℝ) ≤ extent q) (j : ι)
    (hp : eig v j ≠ 0) :
    eig v j^2 ≤ n q*B q ∧ (q*n q-eig v j)^2 ≤ extent q*(n q*B q-eig v j^2) := by
  let s := univ.filter (fun i => eig v i ≠ 0)
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _,hp⟩
  have hc : s.card = (columns v).rank := by
    rw [← rank_transpose_mul_self (columns v)]
    change s.card=(G v).rank
    rw [(gpsd v).1.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  have h1 : ∑ i ∈ s, eig v i = q*n q :=
    (sum_filter_ne_zero _).trans h.sums.1
  have h2 : ∑ i ∈ s, eig v i^2 = n q*B q := by
    unfold s
    rw [sum_filter_of_ne (by intro i _ hi he; exact hi (by rw [he]; norm_num))]
    exact h.sums.2
  have hl : ∑ i ∈ s.erase j, eig v i = q*n q-eig v j :=
    eq_sub_iff_add_eq.mpr ((sum_erase_add _ _ hj).trans h1)
  have hu : ∑ i ∈ s.erase j, eig v i^2 = n q*B q-eig v j^2 :=
    eq_sub_iff_add_eq.mpr ((sum_erase_add _ _ hj).trans h2)
  have hn : 0 ≤ n q*B q-eig v j^2 := hu ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hs : ((s.erase j).card : ℝ) ≤ extent q := by
    apply le_trans _ hr
    rw [← hc]
    exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have cs := sum_mul_sq_le_sq_mul_sq (s.erase j) (fun _ => (1:ℝ)) (eig v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hl,hu] at cs
  exact ⟨sub_nonneg.mp hn,cs.trans (mul_le_mul_of_nonneg_right hs hn)⟩

theorem Data.positive_defect (h : Data q v) (hr : ((columns v).rank : ℝ) ≤ extent q) :
    (1+defect q v).PosDef := by
  rw [spectral_defect]
  apply spectral_pd
  intro j
  by_cases hz : eig v j=0
  · rw [hz,zero_mul,add_zero]
    exact one_pos
  have hv := (gpsd v).1.mulVec_eigenvectorBasis j
  let a : ι → ℝ := (gpsd v).1.eigenvectorBasis j
  have ha : ∑ i,a i^2=1 := by
    have he : star a ⬝ᵥ a = (1:ℝ) := by
      let u := (gpsd v).1.eigenvectorBasis j
      change star (⇑u) ⬝ᵥ (⇑u) = (1:ℝ)
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct u u,
        real_inner_self_eq_norm_sq,(gpsd v).1.eigenvectorBasis.orthonormal.1 j,one_pow]
    simpa only [dotProduct,Pi.star_apply,star_trivial,sq] using he
  obtain ⟨hs,hc⟩ := h.coarse hr j hz
  have hm : 0 ≤ eig v j := (gpsd v).eigenvalues_nonneg j
  exact eigen_bound h.lower hm hs hc (h.projection a ha hv hm)

end Diagonal
end Gerzon.Hole

/-! §7. Evaluation on two- and three-coordinate vectors, and the parity
of the entries, force a rank-one matrix of signs. -/
noncomputable section
namespace Gerzon.Hole
open Finset Gerzon.Geometry Matrix
variable {d : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d}

def IsOdd (x : ℝ) := ∃ m : ℤ, x = 2*(m:ℝ)+1

lemma IsOdd.mul {x y : ℝ} (hx : IsOdd x) (hy : IsOdd y) : IsOdd (x*y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨2*a*b+a+b, ?_⟩
  push_cast
  ring

lemma IsOdd.sum (f : ι → ℝ) (hf : ∀ i, IsOdd (f i))
    (hn : IsOdd (Fintype.card ι : ℝ)) : IsOdd (∑ i,f i) := by
  let m := fun i => (hf i).choose
  have hm (i : ι) : f i = 2*(m i:ℝ)+1 := (hf i).choose_spec
  obtain ⟨k,hk⟩ := hn
  refine ⟨(∑ i,m i)+k,?_⟩
  simp_rw [hm,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,hk]
  push_cast
  ring

lemma IsOdd.sign {x : ℝ} (hx : IsOdd x) (hl : -2 < x) (hu : x < 2) :
    x=1 ∨ x= -1 := by
  obtain ⟨m,rfl⟩ := hx
  have h1 : (-2:ℤ) < m := by exact_mod_cast (by linarith : (-2:ℝ) < m)
  have h2 : m < (1:ℤ) := by exact_mod_cast (by linarith : (m:ℝ) < 1)
  rcases (by omega : m=0 ∨ m= -1) with h | h <;> rw [h] <;> norm_num

lemma Data.odd_defect (h : Data q v) (ho : IsOdd q) (i j : ι) :
    IsOdd (defect q v i j) := by
  have hg (i j : ι) : IsOdd (G v i j) := by
    rw [entry]
    by_cases hij : i=j
    · subst j
      rw [h.norm]
      exact ho
    have hs := sq_eq_one_iff.mp (h.angle i j hij)
    rcases hs with hs | hs
    · exact ⟨0,by rw [hs]; norm_num⟩
    · exact ⟨-1,by rw [hs]; norm_num⟩
  have hl : ∃ r : ℤ, L q = 2*(r:ℝ) := by
    obtain ⟨a,ha⟩ := ho
    refine ⟨(2*a+1)*a*(a+1),?_⟩
    unfold L c b
    rw [ha]
    push_cast
    ring
  have hn : IsOdd (Fintype.card ι : ℝ) := by
    obtain ⟨a,ha⟩ := ho
    refine ⟨a*(a+1)*((2*a+1)^2-2)-1,?_⟩
    rw [h.size,ha,n]
    push_cast
    ring
  have hs := IsOdd.sum (fun k => G v i k*G v k j) (fun k => (hg i k).mul (hg k j)) hn
  obtain ⟨r,hr⟩ := hl
  obtain ⟨m,hm⟩ := hg i j
  obtain ⟨l,hl⟩ := hs
  refine ⟨r*(2*m+1)-l-1,?_⟩
  rw [defect,sub_apply,smul_apply,smul_eq_mul,mul_apply,hr,hm,hl]
  push_cast
  ring

variable [DecidableEq ι]

lemma two_test (A : Matrix ι ι ℝ) (hp : A.PosDef)
    (hd : ∀ i,A i i=2) (hs : ∀ i j,A i j=A j i) (i j : ι) (hij : i ≠ j) (t : ℝ) :
    0 < 2+2*t*A i j+2*t^2 := by
  have hz : Pi.single i (1:ℝ) + Pi.single j t ≠ (0 : ι → ℝ) := by
    intro he
    have hh := congrFun he i
    simp [Pi.single_eq_of_ne hij] at hh
  have e (k l : ι) (a b : ℝ) :
      Pi.single k a ⬝ᵥ (A *ᵥ Pi.single l b) = a*(A k l*b) := by
    rw [single_dotProduct]
    change a*(A k ⬝ᵥ Pi.single l b)=_
    rw [dotProduct_single]
  have hx := hp.2 _ hz
  simp only [star_trivial,mulVec_add,add_dotProduct,dotProduct_add,e,hd,hs j i] at hx
  linarith only [hx]

lemma three_test (A : Matrix ι ι ℝ) (hp : A.PosDef)
    (hd : ∀ i,A i i=2) (hs : ∀ i j,A i j=A j i)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (r t : ℝ) :
    0 < 2+2*r^2+2*t^2+2*r*A i j+2*t*A i k+2*r*t*A j k := by
  have hz : Pi.single i (1:ℝ) + Pi.single j r + Pi.single k t ≠ (0 : ι → ℝ) := by
    intro he
    have hh := congrFun he i
    simp [Pi.single_eq_of_ne hij,Pi.single_eq_of_ne hik] at hh
  have e (a b : ι) (y z : ℝ) :
      Pi.single a y ⬝ᵥ (A *ᵥ Pi.single b z) = y*(A a b*z) := by
    rw [single_dotProduct]
    change y*(A a ⬝ᵥ Pi.single b z)=_
    rw [dotProduct_single]
  have hx := hp.2 _ hz
  simp only [star_trivial,mulVec_add,add_dotProduct,dotProduct_add,e,hd,
    hs j i,hs k i,hs k j] at hx
  linarith only [hx]

theorem Data.signs (h : Data q v) (ho : IsOdd q) (hr : ((columns v).rank : ℝ) ≤ extent q) :
    ∃ e : ι → ℝ, (∀ i,e i^2=1) ∧ ∀ i j, defect q v i j=e i*e j := by
  let A := 1+defect q v
  have hp : A.PosDef := h.positive_defect hr
  have hd (i : ι) : A i i=2 := by unfold A; rw [add_apply,one_apply_eq,h.defect_diag]; norm_num
  have hs (i j : ι) : A i j=A j i := by
    have ht := congrArg (fun H : Matrix ι ι ℝ => H j i) hp.1.eq
    simpa using ht
  have ha (i j : ι) (hij : i ≠ j) : A i j = defect q v i j := by
    simp [A,one_apply,hij]
  have hf (i j : ι) : defect q v i j ^2 = 1 := by
    by_cases hij : i=j
    · subst j; rw [h.defect_diag,one_pow]
    have h1 := two_test A hp hd hs i j hij 1
    have h2 := two_test A hp hd hs i j hij (-1)
    rw [ha i j hij] at h1 h2
    exact sq_eq_one_iff.mpr ((h.odd_defect ho i j).sign (by linarith) (by linarith))
  have hc (i j : ι) : defect q v i j=defect q v j i := by
    by_cases hij : i=j
    · subst i; rfl
    rw [← ha i j hij,← ha j i (Ne.symm hij),hs]
  obtain ⟨r⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by
    have hn : (0:ℝ)< Fintype.card ι := h.size.symm ▸ (positive h.lower).2.1
    exact_mod_cast hn)
  refine ⟨fun i => defect q v r i, hf r, ?_⟩
  intro i j
  change defect q v i j = defect q v r i*defect q v r j
  by_cases hi : r=i
  · subst i
    rw [h.defect_diag,one_mul]
  by_cases hj : r=j
  · subst j
    rw [h.defect_diag,mul_one,hc r i]
  by_cases hij : i=j
  · subst j
    rw [h.defect_diag,← sq,hf]
  have ht := three_test A hp hd hs r i j hi hj (-A r i) (-A r j)
  rw [ha r i hi,ha r j hj,ha i j hij] at ht
  have hu : 0 < 2+2*(defect q v r i*defect q v r j)*defect q v i j := by
    linarith only [ht]
  have hv : (defect q v r i*defect q v r j)^2=1 := by rw [mul_pow,hf,hf,one_mul]
  rcases sq_eq_one_iff.mp hv with h1 | h1 <;>
    rcases sq_eq_one_iff.mp (hf i j) with h2 | h2 <;>
    rw [h1,h2] at hu ⊢ <;> norm_num at hu ⊢
end Gerzon.Hole

/-! §7. The rank and constructive completion from a signed defect.
All vectors remain in the original ambient coordinates. -/
noncomputable section
namespace Gerzon.Hole
open Finset Gerzon.Geometry Matrix
variable {d : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d}

lemma gram_comm (q : ℝ) (v : ι → Vec d) :
    G v * defect q v = defect q v * G v := by
  rw [defect,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc]

lemma signed_eigen (h : Data q v) (e : ι → ℝ) (he : ∀ i,e i^2=1)
    (hs : ∀ i j,defect q v i j=e i*e j) :
    ∃ η : ℝ, G v *ᵥ e = η • e ∧ G v * defect q v = η • defect q v ∧
      η*(L q-η) = n q := by
  have hn := (positive h.lower).2.1
  obtain ⟨r⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by
    have hn' : (0:ℝ)< Fintype.card ι := h.size.symm ▸ hn
    exact_mod_cast hn')
  have hl (i j : ι) : (G v * defect q v) i j = (G v *ᵥ e) i*e j := by
    simp only [mul_apply, hs, mulVec, dotProduct, sum_mul,mul_assoc]
  have hr (i j : ι) : (defect q v * G v) i j = e i*(G v *ᵥ e) j := by
    simp only [mul_apply, hs, mulVec,dotProduct,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [entry,entry,symm (v k)]
    ring
  let η := (G v *ᵥ e) r * e r
  have hev : G v *ᵥ e = η • e := by
    funext i
    have hu := hl i r
    rw [gram_comm,hr] at hu
    change (G v *ᵥ e) i=η*e i
    unfold η
    linarith only [congrArg (fun t : ℝ => t*e r) hu,
      congrArg (fun t : ℝ => (G v *ᵥ e) i*t) (he r)]
  have hmul : G v * defect q v = η • defect q v := by
    ext i j
    rw [hl,hev,Pi.smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,hs,mul_assoc]
  refine ⟨η,hev,hmul,?_⟩
  have hd : defect q v *ᵥ e = n q • e := by
    funext i
    simp only [mulVec,dotProduct,hs,mul_assoc,← sq,he,mul_one,sum_const,card_univ,
      nsmul_eq_mul,h.size,Pi.smul_apply,smul_eq_mul]
  rw [defect,sub_mulVec,smul_mulVec_assoc,← mulVec_mulVec,hev,mulVec_smul,hev] at hd
  have hh := congrFun hd r
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
  have hr' : e r ≠ 0 := by intro ht; have := he r; rw [ht] at this; norm_num at this
  apply mul_right_cancel₀ hr'
  linarith only [hh]

lemma Data.rank_trace [DecidableEq ι] (h : Data q v) {η : ℝ}
    (hm : G v * defect q v = η • defect q v) (hn : η*(L q-η) = n q) :
    q*n q + (L q-η) = ((columns v).rank : ℝ)*L q := by
  let f := fun i => eig v i*(L q-eig v i)
  have hn' := (positive h.lower).2.1
  have hsum : ∑ i, f i = n q := by
    have he : (defect q v).trace = n q := by
      simp only [Matrix.trace,diag_apply,h.defect_diag,sum_const,card_univ,nsmul_eq_mul,
        h.size,mul_one]
    rw [spectral_defect,spectral_trace] at he
    exact he
  rw [spectral_G,spectral_defect, spectral_mul,spectral_smul] at hm
  have hv (i : ι) : eig v i*f i=η*f i :=
    congrFun (spectral_inj (unit v) hm) i
  have hentry (i : ι) :
      n q * eig v i + (L q-η)*f i =
        if eig v i ≠ 0 then n q*L q else 0 := by
    by_cases hi : eig v i=0
    · rw [if_neg (not_not.mpr hi)]
      unfold f
      rw [hi]
      ring
    rw [if_pos hi]
    by_cases hf : f i = 0
    · have hl := (mul_eq_zero.mp hf).resolve_left hi
      rw [hf,sub_eq_zero.mp hl]
      ring
    have he := mul_right_cancel₀ hf (hv i)
    have hfi : f i=n q := by unfold f; rw [he,hn]
    rw [he,hfi]
    ring
  have hr : (univ.filter (fun i => eig v i ≠ 0)).card = (columns v).rank := by
    rw [← rank_transpose_mul_self (columns v)]
    change _=(G v).rank
    rw [(gpsd v).1.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => hentry i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,h.sums.1,hsum,← sum_filter,sum_const,
    nsmul_eq_mul,hr] at hs
  apply mul_left_cancel₀ hn'.ne'
  linarith only [hs]

lemma rank_root {η : ℝ} {r : ℕ} (hq : 5 ≤ q) (ho : IsOdd q)
    (hn : η*(L q-η) = n q) (ht : q*n q+(L q-η)=(r:ℝ)*L q) :
    η=L q-q ∧ (r:ℝ)=q^2-2 := by
  obtain ⟨hq',_,_,_,_,hL,_⟩ := positive hq
  have hid : q*(L q-q) = n q := by unfold L c b n; ring
  have htr : q*n q+q=(q^2-2)*L q := by unfold L c b n; ring
  have he : (η-q)*(η-(L q-q)) = 0 := by linarith only [hid,hn]
  rcases mul_eq_zero.mp he with h | h
  · rw [sub_eq_zero.mp h] at ht
    have hlarge : 2*q < L q := by
      have h1 : 2 < c q := by unfold c b; nlinarith
      unfold L
      exact by rw [mul_comm 2]; exact mul_lt_mul_of_pos_left h1 hq'
    have h1 : (r:ℝ) < q^2-1 := by
      apply lt_of_mul_lt_mul_right _ hL.le
      linarith only [ht,htr,hlarge,hq']
    have h2 : q^2-2 < (r:ℝ) := by
      apply lt_of_mul_lt_mul_right _ hL.le
      linarith only [ht,htr,hlarge,hq']
    obtain ⟨m,hm⟩ := ho
    rw [hm] at h1 h2
    have ha : (r:ℤ)<(2*m+1)^2-1 := by exact_mod_cast h1
    have hb : (2*m+1)^2-2<(r:ℤ) := by exact_mod_cast h2
    omega
  · have hη := sub_eq_zero.mp h
    rw [hη] at ht
    refine ⟨hη,?_⟩
    apply mul_right_cancel₀ hL.ne'
    linarith only [ht,htr]

lemma Data.sign_rank [DecidableEq ι] (h : Data q v) (ho : IsOdd q)
    (hr : ((columns v).rank : ℝ) ≤ extent q) :
    ((columns v).rank : ℝ)=q^2-2 ∧
      ∃ e : ι → ℝ, (∀ i,e i^2=1) ∧ (∀ i j,defect q v i j=e i*e j) ∧
        G v *ᵥ e = (L q-q) • e := by
  obtain ⟨e,he,hs⟩ := h.signs ho hr
  obtain ⟨η,hev,hmul,hn⟩ := signed_eigen h e he hs
  obtain ⟨hη,hrr⟩ := rank_root h.lower ho hn (h.rank_trace hmul hn)
  rw [hη] at hev
  exact ⟨hrr,e,he,hs,hev⟩

end Gerzon.Hole


/-! Final construction in the given span. Coordinates are scaled so that
a representative has squared length q, and off-diagonal squares are 1.
Uniqueness is equality of the added line, represented by its projector. -/
noncomputable section
namespace Gerzon.Hole
open Finset Gerzon.Geometry Matrix
variable {d : ℕ} {ι : Type} [Fintype ι] {q : ℝ} {v : ι → Vec d}

def added (q : ℝ) (v : ι → Vec d) (y : Vec d) : Prop :=
  y ∈ Submodule.span ℝ (Set.range v) ∧ ip y y = q ∧ ∀ i, ip (v i) y ^2=1

lemma Data.construct (h : Data q v) (e : ι → ℝ) (he : ∀ i,e i^2=1)
    (hev : G v *ᵥ e = (L q-q) • e) :
    ∃ y : Vec d, added q v y ∧ ∀ i,ip (v i) y = e i := by
  let w := ∑ i,e i • v i
  let y := (L q-q)⁻¹ • w
  have hq := h.lower
  have hc : 1 < c q := by unfold c b; nlinarith
  have hq' : 0 < q := by linarith
  have hη : 0 < L q-q := by
    unfold L
    linarith only [mul_lt_mul_of_pos_left hc hq']
  have ht (z : Vec d) : ip y z = (L q-q)⁻¹ * ip w z := by
    simp only [y,ip,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  have hp (i : ι) : ip (v i) y = e i := by
    rw [symm,ht,symm w,eigen_ip e hev,inv_mul_cancel_left₀ hη.ne']
  refine ⟨y,⟨?_,?_,fun i => by rw [hp,he]⟩,hp⟩
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · rw [ht,ip_sum]
    simp only [hp,← sq,he,sum_const,card_univ,nsmul_eq_mul,mul_one,h.size]
    rw [mul_comm,← div_eq_mul_inv,div_eq_iff hη.ne']
    unfold L c b n
    ring

def tight_pair (q : ℝ) (v : ι → Vec d) (y z w : Vec d) : Prop :=
  L q * ip z w = (∑ i,ip z (v i)*ip w (v i)) + ip z y*ip w y

lemma tight_pair.flip {y z w : Vec d} (h : tight_pair q v y z w) :
    tight_pair q v y w z := by
  unfold tight_pair at *
  rw [symm w z,h,mul_comm (ip z y)]
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma tight_pair.extend {y w : Vec d} (h : ∀ i,tight_pair q v y (v i) w)
    (z : Vec d) (hz : z ∈ Submodule.span ℝ (Set.range v)) : tight_pair q v y z w := by
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  unfold tight_pair at h ⊢
  simp_rw [ip_sum]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => congrArg (fun r : ℝ => a i*r) (h i))
  simp only [mul_add,sum_add_distrib,mul_sum] at hs
  rw [mul_sum,sum_mul]
  rw [show (∑ i,L q*(a i*ip (v i) w)) = ∑ i,a i*(L q*ip (v i) w) by
        exact sum_congr rfl fun i _ => by ring,hs]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by ring

lemma coincide {y z : Vec d} (hy : ip y y=q) (hz : ip z z=q)
    (hp : ip z y ^2 = q^2) : P z=P y := by
  have hv (r : ℝ) (hr : r^2=1) (hip : ip z y = r*q) : P z=P y := by
    have hzero : ∑ i,(z i-r*y i)^2=0 := by
      have he (i : Fin d) : (z i-r*y i)^2 = z i*z i-2*r*(z i*y i)+r^2*(y i*y i) := by ring
      simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum]
      change ip z z - 2*r*ip z y+r^2*ip y y=0
      rw [hy,hz,hip]
      linarith only [congrArg (fun t : ℝ => t*q) hr]
    have hsub (i : Fin d) : z i=r*y i :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ univ) => sq_nonneg (z i-r*y i))).mp hzero i (mem_univ i)))
    funext u
    induction u using Sym2.inductionOn with
    | _ i j =>
      rw [entryP,entryP,hsub,hsub,show r*y i*(r*y j)=r^2*(y i*y j) by ring,hr,one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with h | h
  · exact hv 1 (by norm_num) (by linarith)
  · exact hv (-1) (by norm_num) (by linarith)

lemma Data.unique (h : Data q v) {y : Vec d} (hy : added q v y)
    (hs : ∀ i j, defect q v i j=ip (v i) y*ip (v j) y)
    {z : Vec d} (hz : added q v z) : P z=P y := by
  have he (i j : ι) : tight_pair q v y (v i) (v j) := by
    have hh := hs i j
    rw [defect,sub_apply,smul_apply,smul_eq_mul,entry,mul_apply] at hh
    simp only [entry,symm _ (v j)] at hh
    unfold tight_pair
    rw [symm (v i) (v j)]
    exact sub_eq_iff_eq_add'.mp hh
  have he' (j : ι) := (tight_pair.extend (fun i => he i j) z hz.1).flip
  have ht := tight_pair.extend he' z hz.1
  unfold tight_pair at ht
  have ht' (i : ι) : ip z (v i)*ip z (v i)=1 := by
    rw [← sq,symm,hz.2.2 i]
  simp only [hz.2.1,ht',sum_const,card_univ,nsmul_eq_mul,mul_one,h.size] at ht
  apply coincide hy.2.1 hz.2.1
  unfold L c b n at ht
  linarith only [ht]

/-- Theorem 1.3(i), with the actual dimension of the span represented by
the rank of the matrix whose columns are the original representatives. -/
theorem ambient_one (h : Data q v) (ho : IsOdd q)
    (hr : ((columns v).rank : ℝ) ≤ extent q) :
    ((columns v).rank : ℝ) = q^2-2 ∧
    ∃! Y : Symm d, ∃ y : Vec d, added q v y ∧ P y=Y := by
  classical
  obtain ⟨hrr,e,he,hs,hev⟩ := h.sign_rank ho hr
  obtain ⟨y,hy,hp⟩ := h.construct e he hev
  refine ⟨hrr,P y,⟨y,hy,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.unique hy (fun i j => by rw [hp,hp,hs]) hz

end Gerzon.Hole
