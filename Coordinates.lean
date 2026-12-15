import Critical
import Bounds
/-! Change of scale and passage to the span. All inner products are preserved
by the induced coordinates. The image of a unit line is independent of sign. -/
noncomputable section
open Module Finset
open scoped RealInnerProductSpace Classical
namespace Gerzon.Geometry
variable {ι : Type} [Fintype ι] {d p : ℕ} {q a : ℝ} {x : ι → Vec d} {S : Finset (Symm d)}

lemma ip_scale (r t : ℝ) (x y : Vec d) : ip (r • x) (t • y) = r*t*ip x y := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def project (q : ℝ) (x : ι → Vec d) :=
  univ.image (fun i => P (Real.sqrt q • x i))

lemma System.rescale (h : System x (1/q)) (hq : 1 < q) (hd : q^2 = (d:ℝ)+2) :
    Critical q (fun i => Real.sqrt q • x i) := by
  have hh := Real.mul_self_sqrt (show 0 ≤ q by linarith)
  refine ⟨hq,hd,fun i => ?_,fun i j hij => ?_⟩
  · rw [ip_scale,hh,h.unit,mul_one]
  rw [ip_scale,hh,mul_pow,← sq_abs (ip _ _),h.equi i j hij,← mul_pow]
  have hn : q ≠ 0 := by linarith
  rw [mul_one_div,div_self hn,one_pow]

lemma Critical.projective (h : Critical q x) :
    Lines q (univ.image (fun i => P (x i))) ∧
    (univ.image (fun i => P (x i))).card = Fintype.card ι := by
  have hn : Function.Injective (fun i => P (x i)) := by
    intro i j hij
    by_contra hne
    have hp := h.pair i j
    change P (x i) = P (x j) at hij
    rw [hij,h.angle i j hne, h.pair j j, h.norm] at hp
    exact h.bne (by linarith)
  refine ⟨⟨h.qgt,h.dim,?_,?_⟩,by rw [card_image_of_injective _ hn,card_univ]⟩
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨x i,h.norm i,rfl⟩
  · intro A ha C hc hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    rw [h.pair,h.angle i j (fun e => hne (by rw [e])),sub_self]

lemma System.toLines (h : System x (1/q)) (hq : 1 < q) (hd : q^2 = (d:ℝ)+2) :
    Lines q (project q x) ∧ (project q x).card = Fintype.card ι :=
  (h.rescale hq hd).projective

lemma unitFromScaled (hq : 1 < q) (hn : ∀ i, ip (x i) (x i) = q)
    (he : ∀ i j, i ≠ j → ip (x i) (x j)^2 = 1) :
    System (fun i => (Real.sqrt q)⁻¹ • x i) (1/q) := by
  have hp : 0 < q := by linarith
  have hi : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = q⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt hp.le]
  refine ⟨⟨by positivity,(div_lt_one hp).mpr hq⟩,fun i => ?_,fun i j hij => ?_⟩
  · rw [ip_scale,hi,hn,inv_mul_cancel₀ hp.ne']
  · have ha : |ip (x i) (x j)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs,he i j hij, Real.sqrt_one]
    rw [ip_scale,hi,abs_mul,abs_of_pos (inv_pos.mpr hp),ha,mul_one,one_div]

lemma Lines.units (h : Lines q S) :
    System (fun i => (Real.sqrt q)⁻¹ • h.vec i) (1/q) :=
  unitFromScaled h.qgt h.norm h.critical.angle

def space (x : ι → Vec d) : Submodule ℝ (Eucl d) :=
  (Submodule.span ℝ (Set.range x)).map (toCoord d).symm.toLinearMap

lemma space_dim (x : ι → Vec d) : finrank ℝ (space x) = (columns x).rank := by
  rw [space,LinearEquiv.finrank_map_eq,Matrix.rank_eq_finrank_span_cols]
  rfl

def inSpace (x : ι → Vec d) (i : ι) : space x :=
  ⟨(toCoord d).symm (x i),Submodule.mem_map.mpr
    ⟨x i,Submodule.subset_span (Set.mem_range_self i),rfl⟩⟩

def inSpan (x : ι → Vec d) (i : ι) : Vec (finrank ℝ (space x)) :=
  toCoord _ ((stdOrthonormalBasis ℝ (space x)).repr (inSpace x i))

lemma ip_coord (u w : Eucl d) : ip (toCoord d u) (toCoord d w) = ⟪u,w⟫ := by
  rw [PiLp.inner_apply]
  simp only [scalar_inner]
  rfl

lemma inSpan_ip (x : ι → Vec d) (i j : ι) :
    ip (inSpan x i) (inSpan x j) = ip (x i) (x j) := by
  rw [inSpan,inSpan,ip_coord,LinearIsometryEquiv.inner_map_map]
  change ⟪(toCoord d).symm (x i),(toCoord d).symm (x j)⟫ = _
  rw [← ip_coord,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma System.inSpan (h : System x a) : System (Geometry.inSpan x) a := by
  refine ⟨h.angle,fun i => ?_,fun i j hne => ?_⟩
  · rw [inSpan_ip,h.unit]
  rw [inSpan_ip,h.equi i j hne]

lemma cap_choose (d : ℕ) : (d+1).choose 2 = Gerzon.Bounds.cap d := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm]
  rfl

theorem System.fullRank (h : System x a)
    (hn : Gerzon.Bounds.cap (d-1) < Fintype.card ι) :
    (columns x).rank = d := by
  have hs := h.inSpan.absolute
  rw [space_dim,cap_choose] at hs
  exact Gerzon.Bounds.full_span (by simpa using (columns x).rank_le_card_height) hs hn

theorem System.fullSpan (h : System x a)
    (hn : Gerzon.Bounds.cap (d-1) < Fintype.card ι) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hs := h.fullRank hn
  rw [Matrix.rank_eq_finrank_span_cols] at hs
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact hs

lemma realDimension (hd : p*p = d+2) : (p:ℝ)^2 = (d:ℝ)+2 := by
  rw [sq]
  exact_mod_cast hd

end Gerzon.Geometry
end

noncomputable section
namespace Gerzon.Geometry
open Finset Gerzon.Threshold
open scoped Classical

lemma Lines.fullSpan {p d k : ℕ} {S : Finset (Symm d)}
    (hp : 3 ≤ p) (h : Lines (p:ℝ) S) (hc : S.card + k = (d+1).choose 2)
    (hs : k ≤ limit p) : Submodule.span ℝ (Set.range h.vec) = ⊤ := by
  have hd : p*p = d+2 := by simpa only [sq] using (show p^2 = d+2 by exact_mod_cast h.dim)
  have hk := Gerzon.Bounds.L_lt_d hp
  have he : limit p = Gerzon.Bounds.L p := rfl
  have he' : Gerzon.Bounds.d p = d := by unfold Gerzon.Bounds.d; omega
  rw [← he,he'] at hk
  have hbig : Gerzon.Bounds.cap (d-1) < Fintype.card S := by
    rw [Fintype.card_coe,Gerzon.Bounds.cap_prev]
    rw [cap_choose,Gerzon.Bounds.cap_expand] at hc
    have := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
    rw [Nat.mul_one] at this
    omega
  have hm := h.units.fullSpan hbig
  refine top_unique ?_
  rw [← hm]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
end Gerzon.Geometry
end

/-! The two-distance corollary. The distinguished pole orients every
other line uniquely. Its affine section is a set of ordinary real vectors. -/
noncomputable section
open Finset Gerzon.Threshold
open scoped Classical
namespace Gerzon.Geometry.Two
set_option maxHeartbeats 550000
variable {r p k : ℕ} {q : ℝ} {S T : Finset (Vec r)}

def Allowed (q : ℝ) (z : ℝ) := z = 1/(q+1) ∨ z = -1/(q-1)
def Good (q : ℝ) (S : Finset (Vec r)) :=
  (∀ z ∈ S, ip z z = 1) ∧ ∀ z ∈ S, ∀ w ∈ S, z ≠ w → Allowed q (ip z w)

def pole (q : ℝ) (r : ℕ) : Vec (r+1) := Fin.cons (Real.sqrt q) 0
def b (q : ℝ) := Real.sqrt (q-1/q)
def up (q : ℝ) (x : Vec r) : Vec (r+1) := Fin.cons (Real.sqrt q)⁻¹ (b q • x)
def encode (q : ℝ) (S : Finset (Vec r)) :=
  insert (P (pole q r)) (S.image (fun z => P (up q z)))

lemma bpos (h : 1 < q) : 0 < q-1/q := by
  have := (div_lt_one (by linarith : 0 < q)).mpr h
  linarith

lemma pole_ip (x : Vec (r+1)) : ip x (pole q r) = x 0 * Real.sqrt q := by
  rw [ip, Fin.sum_univ_succ]
  simp [pole]

lemma tip (hq : 1 < q) (x : Vec r) : ip (up q x) (pole q r) = 1 := by
  have h : 0 < q := by linarith
  rw [pole_ip]
  simp [up, (Real.sqrt_pos_of_pos h).ne']

lemma ip_up (hq : 1 < q) (x y : Vec r) :
    ip (up q x) (up q y) = 1/q + (q-1/q) * ip x y := by
  rw [ip, Fin.sum_univ_succ]
  simp only [up,Fin.cons_zero,Fin.cons_succ]
  change (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ + ip (b q • x) (b q • y) = _
  rw [ip_scale,← mul_inv,Real.mul_self_sqrt (by linarith : 0 ≤ q),one_div]
  have hb : b q * b q = q-1/q := Real.mul_self_sqrt (bpos hq).le
  rw [hb,one_div]

lemma unit (hq : 1 < q) (x : Vec r) : ip (up q x) (up q x) = q ↔ ip x x = 1 := by
  rw [ip_up hq]
  have := bpos hq
  constructor
  · intro e
    apply mul_left_cancel₀ this.ne'
    linarith
  intro e
  rw [e,mul_one]
  ring

lemma signs {w : ℝ} : w^2 = 1 ↔ w = 1 ∨ w = -1 := by
  constructor
  · intro h
    have : (w-1)*(w+1) = 0 := by linarith
    rcases mul_eq_zero.mp this with e|e <;> [left; right] <;> linarith
  rintro (rfl|rfl) <;> norm_num

lemma pairs (hq : 1 < q) (x y : Vec r) :
    ip (up q x) (up q y)^2 = 1 ↔ Allowed q (ip x y) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q+1 := by linarith
  have hd := (bpos hq).ne'
  rw [signs,ip_up hq,Allowed]
  have hpos : 1/q + (q-1/q)*(1/(q+1)) = 1 := by field_simp; ring
  have hneg : 1/q + (q-1/q)*(-1/(q-1)) = -1 := by field_simp; ring
  constructor
  · rintro (e|e)
    · left; apply mul_left_cancel₀ hd; linarith only [e,hpos]
    · right; apply mul_left_cancel₀ hd; linarith only [e,hneg]
  rintro (e|e)
  · left; rwa [e]
  · right; rwa [e]

lemma pinj (hq : 1 < q) : Function.Injective (fun x : Vec r => P (up q x)) := by
  have h0 : 0 < q := by linarith
  have hb : 0 < b q := Real.sqrt_pos_of_pos (bpos hq)
  intro x y he
  funext i
  have h := congrFun he s(0,i.succ)
  simp only [entryP,up, Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul] at h
  exact mul_left_cancel₀ hb.ne' (mul_left_cancel₀ (by positivity : (Real.sqrt q)⁻¹ ≠ 0) h)

lemma separate (hq : 1 < q) (x : Vec r) : P (pole q r) ≠ P (up q x) := by
  intro he
  have h := congrFun he s(0,0)
  simp only [entryP,pole,up, Fin.cons_zero,← mul_inv,
    Real.mul_self_sqrt (by linarith : 0 ≤ q)] at h
  have := bpos hq
  rw [one_div] at this
  linarith

lemma encode_mem (hq : 1 < q) (x : Vec r) : P (up q x) ∈ encode q S ↔ x ∈ S := by
  rw [encode,mem_insert,or_iff_right (Ne.symm (separate hq x))]
  constructor
  · intro hm
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    rwa [← pinj hq he]
  exact mem_image_of_mem _

lemma encode_card (hq : 1 < q) (S : Finset (Vec r)) : (encode q S).card = S.card+1 := by
  rw [encode,card_insert_of_not_mem,card_image_of_injective _ (pinj hq)]
  intro he
  obtain ⟨x,_,hx⟩ := mem_image.mp he
  exact separate hq x hx.symm

lemma line_pair {x y : Vec (r+1)} (hq : 1 < q) (hx : ip x x = q) (hy : ip y y = q) :
    g q (P x) (P y) = 0 ↔ ip x y ^ 2 = 1 := by
  rw [g,frob_P,trP,trP,hx,hy,← sq,div_self (pow_ne_zero 2 (by linarith : q ≠ 0)),sub_eq_zero]

lemma lifting (hq : 1 < q) (hd : q^2 = (↑(r+1 : ℕ) : ℝ)+2) (h : Good q S) :
    Lines q (encode q S) := by
  have hp : ip (pole q r) (pole q r) = q := by
    rw [pole_ip]; simp only [pole,Fin.cons_zero,Real.mul_self_sqrt (by linarith : 0 ≤ q)]
  have hz (x) (hx : x ∈ S) := (unit hq x).mpr (h.1 _ hx)
  have hl : Lines q (S.image (fun x => P (up q x))) := by
    refine ⟨hq,hd,?_,?_⟩
    · intro A ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact ⟨_,hz x hx,rfl⟩
    intro A ha C hc hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    exact (line_pair hq (hz _ hx) (hz _ hy)).mpr ((pairs hq _ _).mpr
      (h.2 _ hx _ hy (fun e => hne (by rw [e]))))
  refine (hl.insert _ hp ?_).2
  intro A ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  rw [g_comm,line_pair hq (hz _ hx) hp,tip hq,one_pow]

lemma down (hq : 1 < q) (x : Vec (r+1)) (he : ip x (pole q r)^2 = 1) :
    ∃ z : Vec r, P (up q z) = P x := by
  have h0 : 0 < q := by linarith
  have ha := (Real.sqrt_pos_of_pos h0).ne'
  have hb : b q ≠ 0 := (Real.sqrt_pos_of_pos (bpos hq)).ne'
  have aux (y : Vec (r+1)) (hy : ip y (pole q r) = 1) : ∃ z : Vec r, up q z = y := by
    refine ⟨fun i => y i.succ / b q,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [pole_ip] at hy
      simp only [up,Fin.cons_zero]
      apply mul_right_cancel₀ ha
      rw [inv_mul_cancel₀ ha,hy]
    simp only [up,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,mul_div_cancel₀ _ hb]
  rcases signs.mp he with ha'|ha'
  · obtain ⟨z,hz⟩ := aux x ha'
    exact ⟨z,congrArg P hz⟩
  · obtain ⟨z,hz⟩ := aux (-x) (by rw [pole_ip] at ha' ⊢; rw [Pi.neg_apply,neg_mul,ha',neg_neg])
    refine ⟨z,?_⟩
    rw [hz]
    funext s
    refine Sym2.ind ?_ s
    intro i j
    simp

lemma decode {U : Finset (Symm (r+1))} (h : Lines q U) (hm : P (pole q r) ∈ U) :
    ∃ S : Finset (Vec r), encode q S = U := by
  have hp : ip (pole q r) (pole q r) = q := by
    rw [pole_ip]; simp only [pole,Fin.cons_zero,Real.mul_self_sqrt (by linarith [h.qgt] : 0 ≤ q)]
  let V := U.erase (P (pole q r))
  have hv (i : V) : ∃ z : Vec r, P (up q z) = i.val := by
    obtain ⟨hn,hv⟩ := mem_erase.mp i.property
    obtain ⟨x,hx,he⟩ := h.repr _ hv
    rw [← he]
    exact down h.qgt x ((line_pair h.qgt hx hp).mp (by rw [he]; exact h.ortho _ hv _ hm hn))
  choose z hz using hv
  refine ⟨univ.image z,?_⟩
  have hE : (univ.image z).image (fun y => P (up q y)) = V := by
    ext a
    constructor
    · intro ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      rw [hz]; exact i.property
    intro ha
    let i : V := ⟨a,ha⟩
    exact mem_image.mpr ⟨z i,mem_image_of_mem _ (mem_univ i),hz i⟩
  rw [encode,hE]
  exact insert_erase hm

lemma encoded_good (h : Lines q (encode q S)) : Good q S := by
  have hn (x) (hx : x ∈ S) : ip (up q x) (up q x) = q := by
    obtain ⟨y,hy,e⟩ := h.repr _ ((encode_mem h.qgt x).mpr hx)
    rw [← trP,← e,trP,hy]
  refine ⟨fun x hx => (unit h.qgt x).mp (hn _ hx),?_⟩
  intro x hx y hy hne
  exact (pairs h.qgt x y).mp ((line_pair h.qgt (hn _ hx) (hn _ hy)).mp
    (h.ortho _ ((encode_mem h.qgt x).mpr hx) _ ((encode_mem h.qgt y).mpr hy)
      (fun e => hne (pinj h.qgt e))))

lemma enc_le (hq : 1 < q) : encode q S ⊆ encode q T ↔ S ⊆ T := by
  constructor
  · exact fun h x hx => (encode_mem hq x).mp (h ((encode_mem hq _).mpr hx))
  exact fun h => insert_subset_insert _ (image_subset_image h)

end Gerzon.Geometry.Two
end
