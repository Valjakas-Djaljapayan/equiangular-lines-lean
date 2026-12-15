import Maximal
import SpanRigid

/-! Specialization to the whole span, the unrestricted-angle plateau,
and the density count. -/
noncomputable section
namespace Gerzon.Maximal
open Finset Gerzon.Geometry Gerzon.Bounds Gerzon.SpanBounds
open scoped Classical
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] {m n p k : ℕ} {v : ι → Vec m}

theorem rankLower (hp : 3 ≤ p) (hn : ∀ i, ip (v i) (v i) = (p:ℝ))
    (he : ∀ i j, i ≠ j → ip (v i) (v j)^2=1)
    (hc : Fintype.card ι + k = D p) (hk : k < d p) : d p ≤ (columns v).rank := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hl := (unitFromScaled hp' (fun i => by rw [inSpan_ip,hn] : ∀ i, ip (inSpan v i) (inSpan v i) = (p:ℝ))
    (fun i j hne => by rw [inSpan_ip,he i j hne])).absolute
  rw [space_dim,cap_choose] at hl
  by_contra! h
  have hh := hl.trans (cap_mono (show (columns v).rank ≤ d p-1 by omega))
  rw [cap_prev] at hh
  rw [D,cap_expand] at hc
  have h1 := Nat.mul_le_mul_left (d p) (show 1 ≤ d p by omega)
  rw [Nat.mul_one] at h1
  omega

lemma count_real (hp : 3 ≤ p) :
    (D p:ℝ) = (d p:ℝ)*((p:ℝ)^2-1)/2 := by
  have h2 : D p * 2 = d p * (d p+1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self (d p)).two_dvd
  have hD : (D p:ℝ)*2 = (d p:ℝ)*(d p+1:ℝ) := by exact_mod_cast h2
  rw [realDimension (dim_eq hp)]
  linarith only [hD]

def margin : ℕ := 10^30 + 2

lemma spanFrame (hp : 101 ≤ p) (hn : ∀ i, ip (v i) (v i) = (p:ℝ))
    (he : ∀ i j, i ≠ j → ip (v i) (v j)^2=1)
    (hc : Fintype.card ι + k = D p) (hk : k + margin*p ≤ p*p) :
    Frame p k (d p) ((p:ℝ)^2-1) (Fintype.card ι)
      (p*((p:ℝ)^2-1)/2) ((Fintype.card ι:ℝ)+((p:ℝ)^2-1)) v := by
  have hp' : 3 ≤ p := by omega
  have hc' : (Fintype.card ι:ℝ) + k = D p := by exact_mod_cast hc
  have h₁ := realDimension (dim_eq hp')
  have h₂ := count_real hp'
  have h₃ : k ≤ p^2 := by rw [sq]; omega
  refine ⟨⟨?_,Nat.cast_nonneg _,by exact_mod_cast h₃,by linarith only [h₁],
    rfl,by linarith only [hc',h₂],rfl,rfl⟩,rfl,hn,he⟩
  exact_mod_cast (by omega : 100 ≤ p)

theorem spanDimension (hp : 101 ≤ p) (hn : ∀ i, ip (v i) (v i) = (p:ℝ))
    (he : ∀ i j, i ≠ j → ip (v i) (v j)^2=1)
    (hc : Fintype.card ι + k = D p) (hk : k + margin*p ≤ p*p)
    (hs : (columns v).rank ≤ 2*(p*p)) : (columns v).rank = d p := by
  have hd := dim_eq (p:=p) (by omega)
  have hr : k + 10^30*p ≤ d p := by unfold margin at hk; omega
  have hh : (10:ℝ)^30*p ≤ (d p:ℝ) - k := by
    rw [le_sub_iff_add_le',add_comm]
    have he' : 10^30*p + k ≤ d p := by omega
    exact_mod_cast he'
  have hs' : ((columns v).rank:ℝ) ≤ 2*(p:ℝ)^2 := by rw [sq]; exact_mod_cast hs
  have h := spanFrame hp hn he hc hk
  exact le_antisymm (h.rigid hs' hh (d p) rfl)
    (rankLower (by omega) hn he hc (by omega))

/- Use orthonormal coordinates intrinsic to the span so uniqueness is equality
of the sets of added lines with that span fixed. -/
theorem ambient_large (hp : 3*margin+101 ≤ p) (ho : p%2=1)
    (hn : ∀ i, ip (v i) (v i) = (p:ℝ)) (he : ∀ i j, i ≠ j → ip (v i) (v j)^2=1)
    (hc : Fintype.card ι + k = D p) (hk : k ≤ L p)
    (hs : (columns v).rank ≤ Gerzon.Bounds.R p) :
    (columns v).rank = d p ∧
    ∃! T, Completes p (univ.image fun i => P (inSpan v i)) T := by
  obtain ⟨hb,hl⟩ := span_threshold hp
  have hr := spanDimension (by omega) hn he hc (by omega) (hs.trans hb)
  have h₀ : 3 ≤ p := by omega
  have h1 : Critical p (inSpan v) := by
    refine ⟨by exact_mod_cast (by omega : 1<p), ?_,fun i => ?_,fun i j hne => ?_⟩
    · rw [space_dim,hr]; exact realDimension (dim_eq h₀)
    · rw [inSpan_ip,hn]
    rw [inSpan_ip,he i j hne]
  obtain ⟨hS,hcS⟩ := h1.projective
  exact ⟨hr,completion h₀ ho hS (k := k) (by rw [hcS,space_dim,hr,cap_choose]; exact hc) hk⟩

theorem interval_large_gap (hp : 3*margin+101 ≤ p) (ho : p%2=1)
    (hm : m ≤ Gerzon.Bounds.R p) (hC : Cited m) (hex : N (d p) < D p) :
    N m ≤ D p - L p - 1 := by
  by_contra! h
  obtain ⟨x,α,hx⟩ := realizes m
  obtain ⟨rfl,hu⟩ := Interval.large (hC x).1 (hC x).2 hx (by omega) ho hm
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hu
  obtain ⟨hn,he⟩ := scaledSystem (by exact_mod_cast (by omega : 1<p)) hx
  let y := fun i => Real.sqrt p • x i
  have hR : (columns y).rank ≤ Gerzon.Bounds.R p :=
    (by simpa using (columns y).rank_le_card_height : (columns y).rank ≤ m).trans hm
  obtain ⟨hr,_⟩ := ambient_large hp ho hn he (k := D p-N m)
    (by rw [Fintype.card_fin]; omega) (by omega) hR
  exact hex.ne (span_tight (by omega) ho hn he hr (by rw [Fintype.card_fin]; omega))

def intervalOK (p : ℕ) : Prop :=
  p%2=1 ∧ ∀ m, d p ≤ m → m ≤ Gerzon.Bounds.R p →
    N m ≤ D p - 503*(p*p)/1000 - 1

def ExclusionNV : Prop :=
  ∀ m : ℕ, 0 < m → m%2=0 → m%8 ≠ 0 → m%3=1 →
    (∀ a : ℕ, Nat.Prime a → 3 ≤ a → ¬ a*a ∣ m*(m+1)) →
    N (d (2*m+1)) < D (2*m+1)

open Gerzon.Sieve

/-- A lower bound proportional to Y for the good odd parameters below Y.
Constants deliberately allow discarding the entire finite initial segment. -/
theorem density (hC : ∀ m, Cited m) (hNV : ExclusionNV) :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, Y ≤ 384 * ((range Y).filter intervalOK).card := by
  let A := 3*margin+101
  refine ⟨192*(A+1024),?_⟩
  intro Y hY
  let X := Y/24
  let T := good X \ range A
  have hx : 1024 ≤ X := by unfold X; omega
  have hh : X ≤ 4*T.card + 4*A := by
    have hb := good_count X
    have ht := card_le_card_sdiff_add_card (s := good X) (t := range A)
    rw [card_range] at ht
    unfold T
    omega
  let f : ℕ → ℕ := fun j => 24*j+21
  have hfi : Function.Injective f := by intro a b h; unfold f at h; omega
  have hi : T.image f ⊆ (range Y).filter intervalOK := by
    intro p h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hg,ha⟩ := mem_sdiff.mp hj
    have hj' := mem_range.mp (mem_sdiff.mp hg).1
    have hlo : A ≤ j := by simpa using ha
    obtain ⟨he,h8,h3,hs⟩ := progression hx hg
    have hn := hNV (12*j+10) (by omega) (by omega) h8 h3 hs
    rw [← he] at hn
    have hp : 3*margin+101 ≤ f j := by change A ≤ 24*j+21; omega
    have ho : f j%2=1 := by unfold f; omega
    refine mem_filter.mpr ⟨mem_range.mpr ?_,ho,?_⟩
    · unfold f; unfold X at hj'; omega
    intro m _ hm
    have hmain := interval_large_gap hp ho hm (hC m) hn
    rwa [L, if_neg (show ¬f j < 101 by omega)] at hmain
  have hh' := card_le_card hi
  rw [card_image_of_injective _ hfi] at hh'
  unfold X at hh
  omega

end Gerzon.Maximal
end
