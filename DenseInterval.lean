import DenseBound
import Neumann

/-! §8.2. Angle localization on the stated intervals, with the reciprocal
angle and the required upper bounds proved from the representative vectors.
Endpoint impossibility is the only premise in the resulting gap estimates. -/
noncomputable section
namespace Gerzon.Maximal
open Gerzon.Bounds Gerzon.Geometry
variable {ι : Type} [Fintype ι] {m p : ℕ} {x : ι → Vec m} {α : ℝ}

private lemma intervalInputs (x : ι → Vec m)
    (h4 : 4*m ≤ Fintype.card ι) (h5 : m*m ≤ 5*Fintype.card ι) :
    Interval.Neumann x ∧ Interval.Balla x := by
  let e := (Fintype.equivFin ι).symm
  have indexed (a : ℝ) (h : System x a) : System (x ∘ e) a :=
    ⟨h.angle,fun i => h.unit _,fun i j hij =>
      h.equi _ _ (fun he => hij (e.injective he))⟩
  constructor
  · intro a h hn
    exact OddAngle.oddReciprocal (indexed a h) hn
  · intro q hq ho h
    have ht := Dense.bound hq ho (indexed _ h) (fun _ => by omega) h5
    exact ht.trans (le_max_left _ _)

private lemma largeInput {n : ℕ} (hp : 19 ≤ p) (hm : m ≤ Gerzon.Bounds.R p)
    (hn : D p-L p ≤ n) : 4*m ≤ n ∧ m*m ≤ 5*n := by
  have hR : 12 ≤ Gerzon.Bounds.R p+2 := by rw [R_expand]; omega
  have hu := (interval_bounds hp).2.2
  have hl := L_lt_d (by omega : 3 ≤ p)
  unfold d at hl
  have h1 := Nat.mul_le_mul_left (Gerzon.Bounds.R p) hR
  rw [Nat.mul_comm _ 12] at h1
  have h2 := Nat.mul_le_mul hm (show m ≤ Gerzon.Bounds.R p+2 by omega)
  omega

theorem angleLarge (h : System x α) (hp : 19 ≤ p) (ho : p%2=1)
    (hm : m ≤ Gerzon.Bounds.R p) (hn : D p-L p ≤ Fintype.card ι) :
    α=1/(p:ℝ) ∧ Fintype.card ι ≤ D p := by
  obtain ⟨h4,h5⟩ := largeInput hp hm hn
  obtain ⟨hN,hB⟩ := intervalInputs x h4 h5
  exact Interval.large hN hB h hp ho hm hn

theorem angleSmall (h : System x α)
    (hm : (p=7 ∧ m ≤ 75) ∨ (p=9 ∧ m ≤ 116) ∨ (p=13 ∧ m ≤ 221))
    (hn : D p-1 ≤ Fintype.card ι) :
    α=1/(p:ℝ) ∧ Fintype.card ι ≤ D p := by
  have hb : 4*m ≤ Fintype.card ι ∧ m*m ≤ 5*Fintype.card ι := by
    rcases hm with ⟨rfl,hm⟩ | ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · have := sq_mono hm
      rw [show D 7=1128 by decide] at hn
      omega
    · have := sq_mono hm
      rw [show D 9=3160 by decide] at hn
      omega
    · have := sq_mono hm
      rw [show D 13=14028 by decide] at hn
      omega
  obtain ⟨hN,hB⟩ := intervalInputs x hb.1 hb.2
  exact Interval.small hN hB h hm hn

theorem intervalOne (hp : 19 ≤ p) (ho : p%2=1) (hm : m ≤ Gerzon.Bounds.R p)
    (hex : N (d p) < D p) : N m ≤ D p - 2 := by
  by_contra! hn
  obtain ⟨x,a,hx⟩ := realizes m
  obtain ⟨y,hy⟩ := truncate hx (by omega : D p - 1 ≤ N m)
  have hlim := (L_bounds (by omega : 3 ≤ p) ho).1
  obtain ⟨rfl,_⟩ := angleLarge hy hp ho hm (by rw [Fintype.card_fin]; omega)
  exact hex.ne (oneTilt (by omega) ho hm hy)

theorem intervalSmall
    (hm : (p=7 ∧ m ≤ 75) ∨ (p=9 ∧ m ≤ 116) ∨ (p=13 ∧ m ≤ 221))
    (hex : N (d p) < D p) : N m ≤ D p - 2 := by
  by_contra! hn
  obtain ⟨x,a,hx⟩ := realizes m
  obtain ⟨y,hy⟩ := truncate hx (by omega : D p - 1 ≤ N m)
  obtain ⟨rfl,_⟩ := angleSmall hy hm (by rw [Fintype.card_fin])
  have hR : m ≤ Gerzon.Bounds.R p := by
    rcases hm with ⟨rfl,hm⟩ | ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · exact hm.trans (by decide)
    · exact hm.trans (by decide)
    · exact hm.trans (by decide)
  exact hex.ne (oneTilt (by omega) (by omega) hR hy)

theorem intervalStrong (hp : 3*margin+101 ≤ p) (ho : p%2=1)
    (hm : m ≤ Gerzon.Bounds.R p) (hex : N (d p) < D p) :
    N m ≤ D p - L p - 1 := by
  by_contra! h
  obtain ⟨x,a,hx⟩ := realizes m
  obtain ⟨rfl,hu⟩ := angleLarge hx (by omega : 19 ≤ p) ho hm
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hu
  obtain ⟨hn,he⟩ := scaledSystem (by exact_mod_cast (by omega : 1<p)) hx
  let y := fun i => Real.sqrt p • x i
  have hR : (columns y).rank ≤ Gerzon.Bounds.R p :=
    (by simpa using (columns y).rank_le_card_height : (columns y).rank ≤ m).trans hm
  obtain ⟨hr,_⟩ := ambient_large hp ho hn he (k := D p-N m)
    (by rw [Fintype.card_fin]; omega) (by omega) hR
  exact hex.ne (span_tight (by omega) ho hn he hr (by rw [Fintype.card_fin]; omega))

end Gerzon.Maximal
