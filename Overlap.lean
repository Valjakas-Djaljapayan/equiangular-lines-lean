import UniqueTheorem

/-! First part of Corollary 5.2. Equality of unit rank-one projectors
is equality of unoriented lines. A shared subsystem is specified by
a finite set of indices of the first system and membership in the second. -/
noncomputable section
open Finset Gerzon.Geometry
namespace Gerzon.Uniqueness

variable {d : ℕ} {ι κ : Type} {q : ℝ} {x : ι → Vec d} {z : κ → Vec d}

lemma different_line {v y : Vec d} (hv : ip v v = 1) (hy : ip y y = 1)
    (hne : P v ≠ P y) : |ip v y| < 1 := by
  let t := ip v y
  have he : ∑ i, (v i-t*y i)^2 = 1-t^2 := by
    have ha (i : Fin d) : (v i-t*y i)^2 = v i*v i - 2*t*(v i*y i)+t^2*(y i*y i) := by ring
    simp_rw [ha,sum_add_distrib,sum_sub_distrib,← mul_sum]
    change ip v v - 2*t*ip v y + t^2*ip y y = 1-t^2
    rw [hv,hy]
    unfold t
    ring
  have hp : 0 ≤ 1-t^2 := he ▸ sum_nonneg fun i _ => sq_nonneg _
  have hs : t^2 < 1 := by
    by_contra! h
    have hsq : t^2=1 := by linarith
    rw [hsq,sub_self] at he
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ univ) => sq_nonneg (v i-t*y i))).mp he
    have hw (i : Fin d) : v i=t*y i :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hh i (mem_univ i)))
    apply hne
    funext u
    induction u using Sym2.inductionOn with
    | _ a b =>
      rw [entryP,entryP,hw,hw,show t*y a*(t*y b)=t^2*(y a*y b) by ring,hsq,one_mul]
  exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, one_pow]; exact hs)

lemma tight_span [Fintype ι] (h : System x (1/q)) (hx : Fintype.card ι = (d+1).choose 2) :
    Submodule.span ℝ (Set.range (fun i => P (x i))) = ⊤ := by
  apply h.independent.span_eq_top_of_card_eq_finrank'
  simpa only [Symm,Module.finrank_fintype_fun_eq_card,Sym2.card,Fintype.card_fin] using hx

theorem overlap [Fintype ι] [Fintype κ] (hq : 11 ≤ q) (hd : (d : ℝ) ≤ q^2)
    (h : System x (1/q)) (g : System z (1/q))
    (hx : Fintype.card ι = (d+1).choose 2) (hz : Fintype.card κ = (d+1).choose 2)
    (s : Finset ι) (hs : ∀ i ∈ s, ∃ j, P (x i) = P (z j))
    (hn : (Fintype.card ι : ℝ) - s.card < (q-1)*(q^2-1)) :
    Set.range (fun i => P (x i)) = Set.range (fun j => P (z j)) := by
  classical
  have hsub : Set.range (fun j => P (z j)) ⊆ Set.range (fun i => P (x i)) := by
    rintro _ ⟨j,rfl⟩
    by_contra hmem
    have hnew (i : ι) : |ip (x i) (z j)| < 1 :=
      different_line (h.unit i) (g.unit j) (fun he => hmem ⟨i,he⟩)
    have hspan : P (z j) ∈ Submodule.span ℝ (Set.range (fun i => P (x i))) := by
      rw [tight_span h hx]
      exact Submodule.mem_top
    have hl := (uniqueness hq hd h (g.unit j) hnew hspan).1
    have hdis : Disjoint s (exceptional q x (z j)) := by
      apply disjoint_left.mpr
      intro i hi he
      obtain ⟨k,hk⟩ := hs i hi
      have hne : k ≠ j := by rintro rfl; exact hmem ⟨i,hk⟩
      apply (mem_filter.mp he).2
      rw [← g.equi k j hne]
      apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      rw [sq_abs,sq_abs,← frob_P,← frob_P,hk]
    have hc := card_le_univ (s ∪ exceptional q x (z j))
    rw [card_union_of_disjoint hdis] at hc
    have hcr : (s.card : ℝ) + (exceptional q x (z j)).card ≤ Fintype.card ι := by
      exact_mod_cast hc
    linarith
  symm
  apply Set.eq_of_subset_of_card_le hsub
  rw [Set.card_range_of_injective h.independent.injective,
      Set.card_range_of_injective g.independent.injective,hx,hz]
end Gerzon.Uniqueness
