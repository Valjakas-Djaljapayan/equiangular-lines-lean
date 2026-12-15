import Projective

/-! The sign tensor and contraction in §2. Index 0 represents the all-positive row.
The Gram factor for the displayed tensor is √8 times β. -/
noncomputable section
open Module Submodule Finset
open scoped RealInnerProductSpace
namespace Gerzon.Flat.Sharpness
set_option maxHeartbeats 600000

private lemma realProduct (a b : ℝ) : ⟪a,b⟫ = a*b :=
  (show ⟪a,b⟫ = b*a from rfl).trans (mul_comm _ _)

def signs : Fin 8 → Fin 3 → ℝ := ![
  ![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1],
  ![-1,1,1], ![-1,1,-1], ![-1,-1,1], ![-1,-1,-1]]

def signed (i : Fin 8) (x : W) : ℝ :=
  x 0 + signs i 0*x 1 + signs i 1*x 2 + signs i 2*x 3

def character (i : Fin 8) (a : Z) : ℝ :=
  a 0 + signs i 0*a 1 + signs i 1*(a 2 + signs i 0*a 4) +
    signs i 2*(a 3 + signs i 0*a 5 + signs i 1*a 6)

private lemma signSq (i : Fin 8) (j : Fin 3) : signs i j ^ 2 = 1 := by
  fin_cases i <;> fin_cases j <;> simp [signs]

theorem character_raw (i : Fin 8) (x y : W) :
    character i (raw x y) = signed i x * signed i y := by
  simp only [character,signed]
  change x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3 +
    signs i 0*(x 0*y 1+x 1*y 0) +
    signs i 1*((x 0*y 2+x 2*y 0) + signs i 0*(x 1*y 2+x 2*y 1)) +
    signs i 2*((x 0*y 3+x 3*y 0) + signs i 0*(x 1*y 3+x 3*y 1) +
        signs i 1*(x 2*y 3+x 3*y 2)) = _
  linear_combination -x 1*y 1*(signSq i 0) - x 2*y 2*(signSq i 1) - x 3*y 3*(signSq i 2)

private theorem pairSum (a b c d : ℝ) :
    (a+b)*(c+d)+(a-b)*(c-d) = 2*(a*c + b*d) := by ring

private theorem fourSum (a b c d A B C D : ℝ) :
    ((a+b)+(c+d))*((A+B)+(C+D)) + ((a+b)-(c+d))*((A+B)-(C+D)) +
    (((a-b)+(c-d))*((A-B)+(C-D)) + ((a-b)-(c-d))*((A-B)-(C-D))) =
    4*(a*A + b*B + c*C + d*D) := by
  rw [pairSum,pairSum]
  ring

private theorem eightSum (a b c d e f g h : ℝ) :
    a+(b+(c+(d+(e+(f+(g+h)))))) = (a+b+(c+d)) + (e+f+(g+h)) := by
  simp only [add_assoc]

theorem character_inner (a b : Z) :
    ∑ i, character i a * character i b = 8*⟪a,b⟫ := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [eightSum]
  simp only [character,signs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,one_mul,neg_one_mul,← sub_eq_add_neg]
  rw [fourSum,fourSum]
  simp [PiLp.inner_apply,realProduct,Fin.sum_univ_succ]
  ring

theorem signedDiagram (x y a b : W) :
    (∑ i ∈ univ.erase (0 : Fin 8), signed i x*signed i y*(signed i a*signed i b)) -
    (1/7:ℝ)*(signed 0 x*signed 0 y)*(signed 0 a*signed 0 b) = 8*⟪β x y,β a b⟫ := by
  have he := sum_erase_add _ (fun i => signed i x*signed i y*(signed i a*signed i b))
    (mem_univ (0 : Fin 8))
  have h0 (z w : W) : signed 0 z*signed 0 w = ⟪ones,raw z w⟫ := by
    rw [sumRaw]
    simp [signed,total,signs,Matrix.cons_val_two]
  have hsum := character_inner (raw x y) (raw a b)
  simp_rw [character_raw] at hsum
  dsimp only at he
  rw [hsum,h0 x y,h0 a b] at he
  rw [tensor,h0 x y,h0 a b]
  linear_combination he

theorem contraction (x a : W) :
    8*(∑ i, ⟪β x (e i),β a (e i)⟫) = 4*(8*⟪x,a⟫ - 8/7*total x*total a) := by
  have hsum (w : W) (i : Fin 4) : ⟪ones,raw w (e i)⟫ = total w := by
    rw [sumRaw]
    fin_cases i <;> simp [total,e,EuclideanSpace.single_apply]
  have hraw : (∑ i, ⟪raw x (e i), raw a (e i)⟫) = 4*⟪x,a⟫ := by
    simp [raw,e,EuclideanSpace.single_apply,PiLp.inner_apply,realProduct,Fin.sum_univ_succ]
    ring
  simp only [tensor,hsum,sum_sub_distrib,hraw,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end Gerzon.Flat.Sharpness
end
