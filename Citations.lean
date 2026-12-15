import Nine

/-! Theorem 9.1 is a citation in the supplied manuscript. We write down
both branches as one explicit proposition, using prime-power divisibility
for the valuations. We verify its applications, including the comparison
at 33. The other reference needed for these tables is the exclusion in
dimension 47. Neither reference is registered as an axiom. -/
namespace Gerzon.Citations
open Gerzon.Bounds Gerzon.Maximal

def Xu : Prop :=
  ∀ m : ℕ, 0 < m → m % 2 = 0 → ¬ 2^6 ∣ m*(m+1) →
    ((m%3 = 1 ∧ ∀ p : ℕ, Nat.Prime p → 7 ≤ p → p%4=3 → ¬ p^2 ∣ m*(m+1)) ∨
     (m%3 = 0 ∧ 3 ∣ m*(m+1) ∧ ¬ 3^2 ∣ m*(m+1) ∧
        ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p%12 ≠ 1 → ¬ p^2 ∣ m*(m+1))) →
    ¬ TightDesign (2*m+1)

theorem branch1 (hu : Xu) (q : ℕ) (h : xu1 q) : ¬ TightDesign q := by
  obtain ⟨hq,hp,he,h6,h3,hs⟩ := h
  unfold M at h6 hs
  rw [hq]
  refine hu _ hp he (fun hd => h6 (Nat.mod_eq_zero_of_dvd hd)) (.inl ⟨h3,?_⟩)
  intro p _ h7 h4 hd
  rw [sq] at hd
  exact hs p ⟨h7,h4⟩ (Nat.mod_eq_zero_of_dvd hd)

theorem branch2 (hu : Xu) (q : ℕ) (h : xu2 q) : ¬ TightDesign q := by
  obtain ⟨hq,hp,he,h6,h3,h0,h9,hs⟩ := h
  unfold M at h6 h0 h9 hs
  rw [hq]
  refine hu _ hp he (fun hd => h6 (Nat.mod_eq_zero_of_dvd hd))
    (.inr ⟨h3,Nat.dvd_of_mod_eq_zero h0,fun hd => h9 (Nat.mod_eq_zero_of_dvd hd),?_⟩)
  intro p hp' h5 h12 hd
  have ho := (hp'.eq_two_or_odd.resolve_left (by omega))
  rw [sq] at hd
  exact hs p ⟨h5,ho,h12⟩ (Nat.mod_eq_zero_of_dvd hd)

theorem another13 (hu : Xu) : ¬ TightDesign 13 := by
  apply branch2 hu
  unfold xu2
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  exact test_suffices excluded2 (N:=7) (by decide) (by decide) (by decide)

theorem bothTables (h7 : ¬ TightDesign 7) (hu : Xu) :
    (N 47 ≤ 1101 ∧ N 79 ≤ 3118 ∧ N 167 ≤ 13941 ∧ N 439 ≤ 96358 ∧
      N 1087 ≤ 590782 ∧ N 31327 ≤ 490690369 ∧ N 37247 ≤ 693669391 ∧
      N 40399 ≤ 816039478 ∧ N 113567 ≤ 6448731402) ∧
    (Comparison 7 47 75 1127 1101 1126 ∧ Comparison 9 79 116 3159 3118 3158 ∧
      Comparison 13 167 221 14027 13941 14026) :=
  Gerzon.Even.tables h7 (another13 hu) (branch1 hu) (branch2 hu)

theorem concrete33 (hu : Xu) :
    R 33 = 1222 ∧ Comparison 33 1087 1222 591327 590782 591326 :=
  comparison33 (branch1 hu)

end Gerzon.Citations
