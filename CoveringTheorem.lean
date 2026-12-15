import CoveringForms
import CoveringLattice
import Elimination
import Mathlib.Data.Nat.Factorization.Basic

/-! Theorem 10.5. The split basis is given by a surjective coordinate map on
the lattice with kernel p^e Λ. The only arithmetic of the fraction field
needed for the two rectangular mixed tests takes place in ℚ localized at p. -/
noncomputable section
namespace Gerzon.Congruences.Covering
open Matrix
variable {p n d e m s t u q r : ℕ} [hp : Fact p.Prime]

lemma valuation_decomposition (p : ℕ) [hp : Fact p.Prime] (b : ℕ) (hb : b ≠ 0) :
    ∃ c w : localRing p, (b : localRing p) = (p : localRing p) ^ padicValNat p b * c ∧
      c * w = 1 := by
  have hd : p ^ b.factorization p ∣ b := (hp.out.pow_dvd_iff_le_factorization hb).mpr le_rfl
  obtain ⟨z, hz⟩ := hd
  have hn : ¬p ∣ z := by
    intro h
    have h' : p ^ (b.factorization p + 1) ∣ b := by
      rw [pow_succ]
      exact (mul_dvd_mul_left _ h).trans hz.symm.dvd
    have hh := (hp.out.pow_dvd_iff_le_factorization hb).mp h'
    omega
  obtain ⟨w, hw⟩ := unitOfNotDvd p z (by exact_mod_cast hn)
  refine ⟨(z : localRing p), w, ?_, ?_⟩
  · rw [← Nat.factorization_def _ hp.out]
    exact_mod_cast hz
  · simpa only [Int.cast_natCast] using hw

lemma local_cover {a : Fin m ≃ Fin s ⊕ Fin t} {b : ℕ}
    (hb : b ≠ 0) (hexp : padicValNat p b < 2 * e + padicValNat p 2)
    (hcount : n ≤ r + 1 + u)
    (g : Mat m (localRing p)) (v : Fin (r + 1) → VectorD m (localRing p))
    (hg : (g.map (algebraMap (localRing p) ℚ))ᵀ = g.map (algebraMap (localRing p) ℚ))
    (hn : (g.map (algebraMap (localRing p) ℚ)).det ≠ 0)
    (he : ∀ i j, basic (g.map (algebraMap (localRing p) ℚ)) (liftV ℚ (v i)) (liftV ℚ (v j)) ^ 2 =
      (if i = j then (b : ℚ) else 0) + 1)
    (hc : ∀ (i : Fin (r + 1)) (x : VectorD s (localRing p)) (y : VectorD t (localRing p)),
      (p : localRing p) ^ e ∣ (v i ⬝ᵥ injLeft a x) * (v i ⬝ᵥ injRight a y)) :
    min s t * min s t / 9 + n ≤ m * (m + 1) / 2 + u + 1 := by
  let g' := g.map (algebraMap (localRing p) ℚ)
  let H := g'⁻¹
  have hs : Hᵀ = H := by unfold H; rw [transpose_nonsing_inv, show g'ᵀ = g' from hg]
  have hinv : H * g.map (algebraMap (localRing p) ℚ) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨b₀, w, hbb, hbu⟩ := valuation_decomposition p b hb
  obtain ⟨t₀, _, htt, _⟩ := valuation_decomposition p 2 (by decide)
  norm_num only [Nat.cast_ofNat] at htt
  let f := algebraMap (localRing p) ℚ
  have hbf : f b ≠ 0 := by rw [map_natCast]; exact_mod_cast hb
  have hpf : reduction p p = 0 := by rw [map_natCast, ZMod.natCast_self]
  let A := symIndex m
  let B := paired A H (fun i => liftV ℚ (v i)) (f b)
  let P := part H (injLeft (R := localRing p) a) (injLeft a)
  let T := part H (injRight (R := localRing p) a) (injRight a)
  let C := part H (injLeft (R := localRing p) a) (injRight a)
  have hmix : MixedIdentity (reduction p) B P T C (mixedVec a A ℚ) := by
    intro x y x' y'
    exact mixed_pairing a A hs hpf hbb hbu htt hbf hexp v hc x x' y y'
  have hr : ∀ z : VectorD t (localRing p) →ₗ[localRing p] localRing p,
      ∃ y' x', ∀ y, T y y' + C x' y = f (z y) := by
    intro z
    obtain ⟨x', y', h⟩ := inverse_right a hs hinv z
    exact ⟨y', x', fun y => (add_comm _ _).trans (h y)⟩
  obtain ⟨ℓ, hsmall, hlarge⟩ := mixedFromInverse (localData p) (Pi.basisFun _ _)
    (Pi.basisFun _ _) hmix (inverse_left a hinv) hr
  have he' : ∀ i j, basic g' (liftV ℚ (v i)) (liftV ℚ (v j)) ^ 2 =
      (if i = j then f b else 0) + 1 := by rw [map_natCast]; exact he
  refine covering_from_mixed_products hbf (localInjective p) rfl hcount B
    (columns A (fun i => liftV ℚ (v i)) g') (evaluation A (fun i => liftV ℚ (v i)))
    (evaluation_columns A hg he') ?_ hsmall hlarge
  intro i j
  exact (pairing_columns A hs hg hinv hbf he' i j).trans
    (pairing_columns A hs hg hinv hbf he' i 0).symm

def inLocal (p : ℕ) [Fact p.Prime] (A : IntMat m m) : Mat m (localRing p) :=
  A.map (Int.castRingHom (localRing p))

def fromLocal (p : ℕ) [Fact p.Prime] (A : IntMat m m) : Mat m ℚ :=
  (inLocal p A).map (algebraMap (localRing p) ℚ)

lemma rational_local (p : ℕ) [Fact p.Prime] (A : IntMat m m) :
    fromLocal p A = A.map (Int.castRingHom ℚ) := by
  ext i j
  simp [fromLocal, inLocal]

def scaled_column (M : IntMat m n) (w : localRing p) (i : Fin n) :
    VectorD m (localRing p) := fun j => w * (M j i : localRing p)

lemma scaled_cast (M : IntMat m n) (w : localRing p) (i : Fin n) :
    liftV ℚ (scaled_column M w i) =
      algebraMap (localRing p) ℚ w • (M.map (Int.castRingHom ℚ))ᵀ i := by
  ext j
  simp [liftV, scaled_column]

lemma scaled_basic (A : IntMat m m) (M : IntMat m n) (w : localRing p)
    {δ : ℤ} (hw : (δ : localRing p) * w = 1) (G : IntMat n n)
    (hM : Mᵀ * A * M = δ ^ 2 • G) (i j : Fin n) :
    basic (fromLocal p A) (liftV ℚ (scaled_column M w i)) (liftV ℚ (scaled_column M w j)) =
      (G i j : ℚ) := by
  let f := Int.castRingHom ℚ
  have he : ((Mᵀ * A * M).map f) i j = (δ : ℚ) ^ 2 * (G i j : ℚ) := by
    rw [hM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp [f]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc] at he
  have hw' : (δ : ℚ) * algebraMap (localRing p) ℚ w = 1 := by
    simpa using congrArg (algebraMap (localRing p) ℚ) hw
  rw [basic, scaled_cast, scaled_cast, rational_local, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change _ * (_ * ((Mᵀ.map f * (A.map f * M.map f)) i j)) = _
  rw [he]
  calc
    _ = ((δ : ℚ) * algebraMap (localRing p) ℚ w) ^ 2 * (G i j : ℚ) := by ring
    _ = _ := by rw [hw', one_pow, one_mul]

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
variable {p n d e m s t u q : ℕ} [hp : Fact p.Prime]

def inEither {A : Type} [Zero A] (a : Fin m ≃ Fin s ⊕ Fin t) (z : Fin m → A) : Prop :=
  (∀ i, z (a.symm (Sum.inl i)) = 0) ∨ (∀ j, z (a.symm (Sum.inr j)) = 0)

omit hp in
lemma mixed_divisibility {R : Type} [CommRing R] (a : Fin m ≃ Fin s ⊕ Fin t)
    (p' : R) (z : Fin m → R) (z₀ : Fin m → ZMod (p ^ e))
    (hz : inEither a z₀) (hc : ∀ i, z₀ i = 0 → p' ^ e ∣ z i)
    (x : VectorD s R) (y : VectorD t R) :
    p' ^ e ∣ (z ⬝ᵥ injLeft a x) * (z ⬝ᵥ injRight a y) := by
  rcases hz with hl | hr
  · apply dvd_mul_of_dvd_left
    apply Finset.dvd_sum
    intro i _
    cases h : a i with
    | inl j => exact dvd_mul_of_dvd_left (hc i (by simpa [← h] using hl j)) _
    | inr j =>
      change p' ^ e ∣ z i * Sum.elim x (0 : VectorD t R) (a i)
      simp [h]
  · apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro i _
    cases h : a i with
    | inl j =>
      change p' ^ e ∣ z i * Sum.elim (0 : VectorD s R) y (a i)
      simp [h]
    | inr j => exact dvd_mul_of_dvd_left (hc i (by simpa [← h] using hr j)) _

lemma gram_matrix (W : RealMat d n) (hq : 3 ≤ q)
    (hdiag : ∀ i, Wᵀ i ⬝ᵥ Wᵀ i = (q : ℝ))
    (hoff : ∀ i j, i ≠ j → Wᵀ i ⬝ᵥ Wᵀ j = 1 ∨ Wᵀ i ⬝ᵥ Wᵀ j = -1) :
    ∃ G : IntMat n n, G.map (Int.castRingHom ℝ) = Wᵀ * W ∧ Gᵀ = G ∧
      ∀ i j, (G i j : ℚ) ^ 2 = (if i = j then ((q ^ 2 - 1 : ℕ) : ℚ) else 0) + 1 := by
  have hG (i j : Fin n) : ∃ z : ℤ, (z : ℝ) = Wᵀ i ⬝ᵥ Wᵀ j ∧
      (z : ℚ) ^ 2 = (if i = j then ((q ^ 2 - 1 : ℕ) : ℚ) else 0) + 1 := by
    by_cases he : i = j
    · subst j
      refine ⟨q, by simp [hdiag], ?_⟩
      rw [if_pos rfl, Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2)]
      simp
    rw [if_neg he]
    rcases hoff i j he with h | h
    · exact ⟨1, by simp [h], by norm_num⟩
    · exact ⟨-1, by simp [h], by norm_num⟩
  choose G hG₁ hG₂ using hG
  refine ⟨Matrix.of G, ?_, ?_, hG₂⟩
  · ext i j
    exact hG₁ i j
  · ext i j
    exact Int.cast_injective (α := ℝ)
      ((hG₁ j i).trans ((dotProduct_comm _ _).trans (hG₁ i j).symm))

set_option maxHeartbeats 900000 in
/-- Theorem 10.5 for real vectors. The ambient dimension may exceed the
actual span dimension. Oddness of q is not needed in this proof. -/
theorem covering_real (W : RealMat d n) (hq : 3 ≤ q)
    (hdiag : ∀ i, Wᵀ i ⬝ᵥ Wᵀ i = (q : ℝ))
    (hoff : ∀ i j, i ≠ j → Wᵀ i ⬝ᵥ Wᵀ j = 1 ∨ Wᵀ i ⬝ᵥ Wᵀ j = -1)
    (he : 0 < e) (hexp : padicValNat p (q ^ 2 - 1) < 2 * e + padicValNat p 2)
    (L : ResidueBasis W p e (s + t))
    (I : Finset (Fin n)) (hcount : n ≤ I.card + u)
    (hc : ∀ j ∈ I, inEither (s := s) (t := t) finSumFinEquiv.symm (L.coord (generator W j))) :
    min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1 := by
  obtain ⟨G, hg, hgs, hge⟩ := gram_matrix W hq hdiag hoff
  obtain ⟨U, Y, Z, hk, hpresent, hz⟩ := presentation_matrices he hg L
  obtain ⟨M, δ, hδ, hM, hdvd⟩ := lifted_coordinates he G U Y Z hpresent
  have hn := lifted_nonsingular hgs hp.out.two_le hδ hM hk
  have hdim := lifted_dimension W hg hn
  have hprod : (s + t) * (s + t + 1) ≤ d * (d + 1) :=
    Nat.mul_le_mul hdim (Nat.succ_le_succ hdim)
  suffices hmain : min s t * min s t / 9 + n ≤ (s + t) * (s + t + 1) / 2 + u + 1 by omega
  cases hi : I.card with
  | zero => exact empty_cover rfl (by omega)
  | succ r =>
    let F : Fin (r + 1) ≃ ↥I := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, hi])
    let j : Fin (r + 1) → Fin n := fun i => (F i).val
    have hj : Function.Injective j := fun _ _ h => F.injective (Subtype.ext h)
    obtain ⟨w, hw⟩ := unitOfNotDvd p δ hδ
    let A := Uᵀ * G * U
    let v := fun i => scaled_column M w (j i)
    let a : Fin (s + t) ≃ Fin s ⊕ Fin t := finSumFinEquiv.symm
    have hb : q ^ 2 - 1 ≠ 0 := by
      have : 2 ≤ q ^ 2 := by nlinarith
      omega
    refine local_cover (a := a) (r := r) hb hexp (by omega) (inLocal p A) v ?_ ?_ ?_ ?_
    · change (fromLocal p A)ᵀ = fromLocal p A
      have ha : Aᵀ = A := by
        unfold A
        rw [transpose_mul, transpose_mul, transpose_transpose, hgs, Matrix.mul_assoc]
      rw [rational_local]
      exact congrArg (fun B : IntMat (s + t) (s + t) => B.map (Int.castRingHom ℚ)) ha
    · change (fromLocal p A).det ≠ 0
      rw [rational_local]
      change (A.map (fun z : ℤ => (z : ℚ))).det ≠ 0
      rw [← Int.cast_det]
      exact_mod_cast hn
    · intro i i'
      have h := scaled_basic A M w hw G (scaled_gram hgs U M δ hM) (j i) (j i')
      change basic (fromLocal p A) (liftV ℚ (v i)) (liftV ℚ (v i')) ^ 2 = _
      unfold v
      simp only [h, hge, hj.eq_iff]
    · intro i x y
      refine mixed_divisibility a (p : localRing p) (v i) (L.coord (generator W (j i)))
        (hc _ (F i).property) ?_ x y
      intro k hk
      have hd := hdvd k (j i) (hz (j i) k hk)
      change (p : localRing p) ^ e ∣ w * (M k (j i) : localRing p)
      apply dvd_mul_of_dvd_right
      obtain ⟨c, hc'⟩ := hd
      exact ⟨c, by rw [hc']; simp⟩

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering

lemma real_cover_bound {s t d n u : ℕ}
    (h : min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1) :
    ((min s t : ℕ) : ℝ) ^ 2 / 9 + n ≤ (d : ℝ) * (d + 1) / 2 + u + 2 := by
  have hh : 2 * (min s t * min s t) + 18 * n ≤
      9 * (d * (d + 1)) + 18 * u + 36 := by omega
  have hx : 2 * (((min s t : ℕ) : ℝ) * min s t) + 18 * (n : ℝ) ≤
      9 * (d * ((d : ℝ) + 1)) + 18 * u + 36 := by exact_mod_cast hh
  linarith only [hx]

lemma tails {d ε : ℝ} (h : 0 < ε) (hd : 1 ≤ d) (hd' : 6 / ε ≤ d) :
    d / 2 + 2 ≤ ε / 2 * d ^ 2 := by
  have he := (div_le_iff₀ h).mp hd'
  linarith only [hd, mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ d)]

/-- In §11 the estimate for the number outside a union of two blocks
holds uniformly over all admissible moduli and all choices of the summands. -/
theorem outside_eventually {d n : ℕ → ℕ}
    (hd : ∀ A : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → A ≤ d i)
    (hn : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → (1/2 - ε) * (d i : ℝ) ^ 2 ≤ n i) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → ∀ (s t u : ℕ) (θ : ℝ), 0 ≤ θ →
      θ * d i ≤ s → θ * d i ≤ t →
      min s t * min s t / 9 + n i ≤ d i * (d i + 1) / 2 + u + 1 →
      (θ ^ 2 / 9 - ε) * (d i : ℝ) ^ 2 ≤ u := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hd (max 1 (6 / ε))
  obtain ⟨N₂, h₂⟩ := hn (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun i hi s t u θ ht hs ht' h => ?_⟩
  have hmin : θ * d i ≤ ((min s t : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hs ht'
  have hm := pow_le_pow_left₀ (by positivity) hmin 2
  obtain ⟨hd₁, hd₂⟩ := max_le_iff.mp (h₁ i (by omega))
  linarith only [real_cover_bound h, hm, tails hε hd₁ hd₂, h₂ i (by omega)]

/-- Explicit quantifiers for s,t=d/2+o(d), u=o(d²). -/
theorem balanced_eventually {d n s t u : ℕ → ℕ}
    (hd : ∀ A : ℝ, ∃ N : ℕ, ∀ i, N ≤ i → A ≤ d i)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i →
      (1/2 - ε) * d i ≤ s i ∧ (1/2 - ε) * d i ≤ t i ∧ (u i : ℝ) ≤ ε * (d i : ℝ) ^ 2)
    (h : ∀ i, min (s i) (t i) * min (s i) (t i) / 9 + n i ≤
      d i * (d i + 1) / 2 + u i + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → (n i : ℝ) ≤ (17/36 + ε) * (d i : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hd (max 1 (6 / ε))
  obtain ⟨N₂, h₂⟩ := hb (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun i hi => ?_⟩
  obtain ⟨hs, ht, hu⟩ := h₂ i (by omega)
  have hmin : (1/2 - ε/4) * d i ≤ ((min (s i) (t i) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hs ht
  have hm := mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg (α := ℝ) (d i))
  obtain ⟨hd₁, hd₂⟩ := max_le_iff.mp (h₁ i (by omega))
  linarith only [real_cover_bound (h i), hm, tails hε hd₁ hd₂, hu,
    sq_nonneg (((min (s i) (t i) : ℕ) : ℝ) - (d i : ℝ) / 2),
    mul_nonneg hε.le (sq_nonneg (d i : ℝ))]

end Gerzon.Congruences.Covering

namespace Gerzon.Congruences.Covering
open Matrix
variable {p n d e s t u q : ℕ} {W : RealMat d n}

/-- The submodule p^e Λ and the two free factors of the residue quotient. -/
def multiples (W : RealMat d n) (p e : ℕ) : Submodule ℤ (lattice W) :=
  LinearMap.range ((p : ℤ) ^ e • (LinearMap.id : lattice W →ₗ[ℤ] lattice W))

abbrev SplitEquiv (W : RealMat d n) (p e s t : ℕ) :=
  (lattice W ⧸ multiples W p e) ≃ₗ[ℤ]
    (Fin s → ZMod (p ^ e)) × (Fin t → ZMod (p ^ e))

def concatenate (A : Type) [AddCommGroup A] (s t : ℕ) :
    ((Fin s → A) × (Fin t → A)) ≃ₗ[ℤ] (Fin (s + t) → A) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin t) ℤ A).symm.trans
    (LinearEquiv.funCongrLeft ℤ A finSumFinEquiv.symm)

def quotientBasis (L : SplitEquiv W p e s t) : ResidueBasis W p e (s + t) where
  coord := (L.trans (concatenate _ s t)).toLinearMap.comp (multiples W p e).mkQ
  onto := (L.trans (concatenate _ s t)).surjective.comp (multiples W p e).mkQ_surjective
  kernel := by
    intro x hx
    have hz : (multiples W p e).mkQ x = 0 :=
      (L.trans (concatenate _ s t)).injective (hx.trans (map_zero _).symm)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, hy.symm⟩

lemma quotient_cover (L : SplitEquiv W p e s t) (x : lattice W)
    (h : (L ((multiples W p e).mkQ x)).1 = 0 ∨ (L ((multiples W p e).mkQ x)).2 = 0) :
    inEither (s := s) (t := t) finSumFinEquiv.symm ((quotientBasis L).coord x) := by
  let a := L ((multiples W p e).mkQ x)
  change inEither (s := s) (t := t) finSumFinEquiv.symm (concatenate (ZMod (p ^ e)) s t a)
  have ha (i : Fin (s + t)) : concatenate (ZMod (p ^ e)) s t a i =
      Sum.elim a.1 a.2 ((finSumFinEquiv : Fin s ⊕ Fin t ≃ Fin (s + t)).symm i) := rfl
  rcases h with hl | hr
  · left
    intro i
    rw [ha, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact congrFun hl i
  · right
    intro j
    rw [ha, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact congrFun hr j

/-- Theorem 10.5 directly on Λ/p^eΛ, using chosen coordinates for the two
free summands. Their direct sum is represented by the binary product. -/
theorem covering_quotient [Fact p.Prime] (W : RealMat d n) (hq : 3 ≤ q)
    (hdiag : ∀ i, Wᵀ i ⬝ᵥ Wᵀ i = (q : ℝ))
    (hoff : ∀ i j, i ≠ j → Wᵀ i ⬝ᵥ Wᵀ j = 1 ∨ Wᵀ i ⬝ᵥ Wᵀ j = -1)
    (he : 0 < e) (hexp : padicValNat p (q ^ 2 - 1) < 2 * e + padicValNat p 2)
    (L : SplitEquiv W p e s t) (I : Finset (Fin n)) (hcount : n ≤ I.card + u)
    (hc : ∀ j ∈ I, (L ((multiples W p e).mkQ (generator W j))).1 = 0 ∨
      (L ((multiples W p e).mkQ (generator W j))).2 = 0) :
    min s t * min s t / 9 + n ≤ d * (d + 1) / 2 + u + 1 :=
  covering_real W hq hdiag hoff he hexp (quotientBasis L) I hcount
    (fun j hj => quotient_cover _ _ (hc j hj))

end Gerzon.Congruences.Covering
