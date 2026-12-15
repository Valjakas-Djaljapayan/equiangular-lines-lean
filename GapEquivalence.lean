import DenseBound
import Maximal
import Neumann
import CoveringWindow

/-! §11.1 and Proposition 11.2 for the maximum over real vectors in
every ambient dimension. The window is taken in the actual span. -/
noncomputable section
namespace Gerzon.Gap
open Gerzon.Geometry Gerzon.Congruences Module Filter

/-- The orthonormal coordinates of the original vectors span the new space. -/
theorem inSpanSpans {d n : ℕ} (x : Fin n → Vec d) :
    Submodule.span ℝ (Set.range (Geometry.inSpan x)) = ⊤ := by
  have hs : Submodule.span ℝ (Set.range (inSpace x)) = ⊤ := by
    apply Submodule.map_injective_of_injective (space x).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    conv_rhs => rw [space, Submodule.map_span, ← Set.range_comp]
    rfl
  let e : space x ≃ₗ[ℝ] Vec (finrank ℝ (space x)) :=
    (stdOrthonormalBasis ℝ (space x)).repr.toLinearEquiv.trans (toCoord _)
  change Submodule.span ℝ (Set.range (e.toLinearMap ∘ inSpace x)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, hs, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

/-- Passing to the actual span and embedding by zero padding preserve
both the number of vectors and the specified common cosine. -/
theorem spanAtAngle {d n : ℕ} {a : ℝ} :
    (∃ x : Fin n → Vec d, System x a) ↔
    ∃ r ≤ d, ∃ y : Fin n → Vec r, System y a ∧ Submodule.span ℝ (Set.range y) = ⊤ := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨finrank ℝ (space x), ?_, Geometry.inSpan x, hx.inSpan, inSpanSpans x⟩
    rw [space_dim]
    simpa using (columns x).rank_le_card_height
  · rintro ⟨r, hr, y, hy, _⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    let z : Fin n → Vec (r + s) := fun i => Fin.append (y i) (fun _ : Fin s => 0)
    have hz (i j : Fin n) : ip (z i) (z j) = ip (y i) (y j) := by
      unfold ip z
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    exact ⟨z, hy.angle, fun i => by rw [hz, hy.unit],
      fun i j hij => by rw [hz, hy.equi i j hij]⟩

theorem ambientIff (d n : ℕ) : Maximal.attainable d n ↔ ambient actualSystem d n := by
  constructor
  · rintro ⟨x, a, hx⟩
    obtain ⟨r, hr, y, hy, hs⟩ := spanAtAngle.mp ⟨x, hx⟩
    exact ⟨r, hr, y, a, hy, hs⟩
  · rintro ⟨r, hr, y, a, hy, hs⟩
    obtain ⟨x, hx⟩ := spanAtAngle.mpr ⟨r, hr, y, hy, hs⟩
    exact ⟨x, a, hx⟩

lemma attained (d : ℕ) : ambient actualSystem d (Maximal.N d) :=
  (ambientIff d _).mp (Maximal.realizes d)

lemma maximum (d n : ℕ) (h : ambient actualSystem d n) : n ≤ Maximal.N d := by
  obtain ⟨x, a, hx⟩ := (ambientIff d n).mpr h
  simpa using Maximal.lower hx

theorem largest_eq : largestFamily = Maximal.N :=
  funext fun d => le_antisymm (maximum d _ (largest_attained d))
    (largest_bound d _ (attained d))

/-- The two formulations of the conjecture are equivalent unconditionally. -/
theorem strictGap :
    (limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop < 1 / 2) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ d₀ : ℕ, ∀ d, d₀ ≤ d →
      (Maximal.N d : ℝ) ≤ (1 / 2 - ε) * (d : ℝ) ^ 2 := by
  rw [limsup_iff_global Maximal.N attained maximum]
  constructor
  · rintro ⟨ε, hε, d₀, h⟩
    exact ⟨ε, hε, d₀, fun d hd => h d _ hd (attained d)⟩
  · rintro ⟨ε, hε, d₀, h⟩
    refine ⟨ε, hε, d₀, fun d n hd hs => le_trans ?_ (h d hd)⟩
    exact_mod_cast maximum d n hs

/-- The asymptotic upper bound follows directly from the finite absolute bound. -/
theorem limsupUpper :
    limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop ≤ 1 / 2 := by
  have hlower : IsCoboundedUnder (· ≤ ·) atTop
      (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) :=
    isCoboundedUnder_le_of_le _ (x := (0 : ℝ)) (by intro i; positivity)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hK, hεK⟩ := reciprocal_witness hε
  apply limsup_le_of_le hlower
  apply eventually_atTop.mpr
  refine ⟨K, fun d hd => ?_⟩
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hCap : 2 * Maximal.N d ≤ d * (d + 1) := by
    have hu := Maximal.absolute d
    unfold Bounds.cap at hu
    omega
  have hc : 2 * (Maximal.N d : ℝ) ≤ (d : ℝ) * (d + 1) := by exact_mod_cast hCap
  have hleft := hεK.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd : (K : ℝ) ≤ d) hε.le)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right hleft hd'.le]

private theorem limsupLower {c : ℝ}
    (h : ∀ d₀ : ℕ, ∃ d ≥ d₀, c * (d : ℝ) ^ 2 ≤ (Maximal.N d : ℝ)) :
    c ≤ limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) := by
    refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    apply eventually_atTop.mpr
    refine ⟨1, fun d hd => ?_⟩
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast ambient_square_bound (attained d)
  by_contra! hf
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hf hb)
  obtain ⟨d, hd, hn⟩ := h (d₀ + 1)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact (not_lt.mpr hn) ((div_lt_iff₀ (by positivity)).mp (hd₀ d (by omega)))

/-- De Caen's cited construction, expressed as a family of actual real systems,
gives the stated lower endpoint. Here d + 1 = 3 * 2^(2*t - 1). -/
theorem limsupDeCaen
    (construct : ∀ t : ℕ, 1 ≤ t → Maximal.attainable (3 * 2 ^ (2 * t - 1) - 1)
      (2 * (2 ^ (2 * t - 1)) ^ 2)) :
    2 / 9 ≤ limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop := by
  apply limsupLower
  intro d₀
  let t := d₀ + 1
  let a := 2 ^ (2 * t - 1)
  let d := 3 * a - 1
  have ha : 2 * t - 1 < a := Nat.lt_two_pow_self
  have hd : d₀ ≤ d := by unfold d; unfold t at ha; omega
  have hn : 2 * a ^ 2 ≤ Maximal.N d :=
    maximum d _ ((ambientIff d _).mp (construct t (by unfold t; omega)))
  have hs : d * d ≤ (3 * a) * (3 * a) :=
    Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
  have hℕ : 2 * d ^ 2 ≤ 9 * Maximal.N d := by nlinarith
  have hℝ : 2 * (d : ℝ) ^ 2 ≤ 9 * (Maximal.N d : ℝ) := by exact_mod_cast hℕ
  exact ⟨d, hd, by linarith⟩

/-- Arbitrarily large tight endpoints force equality at the upper endpoint. -/
theorem limsupTight
    (ht : ∀ d₀ : ℕ, ∃ d ≥ d₀, Maximal.N d = Bounds.cap d) :
    limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop = 1 / 2 := by
  apply le_antisymm limsupUpper
  apply limsupLower
  intro d₀
  obtain ⟨d, hd, he⟩ := ht (d₀ + 1)
  have hℕ : d ^ 2 ≤ 2 * Maximal.N d := by rw [sq, he, Bounds.cap_expand]; omega
  have hℝ : (d : ℝ) ^ 2 ≤ 2 * (Maximal.N d : ℝ) := by exact_mod_cast hℕ
  exact ⟨d, by omega, by linarith⟩

/- The systems outside this dense range already satisfy the needed uniform bound. -/
private def dense (d n : ℕ) := 4 * d ≤ n ∧ d * d ≤ 5 * n

private theorem denseToGlobal
    (h : globalGap (fun d n => actualSystem d n ∧ dense d n)) :
    globalGap actualSystem := by
  obtain ⟨K, d₀, hK, hall⟩ := h
  refine ⟨K, d₀ + 16, hK, ?_⟩
  rintro d n hd ⟨r, hr, hs⟩
  by_cases hdense : dense r n
  · exact hall d n (by omega) ⟨r, hr, hs, hdense⟩
  have hsmall : 4 * n ≤ d * d := by
    unfold dense at hdense
    have hsq := Nat.mul_le_mul hr hr
    have hlarge := Nat.mul_le_mul_right d (show 16 ≤ d by omega)
    omega
  have h₁ := Nat.mul_le_mul_right (d * d) hK
  have h₂ := Nat.mul_le_mul_left K hsmall
  rw [← Nat.mul_assoc, Nat.mul_comm K 4, Nat.mul_assoc] at h₂
  rw [← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc]
  omega

/-- Proposition 11.2 uses the angle bound only in the dense range. -/
theorem windowOfDense
    (bound : ∀ {m n p : ℕ} {x : Fin n → Vec m}, 3 ≤ p → p % 2 = 1 →
      System x (1 / (p : ℝ)) → (29 ≤ n → 4 * (m - 1) ≤ n) → m * m ≤ 5 * n →
      n ≤ Bounds.D p) :
    (limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop < 1 / 2) ↔
    realWindowGap prescribedSystem := by
  rw [limsup_iff_global Maximal.N attained maximum, global_real_iff, window_real_iff]
  constructor
  · refine global_to_window ?_
    rintro q d n ⟨x, h, hs⟩
    exact ⟨x, _, h, hs⟩
  intro hw
  apply denseToGlobal
  apply window_to_global (C := fun q d n => prescribedSystem q d n ∧ dense d n)
  · rintro d n ⟨⟨x, a, hx, hspan⟩, hd⟩ hn
    obtain ⟨q, hq, ho, rfl⟩ := OddAngle.oddReciprocal hx hn
    exact ⟨q, hq, ho, ⟨x, hx, hspan⟩, hd⟩
  · rintro q d n m hq ho ⟨⟨x, hx, _⟩, h₄, h₅⟩ hm _
    have hu := bound hq ho hx (fun _ => by omega) h₅
    have hm' : Bounds.d q = m := by unfold Bounds.d; omega
    rw [Bounds.D, Bounds.cap, hm'] at hu
    omega
  · exact fun q d n hq _ hc => prescribed_trace q d n hq hc.1
  obtain ⟨E, q₀, he, hall⟩ := hw
  exact ⟨E, q₀, he, fun q d n hq₀ hq ho hc => hall q d n hq₀ hq ho hc.1⟩

/-- Proposition 11.2, with the actual maximum, actual spans and no external inputs. -/
theorem window :
    (limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop < 1 / 2) ↔
    realWindowGap prescribedSystem :=
  windowOfDense Dense.bound

/-- The same equivalence, with the quantifiers over real unit vectors exposed. -/
theorem windowExplicit :
    (limsup (fun d : ℕ => (Maximal.N d : ℝ) / (d : ℝ) ^ 2) atTop < 1 / 2) ↔
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ q₀ : ℕ, ∀ q d n : ℕ, q₀ ≤ q → q % 2 = 1 →
      ∀ x : Fin n → Vec d, System x (1 / (q : ℝ)) → Submodule.span ℝ (Set.range x) = ⊤ →
      Bounds.d q ≤ d → (d : ℝ) ≤ (1 + η) * Bounds.d q →
      (n : ℝ) ≤ (1 - η) * Bounds.D q := by
  rw [window]
  have hD (q : ℕ) :
      (Bounds.D q : ℝ) = (Bounds.d q : ℝ) * ((Bounds.d q : ℝ) + 1) / 2 := by
    have hℕ : Bounds.D q * 2 = Bounds.d q * (Bounds.d q + 1) :=
      Nat.div_mul_cancel (Nat.even_mul_succ_self (Bounds.d q)).two_dvd
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    exact_mod_cast hℕ
  constructor
  · rintro ⟨η, hη, hη', q₀, h⟩
    refine ⟨η, hη, hη', max q₀ 3, ?_⟩
    intro q d n hq ho x hx hs hl hu
    rw [hD]
    exact h q d n (by omega) (by omega) ho ⟨x, hx, hs⟩ _
      (Maximal.dim_eq (by omega)) hl hu
  rintro ⟨η, hη, hη', q₀, h⟩
  refine ⟨η, hη, hη', q₀, ?_⟩
  rintro q d n hq₀ hq ho ⟨x, hx, hs⟩ m hm hl hu
  have he : m = Bounds.d q := by unfold Bounds.d; omega
  subst m
  rw [← hD]
  exact h q d n hq₀ ho x hx hs hl hu

section Span
open Gerzon.Bounds Gerzon.Maximal
variable {m n p k : ℕ} {x : Fin n → Vec m}

/-- Scaling the unit vectors to squared norm p preserves their actual span. -/
private lemma scaledRank (hp : 3 ≤ p) (hs : Submodule.span ℝ (Set.range x) = ⊤) :
    (columns fun i => Real.sqrt p • x i).rank = m := by
  let y := fun i => Real.sqrt p • x i
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hy : Submodule.span ℝ (Set.range y) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h := Submodule.smul_mem (Submodule.span ℝ (Set.range y)) (Real.sqrt p)⁻¹
      (Submodule.subset_span (Set.mem_range_self i))
    unfold y at h
    rwa [inv_smul_smul₀ (Real.sqrt_pos.mpr hp').ne'] at h
  rw [Matrix.rank_eq_finrank_span_cols]
  change finrank ℝ (Submodule.span ℝ (Set.range y)) = m
  rw [hy, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- §11.2 (i)–(iii). The stated bound on the actual dimension suffices
throughout, including when uniqueness of completion is asserted. -/
theorem spanConsequences (hp : 3 * margin + 101 ≤ p) (ho : p % 2 = 1)
    (hx : System x (1 / (p : ℝ))) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (hm : m ≤ 2 * (p * p)) (hc : n + k = D p) :
    (k ≤ L p → m = d p ∧ ∃! T, Completes p (project p x) T) ∧
    (L p < k → k + margin * p ≤ p * p → m = d p) ∧
    (d p < m → p * p < k + margin * p) := by
  have hp' : 3 ≤ p := by omega
  have hr := scaledRank hp' hs
  obtain ⟨hn, he⟩ := scaledSystem (by exact_mod_cast (show 1 < p by omega)) hx
  have rigidity (hk : k + margin * p ≤ p * p) : m = d p := by
    rw [← hr]
    exact spanDimension (by omega) hn he (k := k) (by rw [Fintype.card_fin, hc])
      hk (hr.le.trans hm)
  refine ⟨?_, fun _ => rigidity, ?_⟩
  · intro hk
    have hl := (span_threshold hp).2
    have hdim := rigidity (by omega)
    refine ⟨hdim, unitCompletion hp' ho (k := k) ?_ hx ?_ hk⟩
    · rw [hdim, dim_eq hp']
    rw [Fintype.card_fin, hdim]
    exact hc
  intro hd
  exact lt_of_not_ge fun hk => hd.ne (rigidity hk).symm

end Span
end Gerzon.Gap
end
