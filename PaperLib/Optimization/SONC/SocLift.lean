module

public import PaperLib.Optimization.SONC.BinomialSquares
public import PaperLib.Optimization.SONC.HadamardDenom

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Second-Order Cone Lifts for Supported SONC Cones

This module establishes the explicit `k`-block `2 × 2` symmetric positive semidefinite lift
(`Optimization.SONC.HasPsdTwoLift`) and rotated second-order cone lift
(`Optimization.SONC.HasRotatedSOCLift`) for any supported SONC cone
`Optimization.SONC.soncSupportedCone A B₁ B₂`:

- `Optimization.SONC.supportCircuitFamilies`: the finset `C_A(β)` of proper circuit supports
  `T ⊆ A` with `β` in their relative interior.
- `Optimization.SONC.posEvenSupport_soncSupportedPoly_subset`,
  `Optimization.SONC.negSupport_soncSupportedPoly_subset`,
  `Optimization.SONC.circuitFamilies_soncSupportedPoly_subset`: support containment for polynomials
  in `soncSupportedCone A B₁ B₂`.
- `Optimization.SONC.soncSupportedCone_hasPsdTwoLift_of_medSets`: explicit `(S²_+)^k`-lift (and
  `K^k`-lift) of size `k = (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ C_A(β), |M β T \ T|) + 2 * |A| + |B₁|`
  for any choice of odd-denominator, even-numerator-away-from-`β` rational mediated sets
  `(M, v, w, r)`, including `|B₁|` nonnegative slack blocks enforcing `d_β ≥ 0` on `B₁`.
- `Optimization.SONC.soncSupportedCone_exists_hasPsdTwoLift`: unconditional existential lift
  theorem without pre-supplied mediated sets.
- Concrete `Fin 2` benchmarks for the Motzkin cone and a mixed-parity `(A, B₁, B₂)` cone.

## Main declarations

- `Optimization.SONC.supportCircuitFamilies`, `Optimization.SONC.mem_supportCircuitFamilies_iff`.
- `Optimization.SONC.soncSupportedCone_hasPsdTwoLift_of_medSets`,
  `Optimization.SONC.soncSupportedCone_exists_hasPsdTwoLift`.
- `Optimization.SONC.motzkin_supportedCone_hasLift`,
  `Optimization.SONC.mixedParity_supportedCone_hasLift`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Optimization.SONC

open MvPolynomial

/-! ### 1. Circuit Families Supported on `A` and Support Containment -/

section SupportCircuits

variable {σ : Type*}

/-- The family `C_A(β)` of proper circuit supports `T ⊆ A` with `β` in the relative interior of
`T`. -/
noncomputable def supportCircuitFamilies (A : Finset (σ →₀ ℕ))
    (β : σ →₀ ℕ) : Finset (Finset (σ →₀ ℕ)) :=
  @Finset.filter _ (fun T ↦ IsProperCircuitSupport T β) (Classical.decPred _) A.powerset

/-- Definitional formula for `Optimization.SONC.supportCircuitFamilies`. -/
theorem supportCircuitFamilies_def (A : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) :
    supportCircuitFamilies A β =
      @Finset.filter _ (fun T ↦ IsProperCircuitSupport T β) (Classical.decPred _) A.powerset :=
  rfl

/-- Membership characterization for `Optimization.SONC.supportCircuitFamilies`. -/
@[simp, grind =]
theorem mem_supportCircuitFamilies_iff {A : Finset (σ →₀ ℕ)}
    {β : σ →₀ ℕ} {T : Finset (σ →₀ ℕ)} :
    T ∈ supportCircuitFamilies A β ↔ T ⊆ A ∧ IsProperCircuitSupport T β := by
  rw [supportCircuitFamilies, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

/-- For `v ∈ soncSupportedCone A B₁ B₂` with `B₁` and `B₂` avoiding positive even terms outside `A`,
`posEvenSupport (soncSupportedPoly A B₁ B₂ v)` is contained in `A`. -/
theorem posEvenSupport_soncSupportedPoly_subset {A B₁ B₂ : Finset (σ →₀ ℕ)}
    (hB₂ : ∀ β ∈ B₂, ¬EvenExponent β) {v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)}
    (hvB₁ : ∀ β, 0 ≤ v.2.1 β) :
    posEvenSupport (soncSupportedPoly A B₁ B₂ v) ⊆ A := by
  classical
  intro γ hγ
  have hγ' := mem_posEvenSupport_iff.mp hγ
  by_contra hnotA
  have hsup := support_soncSupportedPoly_subset A B₁ B₂ v hγ'.1
  simp only [Finset.mem_union] at hsup
  have hB₂_not : γ ∉ B₂ := fun hmem ↦ hB₂ γ hmem hγ'.2.1
  have hB₁_mem : γ ∈ B₁ := by
    rcases hsup with (hA | hB₁) | hB₂'
    · exact absurd hA hnotA
    · exact hB₁
    · exact absurd hB₂' hB₂_not
  have hcoeff : (soncSupportedPoly A B₁ B₂ v).coeff γ = -v.2.1 ⟨γ, hB₁_mem⟩ := by
    simp [coeff_soncSupportedPoly, hnotA, hB₁_mem, hB₂_not]
  linarith [hγ'.2.2, hvB₁ ⟨γ, hB₁_mem⟩]

/-- For `v` with `v.1 ≥ 0`, `A` all-even, `A ∩ B₁ = ∅`, and `B₂` containing no even exponents,
`negSupport (soncSupportedPoly A B₁ B₂ v)` is contained in `B₁ ∪ B₂`. -/
theorem negSupport_soncSupportedPoly_subset [DecidableEq σ] {A B₁ B₂ : Finset (σ →₀ ℕ)}
    (hA : ∀ α ∈ A, EvenExponent α) (hdisj : Disjoint A B₁)
    (hB₂ : ∀ β ∈ B₂, ¬EvenExponent β) {v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)}
    (hvA : ∀ α, 0 ≤ v.1 α) :
    negSupport (soncSupportedPoly A B₁ B₂ v) ⊆ B₁ ∪ B₂ := by
  intro β hβ
  have hβ' := mem_negSupport_iff.mp hβ
  have hsup := support_soncSupportedPoly_subset A B₁ B₂ v hβ'.1
  simp only [Finset.mem_union] at hsup ⊢
  rcases hsup with (hAmem | hB₁mem) | hB₂mem
  · exfalso
    have hnotB₁ : β ∉ B₁ := Finset.disjoint_left.mp hdisj hAmem
    have hnotB₂ : β ∉ B₂ := fun hmem ↦ hB₂ β hmem (hA β hAmem)
    have hcoeff : (soncSupportedPoly A B₁ B₂ v).coeff β = v.1 ⟨β, hAmem⟩ := by
      simp [coeff_soncSupportedPoly, hAmem, hnotB₁, hnotB₂]
    have hne : (soncSupportedPoly A B₁ B₂ v).coeff β ≠ 0 := mem_support_iff.mp hβ'.1
    have hpos : 0 < (soncSupportedPoly A B₁ B₂ v).coeff β := by
      rw [hcoeff]
      exact lt_of_le_of_ne (hvA ⟨β, hAmem⟩) fun h ↦ hne (by rw [hcoeff, ← h])
    exact hβ'.2 ⟨hA β hAmem, hpos⟩
  · exact Or.inl hB₁mem
  · exact Or.inr hB₂mem

/-- Every circuit family of `f = soncSupportedPoly A B₁ B₂ v` at `β ∈ negSupport f` belongs to
`supportCircuitFamilies A β`. -/
theorem circuitFamilies_soncSupportedPoly_subset [DecidableEq σ] {A B₁ B₂ : Finset (σ →₀ ℕ)}
    (hB₂ : ∀ β ∈ B₂, ¬EvenExponent β) {v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)}
    (hvB₁ : ∀ β, 0 ≤ v.2.1 β) {β : σ →₀ ℕ}
    (hβ : β ∈ negSupport (soncSupportedPoly A B₁ B₂ v)) :
    circuitFamilies (soncSupportedPoly A B₁ B₂ v) β ⊆ supportCircuitFamilies A β := by
  intro T hT
  have hprop := isProperCircuitSupport_of_mem_circuitFamilies hβ hT
  have hTsub := (mem_circuitFamilies_iff.mp hT).1
  exact mem_supportCircuitFamilies_iff.mpr
    ⟨hTsub.trans (posEvenSupport_soncSupportedPoly_subset hB₂ hvB₁), hprop⟩

end SupportCircuits

/-! ### 2. Explicit `(S²_+)^k`-Lift and `K^k`-Lift for `soncSupportedCone` -/

section SocLift

variable {σ : Type*}

private lemma oddMedSet_avoid_and_scale' [DecidableEq σ] {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)} {r : ℕ} (hr : Odd r)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u)
    (heven : ∀ u ∈ M, u ≠ natVecToRat β → ∀ i, ∃ k : ℕ, (r : ℚ) * u i = 2 * k) :
    ∀ u ∈ M \ T.image natVecToRat,
      (∃ γ' : σ →₀ ℕ, (r : ℚ) • ((1 / 2 : ℚ) • v u) = natVecToRat γ') ∧
      (∃ δ' : σ →₀ ℕ, (r : ℚ) • ((1 / 2 : ℚ) • w u) = natVecToRat δ') := by
  have havoid : ¬EvenExponent β → ∀ u ∈ M \ T.image natVecToRat,
      v u ≠ natVecToRat β ∧ w u ≠ natVecToRat β := by
    intro hβodd u hu
    simp only [evenExponent_iff, not_forall] at hβodd
    obtain ⟨i₀, hi₀⟩ := hβodd
    have hpar_2u : ∃ k : ℕ, (r : ℚ) * ((2 : ℚ) • u) i₀ = 2 * k := by
      by_cases huβ : u = natVecToRat β
      · subst huβ; refine ⟨r * β i₀, ?_⟩; simp [natVecToRat_apply]; ring
      · obtain ⟨k, hk⟩ := heven u (Finset.mem_sdiff.mp hu).1 huβ i₀
        refine ⟨2 * k, ?_⟩
        calc (r : ℚ) * ((2 : ℚ) • u) i₀ = 2 * ((r : ℚ) * u i₀) := by simp; ring
          _ = 2 * (2 * k) := by rw [hk]
          _ = 2 * ((2 * k : ℕ) : ℚ) := by push_cast; ring
    have hodd_rβ : Odd (r * β i₀) := hr.mul (Nat.not_even_iff_odd.mp hi₀)
    have hne_side : ∀ (p q : σ →₀ ℚ), p ∈ M → q ∈ M → p ≠ q →
        (2 : ℚ) • u = p + q → p ≠ natVecToRat β := by
      intro p q _ hqM hpq heq hpβ
      have hq_ne : q ≠ natVecToRat β := fun h ↦ hpq (hpβ.trans h.symm)
      obtain ⟨k₂, hk₂⟩ := heven q hqM hq_ne i₀
      obtain ⟨ku, hku⟩ := hpar_2u
      have hsum_q : (r : ℚ) * ((2 : ℚ) • u) i₀ = (r : ℚ) * p i₀ + (r : ℚ) * q i₀ := by
        rw [heq]; simp; ring
      rw [hku, hpβ, natVecToRat_apply, hk₂] at hsum_q
      have heq_nat : 2 * ku = r * β i₀ + 2 * k₂ := by exact_mod_cast hsum_q
      obtain ⟨m, hm⟩ := hodd_rβ
      omega
    have hm := hmed u hu
    exact ⟨hne_side (v u) (w u) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2,
      hne_side (w u) (v u) hm.2.1 hm.1 hm.2.2.1.symm (add_comm (v u) (w u) ▸ hm.2.2.2)⟩
  intro u hu
  have hside : ∀ p : σ →₀ ℚ, p ∈ M → (¬EvenExponent β → p ≠ natVecToRat β) →
      ∃ γ' : σ →₀ ℕ, (r : ℚ) • ((1 / 2 : ℚ) • p) = natVecToRat γ' := fun p hpM hpne ↦ by
    have hev_p : ∀ i, ∃ k : ℕ, (r : ℚ) * p i = 2 * k := fun i ↦ by
      by_cases hpβ : p = natVecToRat β
      · have hβev : EvenExponent β := by_contra fun hnot ↦ hpne hnot hpβ
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (hβev i)
        refine ⟨r * k, ?_⟩
        rw [hpβ, natVecToRat_apply, hk]; push_cast; ring
      · exact heven p hpM hpβ i
    choose k hk using hev_p
    have hk0 : ∀ i, i ∉ p.support → k i = 0 := fun i hi ↦ by
      have h0 := hk i
      rw [Finsupp.notMem_support_iff.mp hi, mul_zero] at h0
      exact_mod_cast (by linarith : (k i : ℚ) = 0)
    refine ⟨Finsupp.onFinset p.support k (fun i hi ↦ by
      by_contra hnot; exact hi (hk0 i hnot)), ?_⟩
    ext i
    simp only [Finsupp.smul_apply, smul_eq_mul, natVecToRat_apply, Finsupp.onFinset_apply]
    have hki := hk i
    calc (r : ℚ) * ((1 / 2 : ℚ) * p i) = ((r : ℚ) * p i) / 2 := by ring
      _ = (2 * (k i : ℚ)) / 2 := by rw [hki]
      _ = (k i : ℚ) := by ring
  have hm := hmed u hu
  exact ⟨hside (v u) hm.1 (fun h ↦ (havoid h u hu).1),
    hside (w u) hm.2.1 (fun h ↦ (havoid h u hu).2)⟩

private lemma scaleRatPoly_psdTwo_sum_mem [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} {M : Finset (σ →₀ ℚ)}
    {v w : (σ →₀ ℚ) → (σ →₀ ℚ)} {r R : ℕ} (hr_odd : Odd r) (hR_odd : Odd R) (hdvd : r ∣ R)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u)
    (heven : ∀ u ∈ M, u ≠ natVecToRat β → ∀ i, ∃ k : ℕ, (r : ℚ) * u i = 2 * k)
    (Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2))
    (hQ : ∀ u ∈ M \ T.image natVecToRat, Q u ∈ ProperCone.psdCone (Fin 2)) :
    ∃ g : MvPolynomial σ ℝ, g ∈ soncCone σ ∧
      scaleRatPoly (R : ℚ) (∑ u ∈ M \ T.image natVecToRat,
        ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) =
        mvToRatPoly g := by
  obtain ⟨k_mul, hk_mul⟩ := hdvd
  have hk_odd : Odd k_mul := by
    have := hR_odd; rw [hk_mul] at this; exact (Nat.odd_mul.mp this).2
  have hnat_vw := oddMedSet_avoid_and_scale' hr_odd hmed heven
  have hterms : ∀ u ∈ M \ T.image natVecToRat, ∃ g₁ : MvPolynomial σ ℝ,
      g₁ ∈ soncCone σ ∧
      scaleRatPoly (R : ℚ)
        (ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) =
        mvToRatPoly g₁ := fun u hu ↦ by
    obtain ⟨⟨γ', hγ'⟩, ⟨δ', hδ'⟩⟩ := hnat_vw u hu
    refine scaleRatPoly_ratQuadraticForm R (Q u) (hQ u hu)
      ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) (k_mul • γ') (k_mul • δ') ?_ ?_
    · rw [hk_mul, Nat.cast_mul, mul_comm (r : ℚ), mul_smul, hγ', ← natVecToRat_nsmul]
    · rw [hk_mul, Nat.cast_mul, mul_comm (r : ℚ), mul_smul, hδ', ← natVecToRat_nsmul]
  let g₁ : (σ →₀ ℚ) → MvPolynomial σ ℝ := fun u ↦
    if h : u ∈ M \ T.image natVecToRat then (hterms u h).choose else 0
  have hg₁_mem : ∀ u ∈ M \ T.image natVecToRat, g₁ u ∈ soncCone σ := fun u hu ↦ by
    dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact (hterms u hu).choose_spec.1
  have hg₁_eq : ∀ u ∈ M \ T.image natVecToRat, scaleRatPoly (R : ℚ)
      (ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) = mvToRatPoly (g₁ u) :=
    fun u hu ↦ by
      dsimp only [g₁]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact (hterms u hu).choose_spec.2
  refine ⟨∑ u ∈ M \ T.image natVecToRat, g₁ u,
    Finset.sum_induction g₁ (· ∈ soncCone σ) (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb)
      zero_mem_soncCone hg₁_mem, ?_⟩
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl hg₁_eq

private def diagZeroSymmTwo (c : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then c else 0)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

private lemma diagZeroSymmTwo_00 (c : ℝ) : (diagZeroSymmTwo c).toMatrix 0 0 = c := rfl

private lemma diagZeroSymmTwo_01 (c : ℝ) : (diagZeroSymmTwo c).toMatrix 0 1 = 0 := rfl

private lemma diagZeroSymmTwo_11 (c : ℝ) : (diagZeroSymmTwo c).toMatrix 1 1 = 0 := rfl

private lemma diagZeroSymmTwo_mem_psdCone {c : ℝ} (hc : 0 ≤ c) :
    diagZeroSymmTwo c ∈ ProperCone.psdCone (Fin 2) := by
  rw [mem_psdCone_fin_two_iff, diagZeroSymmTwo_00, diagZeroSymmTwo_01, diagZeroSymmTwo_11]
  exact ⟨hc, le_rfl, by norm_num⟩

private abbrev LiftCircIdx (σ : Type*) [DecidableEq σ] (A B₁ B₂ : Finset (σ →₀ ℕ))
    (M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ)) :=
  Σ β : ↥(B₁ ∪ B₂), Σ T : ↥(supportCircuitFamilies A β.1),
    ↥(M β.1 T.1 \ T.1.image natVecToRat)

private abbrev LiftIdx (σ : Type*) [DecidableEq σ] (A B₁ B₂ : Finset (σ →₀ ℕ))
    (M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ)) :=
  (LiftCircIdx σ A B₁ B₂ M ⊕ ↥A) ⊕ (↥A ⊕ ↥B₁)

private lemma card_liftIdx [DecidableEq σ] (A B₁ B₂ : Finset (σ →₀ ℕ))
    (M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ)) :
    Fintype.card (LiftIdx σ A B₁ B₂ M) =
      (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
        (M β T \ T.image natVecToRat).card) + 2 * A.card + B₁.card := by
  have hcirc : Fintype.card (LiftCircIdx σ A B₁ B₂ M) =
      ∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
        (M β T \ T.image natVecToRat).card := by
    rw [Fintype.card_sigma, Finset.univ_eq_attach,
      Finset.sum_attach (B₁ ∪ B₂) fun β ↦ Fintype.card (Σ T : ↥(supportCircuitFamilies A β),
        ↥(M β T.1 \ T.1.image natVecToRat))]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Fintype.card_sigma, Finset.univ_eq_attach,
      Finset.sum_attach (supportCircuitFamilies A β) fun T ↦
        Fintype.card ↥(M β T \ T.image natVecToRat)]
    refine Finset.sum_congr rfl fun T _ ↦ Fintype.card_coe _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, hcirc, Fintype.card_coe,
    Fintype.card_coe]
  omega

private noncomputable def liftBlockEquiv [DecidableEq σ] {A B₁ B₂ : Finset (σ →₀ ℕ)}
    {M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ)} {k : ℕ}
    (hk : Fintype.card (LiftIdx σ A B₁ B₂ M) = k) :
    (Fin k → Matrix.SymmFrobenius (Fin 2)) ≃ₗ[ℝ]
      (LiftIdx σ A B₁ B₂ M → Matrix.SymmFrobenius (Fin 2)) :=
  let e : LiftIdx σ A B₁ B₂ M ≃ Fin k := Fintype.equivFinOfCardEq hk
  { toFun := fun X j ↦ X (e j)
    invFun := fun Y i ↦ Y (e.symm i)
    left_inv := fun X ↦ funext fun i ↦ by simp
    right_inv := fun Y ↦ funext fun j ↦ by simp
    map_add' := fun X₁ X₂ ↦ rfl
    map_smul' := fun c X ↦ rfl }

/-- **Explicit `(S²_+)^k`-lift (and `K^k`-lift) for supported SONC cones**: given any family
`(M, v, w, r)` of odd-denominator, even-numerator-away-from-`β` rational mediated sets indexed by
`β ∈ B₁ ∪ B₂` and `T ∈ supportCircuitFamilies A β`, the cone `soncSupportedCone A B₁ B₂` admits
an explicit `k`-block `2 × 2` PSD lift (equivalently a `k`-block rotated second-order cone lift) of
size `k = (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ C_A(β), |M β T \ T|) + 2 |A| + |B₁|`, incorporating `|B₁|`
nonnegative slack blocks enforcing `d_β ≥ 0` on `B₁`. -/
theorem soncSupportedCone_hasPsdTwoLift_of_medSets [DecidableEq σ]
    {A B₁ B₂ : Finset (σ →₀ ℕ)}
    (hA : ∀ α ∈ A, EvenExponent α) (hB₁ : ∀ β ∈ B₁, EvenExponent β) (hdisj : Disjoint A B₁)
    (hB₂ : ∀ β ∈ B₂, ¬EvenExponent β)
    (M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ))
    (v w : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ))
    (r : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → ℕ)
    (hmedSets : ∀ β ∈ B₁ ∪ B₂, ∀ T ∈ supportCircuitFamilies A β,
      0 < r β T ∧ Odd (r β T) ∧
      T.image natVecToRat ⊆ M β T ∧ natVecToRat β ∈ M β T ∧
      (∀ u ∈ M β T \ T.image natVecToRat,
        v β T u ∈ M β T ∧ w β T u ∈ M β T ∧ v β T u ≠ w β T u ∧
        (2 : ℚ) • u = v β T u + w β T u) ∧
      (∀ u ∈ M β T, u ≠ natVecToRat β → ∀ c, ∃ m : ℕ, (r β T : ℚ) * u c = 2 * m)) :
    let k := (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
      (M β T \ T.image natVecToRat).card) + 2 * A.card + B₁.card
    HasPsdTwoLift (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k ∧
    HasRotatedSOCLift (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k := by
  intro k
  let Idx := LiftIdx σ A B₁ B₂ M
  let V := Idx → Matrix.SymmFrobenius (Fin 2)
  let eLin : (Fin k → Matrix.SymmFrobenius (Fin 2)) ≃ₗ[ℝ] V :=
    liftBlockEquiv (card_liftIdx A B₁ B₂ M)
  let getQ : V → (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2) :=
    fun X β T u ↦
      if h : ∃ (hβ : β ∈ B₁ ∪ B₂) (hT : T ∈ supportCircuitFamilies A β)
          (hu : u ∈ M β T \ T.image natVecToRat), True then
        X (Sum.inl (Sum.inl ⟨⟨β, h.choose⟩, ⟨T, h.choose_spec.choose⟩,
          ⟨u, h.choose_spec.choose_spec.choose⟩⟩))
      else 0
  let getE : V → ↥A → Matrix.SymmFrobenius (Fin 2) := fun X α ↦ X (Sum.inl (Sum.inr α))
  let getR : V → ↥A → Matrix.SymmFrobenius (Fin 2) := fun X α ↦ X (Sum.inr (Sum.inl α))
  let getS : V → ↥B₁ → Matrix.SymmFrobenius (Fin 2) := fun X β ↦ X (Sum.inr (Sum.inr β))
  have getQ_add : ∀ X₁ X₂ β T u, getQ (X₁ + X₂) β T u = getQ X₁ β T u + getQ X₂ β T u := by
    intro X₁ X₂ β T u
    by_cases h : ∃ (hβ : β ∈ B₁ ∪ B₂) (hT : T ∈ supportCircuitFamilies A β)
        (hu : u ∈ M β T \ T.image natVecToRat), True
    · simp only [getQ, h, ↓reduceDIte]; rfl
    · simp only [getQ, h, ↓reduceDIte, add_zero]
  have getQ_smul : ∀ (c : ℝ) X β T u, getQ (c • X) β T u = c • getQ X β T u := by
    intro c X β T u
    by_cases h : ∃ (hβ : β ∈ B₁ ∪ B₂) (hT : T ∈ supportCircuitFamilies A β)
        (hu : u ∈ M β T \ T.image natVecToRat), True
    · simp only [getQ, h, ↓reduceDIte]; rfl
    · simp only [getQ, h, ↓reduceDIte, smul_zero]
  have getQ_eq : ∀ X {β} (hβ : β ∈ B₁ ∪ B₂) {T} (hT : T ∈ supportCircuitFamilies A β)
      {u} (hu : u ∈ M β T \ T.image natVecToRat),
      getQ X β T u = X (Sum.inl (Sum.inl ⟨⟨β, hβ⟩, ⟨T, hT⟩, ⟨u, hu⟩⟩)) := by
    intro X β hβ T hT u hu
    have hex : ∃ (hβ : β ∈ B₁ ∪ B₂) (hT : T ∈ supportCircuitFamilies A β)
        (hu : u ∈ M β T \ T.image natVecToRat), True := ⟨hβ, hT, hu, trivial⟩
    dsimp only [getQ]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  have getE_add : ∀ X₁ X₂ α i j,
      (getE (X₁ + X₂) α).toMatrix i j = (getE X₁ α).toMatrix i j + (getE X₂ α).toMatrix i j :=
    fun _ _ _ _ _ ↦ rfl
  have getE_smul : ∀ (c : ℝ) X α i j,
      (getE (c • X) α).toMatrix i j = c * (getE X α).toMatrix i j := fun _ _ _ _ _ ↦ rfl
  have getR_zero : ∀ α i j, (getR 0 α).toMatrix i j = 0 := fun _ _ _ ↦ rfl
  have getR_add : ∀ X₁ X₂ α i j,
      (getR (X₁ + X₂) α).toMatrix i j = (getR X₁ α).toMatrix i j + (getR X₂ α).toMatrix i j :=
    fun _ _ _ _ _ ↦ rfl
  have getR_smul : ∀ (c : ℝ) X α i j,
      (getR (c • X) α).toMatrix i j = c * (getR X α).toMatrix i j := fun _ _ _ _ _ ↦ rfl
  have getS_zero : ∀ β i j, (getS 0 β).toMatrix i j = 0 := fun _ _ _ ↦ rfl
  have getS_add : ∀ X₁ X₂ β i j,
      (getS (X₁ + X₂) β).toMatrix i j = (getS X₁ β).toMatrix i j + (getS X₂ β).toMatrix i j :=
    fun _ _ _ _ _ ↦ rfl
  have getS_smul : ∀ (c : ℝ) X β i j,
      (getS (c • X) β).toMatrix i j = c * (getS X β).toMatrix i j := fun _ _ _ _ _ ↦ rfl
  let P : V →ₗ[ℝ] AddMonoidAlgebra ℝ (σ →₀ ℚ) :=
    { toFun := fun X ↦
        (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
          ∑ u ∈ M β T \ T.image natVecToRat,
            ratQuadraticForm (getQ X β T u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u)) +
        ∑ α : ↥A, AddMonoidAlgebra.single (natVecToRat α.1) ((getE X α).toMatrix 0 0)
      map_add' := fun X₁ X₂ ↦ by
        simp only [getQ_add, ratQuadraticForm_add, Finset.sum_add_distrib, getE_add,
          AddMonoidAlgebra.single_add]
        abel_nf
      map_smul' := fun c X ↦ by
        simp only [getQ_smul, ratQuadraticForm_smul, Finset.smul_sum, getE_smul,
          RingHom.id_apply, smul_add]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← smul_eq_mul c, AddMonoidAlgebra.smul_single] }
  let L₀ : Submodule ℝ V :=
    { carrier := {X |
        (∀ α : ↥A, (getE X α).toMatrix 0 1 = 0 ∧ (getE X α).toMatrix 1 1 = 0) ∧
        (∀ α : ↥A, (getR X α).toMatrix 0 1 = 0 ∧ (getR X α).toMatrix 1 1 = 0) ∧
        (∀ β : ↥B₁, (getS X β).toMatrix 0 1 = 0 ∧ (getS X β).toMatrix 1 1 = 0) ∧
        (∀ α : ↥A, (P X).coeff (natVecToRat α.1) = (getR X α).toMatrix 0 0) ∧
        (∀ β : ↥B₁, -(P X).coeff (natVecToRat β.1) = (getS X β).toMatrix 0 0) ∧
        (∀ γ : σ →₀ ℚ,
          (∀ α ∈ A, natVecToRat α ≠ γ) → (∀ β ∈ B₁, natVecToRat β ≠ γ) →
          (∀ β ∈ B₂, natVecToRat β ≠ γ) → (P X).coeff γ = 0)}
      zero_mem' := by
        refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro α; simp [map_zero, getR_zero]
        · intro β; simp [map_zero, getS_zero]
        · intro γ _ _ _; simp [map_zero]
      add_mem' := by
        rintro X₁ X₂ ⟨hE₁, hR₁, hS₁, hPA₁, hPB₁, hP0₁⟩ ⟨hE₂, hR₂, hS₂, hPA₂, hPB₂, hP0₂⟩
        refine ⟨fun α ↦ ?_, fun α ↦ ?_, fun β ↦ ?_, fun α ↦ ?_, fun β ↦ ?_, fun γ ha hb₁ hb₂ ↦ ?_⟩
        · simp only [getE_add, (hE₁ α).1, (hE₂ α).1, (hE₁ α).2, (hE₂ α).2, add_zero, and_self]
        · simp only [getR_add, (hR₁ α).1, (hR₂ α).1, (hR₁ α).2, (hR₂ α).2, add_zero, and_self]
        · simp only [getS_add, (hS₁ β).1, (hS₂ β).1, (hS₁ β).2, (hS₂ β).2, add_zero, and_self]
        · simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hPA₁ α, hPA₂ α,
            getR_add]
        · simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, neg_add, hPB₁ β,
            hPB₂ β, getS_add]
        · simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            hP0₁ γ ha hb₁ hb₂, hP0₂ γ ha hb₁ hb₂, add_zero]
      smul_mem' := by
        rintro c X ⟨hE, hR, hS, hPA, hPB, hP0⟩
        refine ⟨fun α ↦ ?_, fun α ↦ ?_, fun β ↦ ?_, fun α ↦ ?_, fun β ↦ ?_, fun γ ha hb₁ hb₂ ↦ ?_⟩
        · simp only [getE_smul, (hE α).1, (hE α).2, mul_zero, and_self]
        · simp only [getR_smul, (hR α).1, (hR α).2, mul_zero, and_self]
        · simp only [getS_smul, (hS β).1, (hS β).2, mul_zero, and_self]
        · simp only [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
            hPA α, getR_smul]
        · simp only [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
            ← mul_neg, hPB β, getS_smul]
        · simp only [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
            hP0 γ ha hb₁ hb₂, mul_zero] }
  let π₀ : V →ₗ[ℝ] ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) :=
    { toFun := fun X ↦
        (fun α ↦ (getR X α).toMatrix 0 0,
         fun β ↦ (getS X β).toMatrix 0 0,
         fun β ↦ -(P X).coeff (natVecToRat β.1))
      map_add' := fun X₁ X₂ ↦ by
        ext α
        · exact getR_add X₁ X₂ α 0 0
        · exact getS_add X₁ X₂ α 0 0
        · simp [map_add]; ring
      map_smul' := fun c X ↦ by
        ext α
        · exact getR_smul c X α 0 0
        · exact getS_smul c X α 0 0
        · simp [map_smul] }
  have hlift_psd : HasPsdTwoLift
      (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k := by
    refine ⟨L₀.comap eLin.toLinearMap, π₀.comp eLin.toLinearMap, ?_⟩
    ext val
    constructor
    · intro hval
      rw [SetLike.mem_coe, mem_soncSupportedCone_iff] at hval
      rcases hval with ⟨hvA, hvB₁, hf_mem⟩
      let f := soncSupportedPoly A B₁ B₂ val
      obtain ⟨g, e, hg, he, _, hsum⟩ := (mem_soncCone_iff_decomposition f).mp hf_mem
      have hpos_sub : posEvenSupport f ⊆ A :=
        posEvenSupport_soncSupportedPoly_subset hB₂ hvB₁
      have hneg_sub : negSupport f ⊆ B₁ ∪ B₂ :=
        negSupport_soncSupportedPoly_subset hA hdisj hB₂ hvA
      have hcf_sub : ∀ β ∈ negSupport f, circuitFamilies f β ⊆ supportCircuitFamilies A β :=
        fun β hβ ↦ circuitFamilies_soncSupportedPoly_subset hB₂ hvB₁ hβ
      have hcirc_Q : ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β,
          ∃ Q₀ : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
            (∀ u ∈ M β T \ T.image natVecToRat, Q₀ u ∈ ProperCone.psdCone (Fin 2)) ∧
            mvToRatPoly (g β T) = ∑ u ∈ M β T \ T.image natVecToRat,
              ratQuadraticForm (Q₀ u) ((1 / 2 : ℚ) • v β T u) ((1 / 2 : ℚ) • w β T u) := by
        intro β hβ T hT
        have hβU : β ∈ B₁ ∪ B₂ := hneg_sub hβ
        have hTA : T ∈ supportCircuitFamilies A β := hcf_sub β hβ hT
        have hprop := isProperCircuitSupport_of_mem_circuitFamilies hβ hT
        obtain ⟨hr_pos, hr_odd, hsubM, hβM, hmedM, hevenM⟩ := hmedSets β hβU T hTA
        rcases hg β hβ T hT with h0 | ⟨c, d, hc, hd, hpoly⟩
        · refine ⟨fun _ ↦ 0, fun _ _ ↦ (ProperCone.psdCone (Fin 2)).zero_mem, ?_⟩
          rw [h0, map_zero]
          exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
        · have hcond : ¬EvenExponent β ∨ 0 ≤ d := by
            by_cases hβev : EvenExponent β
            · exact Or.inr (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hβev h] at hd; exact hd.1.le)
            · exact Or.inl hβev
          have hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β) :=
            (circuitPoly_nonneg_iff hprop.1 hc d).mpr (by split_ifs at hd ⊢ <;> exact hd.2)
          have hQ_ex := ((circuitPoly_sobs_equiv hprop hc hcond ⟨hr_pos, hr_odd⟩
            hsubM hβM hmedM hevenM).out 1 3).mp hnonneg
          obtain ⟨Q₀, hQ₀, hpoly_eq⟩ := hQ_ex
          exact ⟨Q₀, hQ₀, hpoly ▸ hpoly_eq⟩
      let Qblk : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2) :=
        fun β T u ↦
          if h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β then
            (hcirc_Q β h.1 T h.2).choose u
          else 0
      let X₀ : V := fun idx ↦ match idx with
        | .inl (.inl ⟨β, T, u⟩) => Qblk β.1 T.1 u.1
        | .inl (.inr α) => diagZeroSymmTwo (if α.1 ∈ posEvenSupport f then e α.1 else 0)
        | .inr (.inl α) => diagZeroSymmTwo (val.1 α)
        | .inr (.inr β) => diagZeroSymmTwo (val.2.1 β)
      have hPX_eq : P X₀ = mvToRatPoly f := by
        have hsum_A : ∑ α : ↥A, AddMonoidAlgebra.single (natVecToRat α.1)
            ((getE X₀ α).toMatrix 0 0) =
            ∑ α ∈ posEvenSupport f, AddMonoidAlgebra.single (natVecToRat α) (e α) := by
          have h1 : ∑ α : ↥A, AddMonoidAlgebra.single (natVecToRat α.1)
              ((getE X₀ α).toMatrix 0 0) =
              ∑ α ∈ A, AddMonoidAlgebra.single (natVecToRat α)
                (if α ∈ posEvenSupport f then e α else 0) := by
            rw [Finset.univ_eq_attach]
            refine Finset.sum_attach A fun α ↦ AddMonoidAlgebra.single (natVecToRat α)
              (if α ∈ posEvenSupport f then e α else 0)
          rw [h1, ← Finset.sum_subset hpos_sub fun α _ hnot ↦ by simp [hnot]]
          exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]
        have hsum_Q : ∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
            ∑ u ∈ M β T \ T.image natVecToRat,
              ratQuadraticForm (getQ X₀ β T u) ((1 / 2 : ℚ) • v β T u)
                ((1 / 2 : ℚ) • w β T u) =
            ∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, mvToRatPoly (g β T) := by
          rw [← Finset.sum_subset hneg_sub fun β hβU hβ_not ↦ Finset.sum_eq_zero fun T hT ↦
              Finset.sum_eq_zero fun u hu ↦ by
                rw [getQ_eq X₀ hβU hT hu]
                have hq0 : Qblk β T u = 0 := by simp [Qblk, hβ_not]
                change ratQuadraticForm (Qblk β T u) _ _ = 0
                rw [hq0, ratQuadraticForm_zero]]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          have hβU : β ∈ B₁ ∪ B₂ := hneg_sub hβ
          rw [← Finset.sum_subset (hcf_sub β hβ) fun T hT hT_not ↦
              Finset.sum_eq_zero fun u hu ↦ by
                rw [getQ_eq X₀ hβU hT hu]
                have hq0 : Qblk β T u = 0 := by simp [Qblk, hT_not]
                change ratQuadraticForm (Qblk β T u) _ _ = 0
                rw [hq0, ratQuadraticForm_zero]]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hTA : T ∈ supportCircuitFamilies A β := hcf_sub β hβ hT
          have hQ_match : ∀ u ∈ M β T \ T.image natVecToRat,
              getQ X₀ β T u = (hcirc_Q β hβ T hT).choose u := fun u hu ↦ by
            rw [getQ_eq X₀ hβU hTA hu]
            change Qblk β T u = (hcirc_Q β hβ T hT).choose u
            dsimp only [Qblk]
            rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
          rw [Finset.sum_congr rfl fun u hu ↦ by rw [hQ_match u hu]]
          exact (hcirc_Q β hβ T hT).choose_spec.2.symm
        calc P X₀
          _ = (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
                ∑ u ∈ M β T \ T.image natVecToRat,
                  ratQuadraticForm (getQ X₀ β T u) ((1 / 2 : ℚ) • v β T u)
                    ((1 / 2 : ℚ) • w β T u)) +
                ∑ α : ↥A, AddMonoidAlgebra.single (natVecToRat α.1)
                  ((getE X₀ α).toMatrix 0 0) := rfl
          _ = (∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, mvToRatPoly (g β T)) +
                ∑ α ∈ posEvenSupport f, AddMonoidAlgebra.single (natVecToRat α) (e α) := by
              rw [hsum_Q, hsum_A]
          _ = mvToRatPoly ((∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, g β T) +
                ∑ α ∈ posEvenSupport f, C (e α) * monomial α 1) := by
              rw [map_add, map_sum, map_sum]
              congr 1
              · exact Finset.sum_congr rfl fun β _ ↦ (map_sum _ _ _).symm
              · exact Finset.sum_congr rfl fun α _ ↦ by
                  rw [map_mul, mvToRatPoly_C, mvToRatPoly_monomial]; simp
          _ = mvToRatPoly f := by rw [← hsum]
      have hdisjAB₂ : Disjoint A B₂ := Finset.disjoint_left.mpr fun x hxA hxB₂ ↦
        hB₂ x hxB₂ (hA x hxA)
      have hdisjB₁B₂ : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x hxB₁ hxB₂ ↦
        hB₂ x hxB₂ (hB₁ x hxB₁)
      have hX₀_L : X₀ ∈ L₀ := by
        refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro α
          rw [hPX_eq, coeff_mvToRatPoly_natVecToRat]
          have hnotB₁ : α.1 ∉ B₁ := Finset.disjoint_left.mp hdisj α.2
          have hnotB₂ : α.1 ∉ B₂ := Finset.disjoint_left.mp hdisjAB₂ α.2
          change (soncSupportedPoly A B₁ B₂ val).coeff α.1 = val.1 α
          simp [coeff_soncSupportedPoly, α.2, hnotB₁, hnotB₂]
        · intro β
          rw [hPX_eq, coeff_mvToRatPoly_natVecToRat]
          have hnotA : β.1 ∉ A := Finset.disjoint_right.mp hdisj β.2
          have hnotB₂ : β.1 ∉ B₂ := Finset.disjoint_left.mp hdisjB₁B₂ β.2
          change -(soncSupportedPoly A B₁ B₂ val).coeff β.1 = val.2.1 β
          simp [coeff_soncSupportedPoly, hnotA, β.2, hnotB₂]
        · intro γ hna hnb₁ hnb₂
          rw [hPX_eq]
          by_cases hnat : ∃ δ : σ →₀ ℕ, natVecToRat δ = γ
          · obtain ⟨δ, rfl⟩ := hnat
            rw [coeff_mvToRatPoly_natVecToRat]
            exact coeff_soncSupportedPoly_of_notMem val
              (fun h ↦ hna δ h rfl) (fun h ↦ hnb₁ δ h rfl) (fun h ↦ hnb₂ δ h rfl)
          · exact coeff_mvToRatPoly_eq_zero_of_forall_ne f fun δ h ↦ hnat ⟨δ, h⟩
      have hX₀_psd : ∀ idx : Idx, X₀ idx ∈ ProperCone.psdCone (Fin 2) := by
        rintro ((⟨⟨β, hβU⟩, ⟨T, hTA⟩, ⟨u, hu⟩⟩ | α) | (α | β))
        · dsimp only [X₀, Qblk]
          by_cases h : β ∈ negSupport f ∧ T ∈ circuitFamilies f β
          · rw [dite_eq_left_of_eq_true (eq_true h)]
            exact (hcirc_Q β h.1 T h.2).choose_spec.1 u hu
          · rw [dite_eq_right_of_eq_false (eq_false h)]
            exact (ProperCone.psdCone (Fin 2)).zero_mem
        · refine diagZeroSymmTwo_mem_psdCone ?_
          split_ifs with hp
          · exact he α.1 hp
          · exact le_rfl
        · exact diagZeroSymmTwo_mem_psdCone (hvA α)
        · exact diagZeroSymmTwo_mem_psdCone (hvB₁ β)
      refine ⟨eLin.symm X₀, ⟨?_, fun i ↦ ?_⟩, ?_⟩
      · simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, eLin.apply_symm_apply] using hX₀_L
      · exact hX₀_psd ((Fintype.equivFinOfCardEq (card_liftIdx A B₁ B₂ M)).symm i)
      · change π₀ (eLin (eLin.symm X₀)) = val
        rw [eLin.apply_symm_apply]
        ext α
        · rfl
        · rfl
        · change -(P X₀).coeff (natVecToRat α.1) = val.2.2 α
          rw [hPX_eq, coeff_mvToRatPoly_natVecToRat]
          have hnotA : α.1 ∉ A := Finset.disjoint_right.mp hdisjAB₂ α.2
          have hnotB₁ : α.1 ∉ B₁ := Finset.disjoint_right.mp hdisjB₁B₂ α.2
          simp [f, coeff_soncSupportedPoly, hnotA, hnotB₁, α.2]
    · rintro ⟨X_k, ⟨hXL, hXpsd⟩, rfl⟩
      let X := eLin X_k
      have hX_L : X ∈ L₀ := hXL
      have hX_psd : ∀ idx : Idx, X idx ∈ ProperCone.psdCone (Fin 2) := fun idx ↦ by
        obtain ⟨i, rfl⟩ := (Fintype.equivFinOfCardEq (card_liftIdx A B₁ B₂ M)).symm.surjective idx
        have hEq : X ((Fintype.equivFinOfCardEq (card_liftIdx A B₁ B₂ M)).symm i) = X_k i := by
          dsimp only [X, eLin, liftBlockEquiv]
          simp
        rw [hEq]
        exact hXpsd i
      obtain ⟨_, _, _, hPA, hPB₁, hP0⟩ := hX_L
      rw [SetLike.mem_coe, mem_soncSupportedCone_iff]
      have hval1 : ∀ α : ↥A, 0 ≤ (π₀ X).1 α := fun α ↦
        ((mem_psdCone_fin_two_iff _).mp (hX_psd (Sum.inr (Sum.inl α)))).1
      have hval2 : ∀ β : ↥B₁, 0 ≤ (π₀ X).2.1 β := fun β ↦
        ((mem_psdCone_fin_two_iff _).mp (hX_psd (Sum.inr (Sum.inr β)))).1
      refine ⟨hval1, hval2, ?_⟩
      let f := soncSupportedPoly A B₁ B₂ (π₀ X)
      have hdisjAB₂ : Disjoint A B₂ := Finset.disjoint_left.mpr fun x hxA hxB₂ ↦
        hB₂ x hxB₂ (hA x hxA)
      have hdisjB₁B₂ : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x hxB₁ hxB₂ ↦
        hB₂ x hxB₂ (hB₁ x hxB₁)
      have hmv_eq : mvToRatPoly f = P X := by
        ext γ
        by_cases hnat : ∃ δ : σ →₀ ℕ, natVecToRat δ = γ
        · obtain ⟨δ, rfl⟩ := hnat
          rw [coeff_mvToRatPoly_natVecToRat]
          by_cases hδA : δ ∈ A
          · have hnotB₁ : δ ∉ B₁ := Finset.disjoint_left.mp hdisj hδA
            have hnotB₂ : δ ∉ B₂ := Finset.disjoint_left.mp hdisjAB₂ hδA
            have hfc : f.coeff δ = (getR X ⟨δ, hδA⟩).toMatrix 0 0 := by
              simp [f, coeff_soncSupportedPoly, hδA, hnotB₁, hnotB₂, π₀]
            rw [hfc, ← hPA ⟨δ, hδA⟩]
          · by_cases hδB₁ : δ ∈ B₁
            · have hnotB₂ : δ ∉ B₂ := Finset.disjoint_left.mp hdisjB₁B₂ hδB₁
              have hfc : f.coeff δ = -(getS X ⟨δ, hδB₁⟩).toMatrix 0 0 := by
                simp [f, coeff_soncSupportedPoly, hδA, hδB₁, hnotB₂, π₀]
              rw [hfc, ← hPB₁ ⟨δ, hδB₁⟩, neg_neg]
            · by_cases hδB₂ : δ ∈ B₂
              · simp [f, coeff_soncSupportedPoly, hδA, hδB₁, hδB₂, π₀]
              · rw [coeff_soncSupportedPoly_of_notMem _ hδA hδB₁ hδB₂]
                exact (hP0 (natVecToRat δ)
                  (fun a ha h ↦ hδA ((natVecToRat_injective h).symm ▸ ha))
                  (fun b hb h ↦ hδB₁ ((natVecToRat_injective h).symm ▸ hb))
                  (fun b hb h ↦ hδB₂ ((natVecToRat_injective h).symm ▸ hb))).symm
        · rw [coeff_mvToRatPoly_eq_zero_of_forall_ne f fun δ h ↦ hnat ⟨δ, h⟩]
          exact (hP0 γ (fun a _ h ↦ hnat ⟨a, h⟩) (fun b _ h ↦ hnat ⟨b, h⟩)
            (fun b _ h ↦ hnat ⟨b, h⟩)).symm
      let R₀ : ℕ := ∏ β ∈ B₁ ∪ B₂, ∏ T ∈ supportCircuitFamilies A β, r β T
      have hR₀_odd : Odd R₀ :=
        Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun β hβ ↦
          Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun T hT ↦
            (hmedSets β hβ T hT).2.1
      have hdvd_R₀ : ∀ β ∈ B₁ ∪ B₂, ∀ T ∈ supportCircuitFamilies A β, r β T ∣ R₀ :=
        fun β hβ T hT ↦ Finset.dvd_prod_of_mem _ hT |>.trans (Finset.dvd_prod_of_mem _ hβ)
      have hcirc_mem : ∀ β ∈ B₁ ∪ B₂, ∀ T ∈ supportCircuitFamilies A β,
          ∃ g₀ : MvPolynomial σ ℝ, g₀ ∈ soncCone σ ∧
            scaleRatPoly (R₀ : ℚ) (∑ u ∈ M β T \ T.image natVecToRat,
              ratQuadraticForm (getQ X β T u) ((1 / 2 : ℚ) • v β T u)
                ((1 / 2 : ℚ) • w β T u)) = mvToRatPoly g₀ := by
        intro β hβ T hT
        obtain ⟨_, hr_odd, _, _, hmedM, hevenM⟩ := hmedSets β hβ T hT
        exact scaleRatPoly_psdTwo_sum_mem hr_odd hR₀_odd (hdvd_R₀ β hβ T hT) hmedM hevenM
          (getQ X β T) fun u hu ↦ by
            rw [getQ_eq X hβ hT hu]
            exact hX_psd (Sum.inl (Sum.inl ⟨⟨β, hβ⟩, ⟨T, hT⟩, ⟨u, hu⟩⟩))
      let g₀ : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ := fun β T ↦
        if h : β ∈ B₁ ∪ B₂ ∧ T ∈ supportCircuitFamilies A β then
          (hcirc_mem β h.1 T h.2).choose
        else 0
      have hg₀_mem : ∀ β ∈ B₁ ∪ B₂, ∀ T ∈ supportCircuitFamilies A β,
          g₀ β T ∈ soncCone σ := fun β hβ T hT ↦ by
        dsimp only [g₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
        exact (hcirc_mem β hβ T hT).choose_spec.1
      have hg₀_eq : ∀ β ∈ B₁ ∪ B₂, ∀ T ∈ supportCircuitFamilies A β,
          scaleRatPoly (R₀ : ℚ) (∑ u ∈ M β T \ T.image natVecToRat,
            ratQuadraticForm (getQ X β T u) ((1 / 2 : ℚ) • v β T u)
              ((1 / 2 : ℚ) • w β T u)) = mvToRatPoly (g₀ β T) := fun β hβ T hT ↦ by
        dsimp only [g₀]; rw [dite_eq_left_of_eq_true (eq_true ⟨hβ, hT⟩)]
        exact (hcirc_mem β hβ T hT).choose_spec.2
      let F : MvPolynomial σ ℝ :=
        (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β, g₀ β T) +
          ∑ α : ↥A, C ((getE X α).toMatrix 0 0) * monomial (R₀ • α.1) 1
      have hF_mem : F ∈ soncCone σ := by
        refine (soncCone σ).add_mem ?_ ?_
        · exact Finset.sum_induction _ (· ∈ soncCone σ)
            (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun β hβ ↦
            Finset.sum_induction _ (· ∈ soncCone σ)
              (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun T hT ↦
              hg₀_mem β hβ T hT
        · exact Finset.sum_induction _ (· ∈ soncCone σ)
            (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb) zero_mem_soncCone fun α _ ↦
            subset_soncCone (isNonnegCircuit_monomial
              ((mem_psdCone_fin_two_iff _).mp (hX_psd (Sum.inl (Sum.inr α)))).1
              (evenExponent_nsmul (hA α.1 α.2)))
      have hmv_F : mvToRatPoly (scaleMvPoly R₀ f) = mvToRatPoly F := by
        rw [mvToRatPoly_scaleMvPoly, hmv_eq]
        change scaleRatPoly (R₀ : ℚ) ((∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β,
          ∑ u ∈ M β T \ T.image natVecToRat,
            ratQuadraticForm (getQ X β T u) ((1 / 2 : ℚ) • v β T u)
              ((1 / 2 : ℚ) • w β T u)) +
          ∑ α : ↥A, AddMonoidAlgebra.single (natVecToRat α.1) ((getE X α).toMatrix 0 0)) =
          mvToRatPoly F
        rw [map_add, map_sum, map_sum]
        have hlhs1 : ∑ β ∈ B₁ ∪ B₂, scaleRatPoly (R₀ : ℚ)
            (∑ T ∈ supportCircuitFamilies A β, ∑ u ∈ M β T \ T.image natVecToRat,
              ratQuadraticForm (getQ X β T u) ((1 / 2 : ℚ) • v β T u)
                ((1 / 2 : ℚ) • w β T u)) =
            ∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β, mvToRatPoly (g₀ β T) :=
          Finset.sum_congr rfl fun β hβ ↦ by
            rw [map_sum]
            exact Finset.sum_congr rfl fun T hT ↦ hg₀_eq β hβ T hT
        have hlhs2 : ∑ α : ↥A, scaleRatPoly (R₀ : ℚ)
            (AddMonoidAlgebra.single (natVecToRat α.1) ((getE X α).toMatrix 0 0)) =
            ∑ α : ↥A, mvToRatPoly (C ((getE X α).toMatrix 0 0) * monomial (R₀ • α.1) 1) :=
          Finset.sum_congr rfl fun α _ ↦ by
            rw [scaleRatPoly_single, map_mul, mvToRatPoly_C, mvToRatPoly_monomial,
              ← natVecToRat_nsmul]
            simp [AddMonoidAlgebra.single_mul_single]
        have hrhs : mvToRatPoly F =
            (∑ β ∈ B₁ ∪ B₂, ∑ T ∈ supportCircuitFamilies A β, mvToRatPoly (g₀ β T)) +
              ∑ α : ↥A, mvToRatPoly (C ((getE X α).toMatrix 0 0) * monomial (R₀ • α.1) 1) := by
          dsimp only [F]; rw [map_add, map_sum, map_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
        rw [hlhs1, hlhs2, hrhs]
      have hscaled : scaleMvPoly R₀ f ∈ soncCone σ := by rwa [mvToRatPoly_injective hmv_F]
      exact (scaleMvPoly_mem_soncCone_iff_of_odd hR₀_odd f).mpr hscaled
  exact ⟨hlift_psd, (hasPsdTwoLift_iff_hasRotatedSOCLift _ k).mp hlift_psd⟩

/-- **Existence of finite `(S²_+)^k` and `K^k` lifts for supported SONC cones**: every supported
SONC cone `soncSupportedCone A B₁ B₂` (with `A ⊆ (2ℕ)^n`, `B₁ ⊆ (2ℕ)^n`, `Disjoint A B₁`,
`B₂ ⊆ ℕ^n \ (2ℕ)^n`) admits a finite `(S²_+)^k`-lift and `K^k`-lift. -/
theorem soncSupportedCone_exists_hasPsdTwoLift {A B₁ B₂ : Finset (σ →₀ ℕ)}
    (hA : ∀ α ∈ A, EvenExponent α) (hB₁ : ∀ β ∈ B₁, EvenExponent β) (hdisj : Disjoint A B₁)
    (hB₂ : ∀ β ∈ B₂, ¬EvenExponent β) :
    ∃ k : ℕ,
      HasPsdTwoLift (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k ∧
      HasRotatedSOCLift (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k := by
  classical
  have hbuild : ∀ (β : σ →₀ ℕ) (T : Finset (σ →₀ ℕ)),
      T ∈ supportCircuitFamilies A β →
      ∃ (M₀ : Finset (σ →₀ ℚ)) (v₀ w₀ : (σ →₀ ℚ) → (σ →₀ ℚ)) (r₀ : ℕ),
        0 < r₀ ∧ Odd r₀ ∧ T.image natVecToRat ⊆ M₀ ∧ natVecToRat β ∈ M₀ ∧
        (∀ u ∈ M₀ \ T.image natVecToRat,
          v₀ u ∈ M₀ ∧ w₀ u ∈ M₀ ∧ v₀ u ≠ w₀ u ∧ (2 : ℚ) • u = v₀ u + w₀ u) ∧
        (∀ u ∈ M₀, u ≠ natVecToRat β → ∀ c, ∃ m : ℕ, (r₀ : ℚ) * u c = 2 * m) :=
    fun β T hT ↦ (mem_supportCircuitFamilies_iff.mp hT).2.exists_oddMedSet_evenExp
  let M : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → Finset (σ →₀ ℚ) := fun β T ↦
    if h : T ∈ supportCircuitFamilies A β then (hbuild β T h).choose else ∅
  let v : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ) := fun β T ↦
    if h : T ∈ supportCircuitFamilies A β then (hbuild β T h).choose_spec.choose else fun _ ↦ 0
  let w : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → (σ →₀ ℚ) → (σ →₀ ℚ) := fun β T ↦
    if h : T ∈ supportCircuitFamilies A β then
      (hbuild β T h).choose_spec.choose_spec.choose
    else fun _ ↦ 0
  let r : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → ℕ := fun β T ↦
    if h : T ∈ supportCircuitFamilies A β then
      (hbuild β T h).choose_spec.choose_spec.choose_spec.choose
    else 1
  refine ⟨_, soncSupportedCone_hasPsdTwoLift_of_medSets hA hB₁ hdisj hB₂ M v w r ?_⟩
  intro β _ T hT
  simp only [M, v, w, r, hT, ↓reduceDIte]
  exact (hbuild β T hT).choose_spec.choose_spec.choose_spec.choose_spec

end SocLift

/-! ### 3. Benchmark Witnesses on `Fin 2` -/

section BenchmarkWitnesses

private lemma motzkinAlpha1_eq :
    motzkinAlpha1 = Finsupp.single 0 4 + Finsupp.single 1 2 := rfl

private lemma motzkinAlpha2_eq :
    motzkinAlpha2 = Finsupp.single 0 2 + Finsupp.single 1 4 := rfl

private lemma motzkinBeta_eq :
    motzkinBeta = Finsupp.single 0 2 + Finsupp.single 1 2 := rfl

/-- The Motzkin supported SONC cone `soncSupportedCone {motzkinAlpha1, motzkinAlpha2, 0}
{motzkinBeta} ∅` admits finite `(S²_+)^k` and `K^k` lifts and is inhabited by `(1, 3, 0)`. -/
theorem motzkin_supportedCone_hasLift :
    let A : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
    let B₁ : Finset (Fin 2 →₀ ℕ) := {motzkinBeta}
    let B₂ : Finset (Fin 2 →₀ ℕ) := ∅
    ((fun _ ↦ (1 : ℝ)), (fun _ ↦ (3 : ℝ)), (fun _ : ↥B₂ ↦ (0 : ℝ))) ∈
      soncSupportedCone A B₁ B₂ ∧
    ∃ k : ℕ,
      HasPsdTwoLift (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k ∧
      HasRotatedSOCLift
        (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k := by
  let A : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
  let B₁ : Finset (Fin 2 →₀ ℕ) := {motzkinBeta}
  let B₂ : Finset (Fin 2 →₀ ℕ) := ∅
  have hA : ∀ α ∈ A, EvenExponent α := by
    intro α hα i
    simp only [Finset.mem_insert, Finset.mem_singleton, A] at hα
    rcases hα with rfl | rfl | rfl
    · rw [motzkinAlpha1_eq]; fin_cases i <;> simp [even_iff_two_dvd]
    · rw [motzkinAlpha2_eq]; fin_cases i <;> simp [even_iff_two_dvd]
    · fin_cases i <;> simp [even_iff_two_dvd]
  have hB₁ : ∀ β ∈ B₁, EvenExponent β := by
    intro β hβ
    rw [Finset.mem_singleton.mp hβ]
    exact evenExponent_motzkinBeta
  have hdisj : Disjoint A B₁ := by
    rw [Finset.disjoint_right]
    intro β hβ hA_mem
    rw [Finset.mem_singleton.mp hβ] at hA_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, A] at hA_mem
    rcases hA_mem with h | h | h
    · have := congrFun (congrArg DFunLike.coe h) 0
      rw [motzkinBeta_eq, motzkinAlpha1_eq] at this; simp at this
    · have := congrFun (congrArg DFunLike.coe h) 1
      rw [motzkinBeta_eq, motzkinAlpha2_eq] at this; simp at this
    · have := congrFun (congrArg DFunLike.coe h) 0
      rw [motzkinBeta_eq] at this; simp at this
  have hB₂ : ∀ β ∈ B₂, ¬EvenExponent β := fun _ h ↦ absurd h (Finset.notMem_empty _)
  exact ⟨motzkin_mem_soncSupportedCone,
    soncSupportedCone_exists_hasPsdTwoLift hA hB₁ hdisj hB₂⟩

/-- Mixed-parity supported SONC cone on `Fin 2` with `A = {0, (4,0), (0,4)}`, `B₁ = {(2,0)}`,
and `B₂ = {(1,1)}`: admits finite `(S²_+)^k` and `K^k` lifts and contains the nontrivial vector
`(c_A ≡ 1, d_{(2,0)} = 1, d_{(1,1)} = 1)`. -/
theorem mixedParity_supportedCone_hasLift :
    let α₁ : Fin 2 →₀ ℕ := Finsupp.single 0 4
    let α₂ : Fin 2 →₀ ℕ := Finsupp.single 1 4
    let β₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let β₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let A : Finset (Fin 2 →₀ ℕ) := {0, α₁, α₂}
    let B₁ : Finset (Fin 2 →₀ ℕ) := {β₁}
    let B₂ : Finset (Fin 2 →₀ ℕ) := {β₂}
    (fun (_ : ↥A) ↦ (1 : ℝ), fun (_ : ↥B₁) ↦ (1 : ℝ), fun (_ : ↥B₂) ↦ (1 : ℝ)) ∈
      soncSupportedCone A B₁ B₂ ∧
    ∃ k : ℕ,
      HasPsdTwoLift (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k ∧
      HasRotatedSOCLift
        (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) k := by
  classical
  let α₁ : Fin 2 →₀ ℕ := Finsupp.single 0 4
  let α₂ : Fin 2 →₀ ℕ := Finsupp.single 1 4
  let β₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let β₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let A : Finset (Fin 2 →₀ ℕ) := {0, α₁, α₂}
  let B₁ : Finset (Fin 2 →₀ ℕ) := {β₁}
  let B₂ : Finset (Fin 2 →₀ ℕ) := {β₂}
  have hA : ∀ α ∈ A, EvenExponent α := fun α hα i ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, A] at hα
    rcases hα with rfl | rfl | rfl <;> fin_cases i <;>
      simp [α₁, α₂, even_iff_two_dvd]
  have hB₁ : ∀ β ∈ B₁, EvenExponent β := fun β hβ i ↦ by
    rw [Finset.mem_singleton.mp hβ]
    fin_cases i <;> simp [β₁, even_iff_two_dvd]
  have hdisj : Disjoint A B₁ := by
    rw [Finset.disjoint_right]
    intro β hβ hA_mem
    rw [Finset.mem_singleton.mp hβ] at hA_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, A] at hA_mem
    rcases hA_mem with h | h | h
    · have := congrFun (congrArg DFunLike.coe h) 0; simp [β₁] at this
    · have := congrFun (congrArg DFunLike.coe h) 0; simp [β₁, α₁] at this
    · have := congrFun (congrArg DFunLike.coe h) 0; simp [β₁, α₂] at this
  have hB₂ : ∀ β ∈ B₂, ¬EvenExponent β := fun β hβ hev ↦ by
    rw [Finset.mem_singleton.mp hβ] at hev
    have h0 : Even (β₂ 0) := hev 0
    simp [β₂] at h0
  refine ⟨?_, soncSupportedCone_exists_hasPsdTwoLift hA hB₁ hdisj hB₂⟩
  rw [mem_soncSupportedCone_iff]
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, ?_⟩
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ α₁ := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) 0; simp [α₁] at this
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ α₂ := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) 1; simp [α₂] at this
  have hne12 : α₁ ≠ α₂ := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) 0; simp [α₁, α₂] at this
  let T₁ : Finset (Fin 2 →₀ ℕ) := {0, α₁}
  have h0T₁ : (0 : Fin 2 →₀ ℕ) ∈ T₁ := Finset.mem_insert_self _ _
  have hT₁_circ : IsCircuitSupport T₁ β₁ := by
    refine ⟨⟨fun α hα ↦ hA α (by
      simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl <;> simp [A]), ?_⟩,
      fun _ ↦ (1 / 2 : ℝ), fun _ _ ↦ by norm_num, ?_, ?_⟩
    · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨0, h0T₁⟩,
        Fintype.linearIndependent_iff]
      intro g hg x
      let y₁ : {y : T₁ // y ≠ ⟨0, h0T₁⟩} :=
        ⟨⟨α₁, by simp [T₁]⟩, fun h ↦ hne01 (congrArg Subtype.val h).symm⟩
      have huniv : Finset.univ = ({y₁} : Finset {y : T₁ // y ≠ ⟨0, h0T₁⟩}) := by
        ext ⟨⟨a, ha⟩, hne⟩
        simp only [T₁, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] at ha ⊢
        rcases ha with rfl | rfl
        · exact absurd (Subtype.ext rfl) hne
        · exact Subtype.ext (Subtype.ext rfl)
      rw [huniv, Finset.sum_singleton] at hg
      have h0 := congrFun hg 0
      simp only [y₁, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
        expToReal_apply, Finsupp.coe_zero, Nat.cast_zero, sub_zero, α₁,
        Finsupp.single_eq_same] at h0
      norm_num at h0
      rcases x with ⟨⟨a, ha⟩, hne⟩
      simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact absurd (Subtype.ext rfl) hne
      · exact h0
    · rw [Finset.sum_pair hne01]; norm_num
    · rw [Finset.sum_pair hne01]
      ext i; fin_cases i <;> simp [α₁, β₁]; norm_num
  have hcirc₁ : circuitPoly (fun _ ↦ (1 / 2 : ℝ)) T₁ 1 β₁ ∈ soncCone (Fin 2) := by
    have hnum₁ : circuitNumber (fun _ ↦ (1 / 2 : ℝ)) T₁ β₁ = 1 := by
      have hw₁ : ∑ α ∈ T₁, (1 / 2 : ℝ) = 1 := by rw [Finset.sum_pair hne01]; norm_num
      have hwβ₁ : ∑ α ∈ T₁, (1 / 2 : ℝ) • expToReal α = expToReal β₁ := by
        rw [Finset.sum_pair hne01]
        ext i; fin_cases i <;> simp [α₁, β₁]; norm_num
      rw [circuitNumber_def, Finset.prod_congr rfl fun α hα ↦ by
        rw [(hT₁_circ.eq_circuitWeights_of_affineCombination hw₁ hwβ₁ hα).symm],
        Finset.prod_pair hne01]
      norm_num
    refine subset_soncCone (isNonnegCircuit_circuitPoly hT₁_circ (fun _ _ ↦ by norm_num) ?_)
    rw [hnum₁, ite_eq_left_iff.mpr fun h ↦ absurd (hB₁ β₁ (by simp [B₁])) h]
  let w₂ : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 1 / 2 else 1 / 4
  have hw₂_0 : w₂ 0 = 1 / 2 := by simp [w₂]
  have hw₂_1 : w₂ α₁ = 1 / 4 := by simp [w₂, hne01.symm]
  have hw₂_2 : w₂ α₂ = 1 / 4 := by simp [w₂, hne02.symm]
  have hw₂_sum : ∑ α ∈ A, w₂ α = 1 := by
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12, hw₂_0, hw₂_1, hw₂_2]
    norm_num
  have hw₂_vec : ∑ α ∈ A, w₂ α • expToReal α = expToReal β₂ := by
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12, hw₂_0, hw₂_1, hw₂_2]
    ext i; fin_cases i <;> simp [α₁, α₂, β₂]
  have h0A : (0 : Fin 2 →₀ ℕ) ∈ A := Finset.mem_insert_self _ _
  have hT₂_circ : IsCircuitSupport A β₂ := by
    refine ⟨⟨hA, ?_⟩, w₂, fun α hα ↦ by dsimp only [w₂]; split_ifs <;> norm_num,
      hw₂_sum, hw₂_vec⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨0, h0A⟩,
      Fintype.linearIndependent_iff]
    intro g hg x
    let S0 := {y : A // y ≠ ⟨0, h0A⟩}
    let y₁ : S0 := ⟨⟨α₁, by simp [A]⟩, fun h ↦ hne01 (congrArg Subtype.val h).symm⟩
    let y₂ : S0 := ⟨⟨α₂, by simp [A]⟩, fun h ↦ hne02 (congrArg Subtype.val h).symm⟩
    have huniv : Finset.univ = ({y₁, y₂} : Finset S0) := by
      ext ⟨⟨a, ha⟩, hne⟩
      simp only [A, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact absurd (Subtype.ext rfl) hne
      · exact Or.inl (Subtype.ext (Subtype.ext rfl))
      · exact Or.inr (Subtype.ext (Subtype.ext rfl))
    rw [huniv, Finset.sum_pair (fun h ↦ hne12 (congrArg (·.1.1) h))] at hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [y₁, y₂, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, vsub_eq_sub,
      Pi.sub_apply, expToReal_apply, Finsupp.coe_zero, Nat.cast_zero, sub_zero, α₁, α₂,
      Finsupp.single_apply] at h0 h1
    norm_num at h0 h1
    rcases x with ⟨⟨a, ha⟩, hne⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact absurd (Subtype.ext rfl) hne
    · linarith
    · linarith
  have hcirc₂ : circuitPoly (fun _ ↦ (1 / 2 : ℝ)) A 1 β₂ ∈ soncCone (Fin 2) := by
    have hnum₂ : circuitNumber (fun _ ↦ (1 / 2 : ℝ)) A β₂ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [circuitNumber_def, Finset.prod_congr rfl fun α hα ↦ by
        rw [(hT₂_circ.eq_circuitWeights_of_affineCombination hw₂_sum hw₂_vec hα).symm],
        Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12,
        hw₂_0, hw₂_1, hw₂_2]
      norm_num
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    refine subset_soncCone (isNonnegCircuit_circuitPoly hT₂_circ (fun _ _ ↦ by norm_num) ?_)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hB₂ β₂ (by simp [B₂])), hnum₂, abs_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hmono : C (1 / 2 : ℝ) * monomial α₂ 1 ∈ soncCone (Fin 2) :=
    subset_soncCone (isNonnegCircuit_monomial (by norm_num) (hA α₂ (by simp [A])))
  have hpoly_eq : soncSupportedPoly A B₁ B₂
      (fun (_ : ↥A) ↦ (1 : ℝ), fun (_ : ↥B₁) ↦ (1 : ℝ), fun (_ : ↥B₂) ↦ (1 : ℝ)) =
      circuitPoly (fun _ ↦ (1 / 2 : ℝ)) T₁ 1 β₁ +
      circuitPoly (fun _ ↦ (1 / 2 : ℝ)) A 1 β₂ +
      C (1 / 2 : ℝ) * monomial α₂ 1 := by
    have hA_sum : (∑ α : ↥A, C (1 : ℝ) * monomial α.1 1) =
        C 1 * monomial 0 1 + C 1 * monomial α₁ 1 + C 1 * monomial α₂ 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach A (fun α ↦ C (1 : ℝ) * monomial α 1)]
      rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]; ring
    have hB₁_sum : (∑ β : ↥B₁, C (1 : ℝ) * monomial β.1 1) = C 1 * monomial β₁ 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach B₁ (fun β ↦ C (1 : ℝ) * monomial β 1)]
      simp [B₁]
    have hB₂_sum : (∑ β : ↥B₂, C (1 : ℝ) * monomial β.1 1) = C 1 * monomial β₂ 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach B₂ (fun β ↦ C (1 : ℝ) * monomial β 1)]
      simp [B₂]
    have hT₁_sum : circuitPoly (fun _ ↦ (1 / 2 : ℝ)) T₁ 1 β₁ =
        C (1 / 2 : ℝ) * monomial 0 1 + C (1 / 2 : ℝ) * monomial α₁ 1 - C 1 * monomial β₁ 1 := by
      rw [circuitPoly_def, Finset.sum_pair hne01]
    have hT₂_sum : circuitPoly (fun _ ↦ (1 / 2 : ℝ)) A 1 β₂ =
        C (1 / 2 : ℝ) * monomial 0 1 + C (1 / 2 : ℝ) * monomial α₁ 1 +
          C (1 / 2 : ℝ) * monomial α₂ 1 - C 1 * monomial β₂ 1 := by
      rw [circuitPoly_def, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
      ring
    have hhalf : (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) = C (1 : ℝ) := by
      rw [← map_add]; norm_num
    rw [soncSupportedPoly_def, hA_sum, hB₁_sum, hB₂_sum, hT₁_sum, hT₂_sum]
    calc (C 1 * monomial 0 1 + C 1 * monomial α₁ 1 + C 1 * monomial α₂ 1) -
          C 1 * monomial β₁ 1 - C 1 * monomial β₂ 1
      _ = (C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) * monomial 0 1 +
            (C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) * monomial α₁ 1 +
            (C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) * monomial α₂ 1 -
            C 1 * monomial β₁ 1 - C 1 * monomial β₂ 1 := by rw [hhalf]
      _ = _ := by ring
  rw [hpoly_eq]
  exact (soncCone (Fin 2)).add_mem ((soncCone (Fin 2)).add_mem hcirc₁ hcirc₂) hmono

end BenchmarkWitnesses

end Optimization.SONC
