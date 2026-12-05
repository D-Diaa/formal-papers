module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Tactic.FinCases

/-!
# Foundations of Scenario Theory

Domain-agnostic infrastructure for scenario optimization, compression-based generalization,
and non-convex set-valued violation guarantees in `PaperLib.ScenarioTheory`:

1. **Violation probabilities**: `PaperLib.ScenarioTheory.pointViolation` and
   `PaperLib.ScenarioTheory.setViolation` with domain guards for totalized `sSup` and
   `Measure.real`, monotonicity, unseen-sample bounds, and automatic measurability of
   `{δ | S ⊆ C δ}` on second-countable spaces.
2. **A posteriori violation curve**: `PaperLib.ScenarioTheory.epsAposteriori` solving
   `∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = β` uniquely in `(0, 1)`.
3. **Sample algorithms & compression**: `PaperLib.ScenarioTheory.subSample`,
   `PaperLib.ScenarioTheory.IsConsistentAlg`, `PaperLib.ScenarioTheory.IsCompressionIndexSet`,
   `PaperLib.ScenarioTheory.IsSupportIndex`, `PaperLib.ScenarioTheory.supportIndexSet`,
   `PaperLib.ScenarioTheory.IsNonDegenerateAlg`.
4. **Compression-learning probability bound**: Fubini/Tonelli union bound over `Measure.pi` via
   `MeasurableEquiv.piEquivPiSubtypeProd`, with a posteriori and fixed-cardinal specializations.
5. **Nontrivial witnesses**: 1D interval threshold witness on `volume.restrict (Set.Icc (0 : ℝ) 1)`
   (`K = 2`) and `Fin 3` cyclic 3-constraint sharpness witness (`K = 2`) refuting the convex
   Campi–Garatti bound `(1 - ε)^2`.

## Main definitions

- `PaperLib.ScenarioTheory.pointViolation`, `PaperLib.ScenarioTheory.setViolation`,
  `PaperLib.ScenarioTheory.epsAposteriori`, `PaperLib.ScenarioTheory.subSample`,
  `PaperLib.ScenarioTheory.IsConsistentAlg`, `PaperLib.ScenarioTheory.IsCompressionIndexSet`,
  `PaperLib.ScenarioTheory.IsSupportIndex`, `PaperLib.ScenarioTheory.supportIndexSet`,
  `PaperLib.ScenarioTheory.IsNonDegenerateAlg`.

## Main results

- `PaperLib.ScenarioTheory.measurableSet_subset_of_continuous_measurable`,
  `PaperLib.ScenarioTheory.sum_choose_mul_one_sub_epsAposteriori_eq`,
  `PaperLib.ScenarioTheory.eq_epsAposteriori_of_sum_choose_eq`.
- `PaperLib.ScenarioTheory.measureReal_setViolation_gt_le`,
  `PaperLib.ScenarioTheory.measureReal_setViolation_gt_epsAposteriori_le`,
  `PaperLib.ScenarioTheory.measureReal_setViolation_gt_const_le_of_card_le`,
  `PaperLib.ScenarioTheory.measureReal_setViolation_gt_epsAposteriori_le_of_alg`.
- `PaperLib.ScenarioTheory.unitIntervalMeasure`, `PaperLib.ScenarioTheory.intervalThresholdAlg`,
  `PaperLib.ScenarioTheory.cyclicFinThreeConstraint`, `PaperLib.ScenarioTheory.cyclicFinThreeAlg`,
  `PaperLib.ScenarioTheory.campiGarattiConvexBound_cyclicFinThree_lt`.

## References

- M. C. Campi and S. Garatti, *Wait-and-judge scenario optimization*, Mathematical Programming
  (2016), DOI `10.1007/s10107-016-1056-9`.
- M. C. Campi and S. Garatti, *Introduction to the Scenario Approach*, SIAM (2018),
  DOI `10.1137/1.9781611975444`.
-/

public section

namespace PaperLib.ScenarioTheory
open MeasureTheory Set
open scoped ENNReal Topology

/-! ### Pointwise and set-valued violation probabilities -/

section Violation
section Basic
variable {Δ E : Type*} [MeasurableSpace Δ]

/-- Probability of violation of `x : E` under constraint family `C : Δ → Set E` and `P`. -/
noncomputable def pointViolation (P : Measure Δ) (C : Δ → Set E) (x : E) : ℝ :=
  P.real {δ | x ∉ C δ}

theorem pointViolation_def (P : Measure Δ) (C : Δ → Set E) :
    pointViolation P C = fun x ↦ P.real {δ | x ∉ C δ} := by rfl

@[simp, grind =] theorem pointViolation_apply (P : Measure Δ) (C : Δ → Set E) (x : E) :
    pointViolation P C x = P.real {δ | x ∉ C δ} := by rfl

/-- Nonnegativity of `pointViolation`. -/
theorem pointViolation_nonneg (P : Measure Δ) (C : Δ → Set E) (x : E) :
    0 ≤ pointViolation P C x := measureReal_nonneg

/-- Upper bound `pointViolation ≤ 1` for zero or probability measures. -/
theorem pointViolation_le_one (P : Measure Δ) [IsZeroOrProbabilityMeasure P] (C : Δ → Set E)
    (x : E) : pointViolation P C x ≤ 1 := measureReal_le_one

/-- Complement identity `pointViolation P C x = 1 - P.real {δ | x ∈ C δ}` for null-measurable
pointwise feasibility events under a probability measure. -/
theorem pointViolation_eq_one_sub {P : Measure Δ} [IsProbabilityMeasure P] {C : Δ → Set E}
    {x : E} (hm : NullMeasurableSet {δ | x ∈ C δ} P) :
    pointViolation P C x = 1 - P.real {δ | x ∈ C δ} := by
  simpa [pointViolation_apply, Set.compl_def] using probReal_compl_eq_one_sub₀ hm

/-- Worst-case violation probability of a set `S : Set E` (totalized to `0` when `S = ∅`). -/
noncomputable def setViolation (P : Measure Δ) (C : Δ → Set E) (S : Set E) : ℝ :=
  sSup (pointViolation P C '' S)

theorem setViolation_def (P : Measure Δ) (C : Δ → Set E) (S : Set E) :
    setViolation P C S = sSup (pointViolation P C '' S) := by rfl

/-- Conditional expression for `setViolation` highlighting the empty-set default `0`. -/
theorem setViolation_eq_ite (P : Measure Δ) (C : Δ → Set E) (S : Set E) [Decidable S.Nonempty] :
    setViolation P C S = if S.Nonempty then sSup (pointViolation P C '' S) else 0 := by
  split_ifs with hS
  · rfl
  · simp [setViolation_def, Set.not_nonempty_iff_eq_empty.mp hS]

@[simp, grind =] theorem setViolation_empty (P : Measure Δ) (C : Δ → Set E) :
    setViolation P C ∅ = 0 := by simp [setViolation_def]

/-- `setViolation` of a singleton `{x}` equals `pointViolation P C x`. -/
theorem setViolation_singleton (P : Measure Δ) (C : Δ → Set E) (x : E) :
    setViolation P C {x} = pointViolation P C x := by simp [setViolation_def]

/-- Nonnegativity of `setViolation`. -/
theorem setViolation_nonneg (P : Measure Δ) (C : Δ → Set E) (S : Set E) :
    0 ≤ setViolation P C S :=
  Real.sSup_nonneg (by rintro y ⟨x, _, rfl⟩; exact pointViolation_nonneg P C x)

/-- Upper bound `setViolation ≤ 1` for zero or probability measures. -/
theorem setViolation_le_one (P : Measure Δ) [IsZeroOrProbabilityMeasure P] (C : Δ → Set E)
    (S : Set E) : setViolation P C S ≤ 1 := by
  rw [setViolation_def]; by_cases hS : S.Nonempty
  · exact csSup_le (hS.image _) (by rintro y ⟨x, _, rfl⟩; exact pointViolation_le_one P C x)
  · simp [Set.not_nonempty_iff_eq_empty.mp hS]

private lemma bddAbove_pointViolation_image (P : Measure Δ) [IsFiniteMeasure P]
    (C : Δ → Set E) (S : Set E) : BddAbove (pointViolation P C '' S) :=
  ⟨P.real Set.univ, by rintro y ⟨x, _, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩

/-- Pointwise violation is bounded above by set violation on any finite measure space. -/
theorem pointViolation_le_setViolation (P : Measure Δ) [IsFiniteMeasure P] (C : Δ → Set E)
    {S : Set E} {x : E} (hx : x ∈ S) : pointViolation P C x ≤ setViolation P C S :=
  le_csSup (bddAbove_pointViolation_image P C S) ⟨x, hx, rfl⟩

/-- Monotonicity of `setViolation` under set inclusion on any finite measure space. -/
theorem setViolation_mono (P : Measure Δ) [IsFiniteMeasure P] (C : Δ → Set E)
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) : setViolation P C S₁ ≤ setViolation P C S₂ := by
  by_cases h1 : S₁.Nonempty
  · exact csSup_le_csSup (bddAbove_pointViolation_image P C S₂) (h1.image _) (Set.image_mono hS)
  · rw [Set.not_nonempty_iff_eq_empty.mp h1, setViolation_empty]; exact setViolation_nonneg P C S₂

/-- Equivalence characterizing `setViolation P C S ≤ ε` for nonempty `S` under a finite
measure. -/
theorem setViolation_le_iff (P : Measure Δ) [IsFiniteMeasure P] (C : Δ → Set E)
    {S : Set E} (hS : S.Nonempty) {ε : ℝ} :
    setViolation P C S ≤ ε ↔ ∀ x ∈ S, pointViolation P C x ≤ ε := by
  rw [setViolation_def, csSup_le_iff (bddAbove_pointViolation_image P C S) (hS.image _)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h y ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- Equivalence characterizing `setViolation P C S ≤ ε` for arbitrary `S` when `0 ≤ ε`. -/
theorem setViolation_le_iff_of_nonneg (P : Measure Δ) [IsFiniteMeasure P] (C : Δ → Set E)
    (S : Set E) {ε : ℝ} (hε : 0 ≤ ε) :
    setViolation P C S ≤ ε ↔ ∀ x ∈ S, pointViolation P C x ≤ ε := by
  by_cases hS : S.Nonempty
  · exact setViolation_le_iff P C hS
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, setViolation_empty]; simp [hε]

/-- Upper bound on `setViolation P C S` from a uniform pointwise bound when `0 ≤ ε`. -/
theorem setViolation_le_of_forall (P : Measure Δ) [IsFiniteMeasure P] (C : Δ → Set E)
    (S : Set E) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x ∈ S, pointViolation P C x ≤ ε) :
    setViolation P C S ≤ ε := (setViolation_le_iff_of_nonneg P C S hε).mpr h

/-- On a probability space, if `0 ≤ ε < setViolation P C S` and `{ω | S ⊆ C ω}` is
null-measurable, then `P.real {ω | S ⊆ C ω} ≤ 1 - ε`. -/
theorem measureReal_subset_le_one_sub_of_lt_setViolation {P : Measure Δ} [IsProbabilityMeasure P]
    {C : Δ → Set E} {S : Set E} {ε : ℝ} (hε : 0 ≤ ε) (hlt : ε < setViolation P C S)
    (hm : NullMeasurableSet {ω | S ⊆ C ω} P) : P.real {ω | S ⊆ C ω} ≤ 1 - ε := by
  have hS : S.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty.mp hne, setViolation_empty] at hlt; linarith
  have hnot : ¬ setViolation P C S ≤ ε := not_le.mpr hlt
  rw [setViolation_le_iff P C hS] at hnot; push Not at hnot
  obtain ⟨x, hxS, hxlt⟩ := hnot
  have hle : pointViolation P C x ≤ P.real {ω | S ⊆ C ω}ᶜ :=
    measureReal_mono fun ω hω hC ↦ hω (hC hxS)
  rw [probReal_compl_eq_one_sub₀ hm] at hle; linarith

/-- Extended-real version of `measureReal_subset_le_one_sub_of_lt_setViolation`. -/
theorem measure_subset_le_ofReal_one_sub_of_lt_setViolation {P : Measure Δ}
    [IsProbabilityMeasure P] {C : Δ → Set E} {S : Set E} {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε < setViolation P C S) (hm : NullMeasurableSet {ω | S ⊆ C ω} P) :
    P {ω | S ⊆ C ω} ≤ ENNReal.ofReal (1 - ε) := by
  rw [← ofReal_measureReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (measureReal_subset_le_one_sub_of_lt_setViolation hε hlt hm)

end Basic

section Measurability
variable {Δ E : Type*} [MeasurableSpace Δ] [TopologicalSpace E] [SecondCountableTopology E]

/-- Automatic measurability of `{δ | ∀ x ∈ S, g x δ ≤ 0}` when `E` is second-countable,
`g · δ` is continuous for each `δ`, and `g x ·` is measurable for each `x`, proved via a
countable dense subset of `S`. -/
theorem measurableSet_forall_mem_le_of_continuous_measurable (S : Set E) (g : E → Δ → ℝ)
    (hg_cont : ∀ δ, Continuous fun x ↦ g x δ) (hg_meas : ∀ x, Measurable fun δ ↦ g x δ) :
    MeasurableSet {δ | ∀ x ∈ S, g x δ ≤ 0} := by
  obtain ⟨T, hTc, hTS, hST⟩ := TopologicalSpace.exists_countable_dense_subset S
  have heq : {δ | ∀ x ∈ S, g x δ ≤ 0} = ⋂ x ∈ T, {δ | g x δ ≤ 0} := by
    ext δ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x hx ↦ h x (hTS hx), fun h x hxS ↦ (closure_minimal (fun y hy ↦ h y hy)
      (isClosed_le (hg_cont δ) continuous_const)) (hST hxS)⟩
  rw [heq]; exact MeasurableSet.biInter hTc fun x _ ↦ measurableSet_le (hg_meas x) measurable_const

/-- Automatic measurability of `{δ | S ⊆ C δ}` when `E` is second-countable and
`C δ = {x | g x δ ≤ 0}` with `g` continuous in `x` and measurable in `δ`. -/
theorem measurableSet_subset_of_continuous_measurable (S : Set E) (C : Δ → Set E)
    (g : E → Δ → ℝ) (hC : ∀ δ, C δ = {x | g x δ ≤ 0})
    (hg_cont : ∀ δ, Continuous fun x ↦ g x δ) (hg_meas : ∀ x, Measurable fun δ ↦ g x δ) :
    MeasurableSet {δ | S ⊆ C δ} := by
  rw [show {δ | S ⊆ C δ} = {δ | ∀ x ∈ S, g x δ ≤ 0} by
    ext δ; simp only [Set.mem_ofPred_eq, Set.subset_def, hC δ]]
  exact measurableSet_forall_mem_le_of_continuous_measurable S g hg_cont hg_meas

end Measurability

end Violation

/-! ### A posteriori violation curve `epsAposteriori` -/

section EpsAposteriori

/-- A posteriori scenario violation level `2 - (1 + β) ^ (1 / K)` solving
`∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = β`. -/
noncomputable def epsAposteriori (K : ℕ) (β : ℝ) : ℝ := 2 - (1 + β) ^ ((K : ℝ)⁻¹)

theorem epsAposteriori_def (K : ℕ) (β : ℝ) :
    epsAposteriori K β = 2 - (1 + β) ^ ((K : ℝ)⁻¹) := by rfl

/-- Positivity `0 < epsAposteriori K β` for `0 < K` and `β ∈ Set.Ioo 0 1`. -/
theorem epsAposteriori_pos {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < epsAposteriori K β := by
  rw [epsAposteriori_def, sub_pos]
  have h1 : (1 + β) ^ ((K : ℝ)⁻¹) < (2 : ℝ) ^ ((K : ℝ)⁻¹) := Real.rpow_lt_rpow
    (by linarith [hβ.1]) (by linarith [hβ.2]) (inv_pos.mpr (Nat.cast_pos.mpr hK))
  have h2 : (2 : ℝ) ^ ((K : ℝ)⁻¹) ≤ (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ (by exact_mod_cast hK))
  linarith [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num]

/-- Upper bound `epsAposteriori K β < 1` for `0 < K` and `β ∈ Set.Ioo 0 1`. -/
theorem epsAposteriori_lt_one {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    epsAposteriori K β < 1 := by
  rw [epsAposteriori_def]
  have h1 : 1 < (1 + β) ^ ((K : ℝ)⁻¹) :=
    Real.one_lt_rpow (by linarith [hβ.1]) (inv_pos.mpr (Nat.cast_pos.mpr hK))
  linarith

/-- Membership `epsAposteriori K β ∈ Set.Ioo 0 1` for `0 < K` and `β ∈ Set.Ioo 0 1`. -/
theorem epsAposteriori_mem_Ioo {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    epsAposteriori K β ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨epsAposteriori_pos hK hβ, epsAposteriori_lt_one hK hβ⟩

/-- Binomial evaluation identity
`∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = (2 - ε) ^ K - 1`. -/
theorem sum_choose_mul_one_sub_eq_pow_sub_one (K : ℕ) (ε : ℝ) :
    ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = (2 - ε) ^ K - 1 := by
  have hpow := add_pow (1 : ℝ) (1 - ε) K
  rw [show (1 : ℝ) + (1 - ε) = 2 - ε by ring, Finset.sum_range_succ] at hpow
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one] at hpow
  have hsum : ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) =
      ∑ i ∈ Finset.range K, (1 - ε) ^ (K - i) * (K.choose i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith

/-- `epsAposteriori K β` solves `∑ i < K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = β`. -/
@[simp] theorem sum_choose_mul_one_sub_epsAposteriori_eq {K : ℕ} (hK : 0 < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - epsAposteriori K β) ^ (K - i) = β := by
  rw [sum_choose_mul_one_sub_eq_pow_sub_one, epsAposteriori_def,
    show 2 - (2 - (1 + β) ^ ((K : ℝ)⁻¹)) = (1 + β) ^ ((K : ℝ)⁻¹) by ring,
    Real.rpow_inv_natCast_pow (by linarith [hβ.1]) hK.ne']; ring

/-- Uniqueness of the solution `ε ≤ 2` to `∑ i < K, choose K i * (1 - ε)^(K - i) = β`. -/
theorem eq_epsAposteriori_of_sum_choose_eq {K : ℕ} (hK : 0 < K) {β ε : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ≤ 2)
    (heq : ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = β) :
    ε = epsAposteriori K β := by
  rw [sum_choose_mul_one_sub_eq_pow_sub_one] at heq
  have hpow : (2 - ε) ^ K = ((1 + β) ^ ((K : ℝ)⁻¹)) ^ K := by
    rw [Real.rpow_inv_natCast_pow (by linarith [hβ.1]) hK.ne']; linarith
  have hinj : 2 - ε = (1 + β) ^ ((K : ℝ)⁻¹) :=
    (pow_left_inj₀ (sub_nonneg.mpr hε) (Real.rpow_nonneg (by linarith [hβ.1]) _) hK.ne').mp hpow
  rw [epsAposteriori_def]; linarith

/-- Uniqueness of the solution in `Set.Ioo (0 : ℝ) 1` to the a posteriori binomial equation. -/
theorem eq_epsAposteriori_of_mem_Ioo_of_sum_choose_eq {K : ℕ} (hK : 0 < K) {β ε : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε) ^ (K - i) = β) :
    ε = epsAposteriori K β := eq_epsAposteriori_of_sum_choose_eq hK hβ (by linarith [hε.2]) heq

end EpsAposteriori

/-! ### Sample algorithms, compression index sets, and support indices -/

section Algorithms

section SubSample
variable {Δ : Type*} {K : ℕ}

/-- Canonical order-preserving restriction of `δ : Fin K → Δ` to `I : Finset (Fin K)`. -/
def subSample (δ : Fin K → Δ) (I : Finset (Fin K)) : Fin I.card → Δ :=
  fun j ↦ δ (I.orderEmbOfFin rfl j)

theorem subSample_def (δ : Fin K → Δ) (I : Finset (Fin K)) :
    subSample δ I = fun j ↦ δ (I.orderEmbOfFin rfl j) := by rfl

@[simp, grind =] theorem subSample_apply (δ : Fin K → Δ) (I : Finset (Fin K)) (j : Fin I.card) :
    subSample δ I j = δ (I.orderEmbOfFin rfl j) := by rfl
end SubSample

section Predicates
variable {Δ E : Type*}

/-- An algorithm `Alg : ∀ l, (Fin l → Δ) → Set E × E` is consistent with `C` if for every
sample length `l`, multisample `δ`, and index `i`, `(Alg l δ).1 ⊆ C (δ i)`. -/
def IsConsistentAlg (C : Δ → Set E) (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) : Prop :=
  ∀ (l : ℕ) (δ : Fin l → Δ) (i : Fin l), (Alg l δ).1 ⊆ C (δ i)

theorem isConsistentAlg_def (C : Δ → Set E) (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) :
    IsConsistentAlg C Alg ↔ ∀ (l : ℕ) (δ : Fin l → Δ) (i : Fin l), (Alg l δ).1 ⊆ C (δ i) := Iff.rfl

@[grind =] theorem isConsistentAlg_iff {C : Δ → Set E}
    {Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E} :
    IsConsistentAlg C Alg ↔ ∀ (l : ℕ) (δ : Fin l → Δ) (i : Fin l), (Alg l δ).1 ⊆ C (δ i) := Iff.rfl

/-- An index subset `I : Finset (Fin K)` is a compression index set for `Alg` on `δ` if running
`Alg` on `subSample δ I` gives the same `(S, x)` as running `Alg` on `δ`. -/
def IsCompressionIndexSet (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ} (δ : Fin K → Δ)
    (I : Finset (Fin K)) : Prop := Alg I.card (subSample δ I) = Alg K δ

theorem isCompressionIndexSet_def (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ}
    (δ : Fin K → Δ) (I : Finset (Fin K)) :
    IsCompressionIndexSet Alg δ I ↔ Alg I.card (subSample δ I) = Alg K δ := Iff.rfl

@[simp, grind =] theorem isCompressionIndexSet_iff {Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E} {K : ℕ}
    {δ : Fin K → Δ} {I : Finset (Fin K)} :
    IsCompressionIndexSet Alg δ I ↔ Alg I.card (subSample δ I) = Alg K δ := Iff.rfl

private lemma alg_congr_len (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E)
    {l K : ℕ} (hl : l = K) {f : Fin l → Δ} {g : Fin K → Δ}
    (hfg : ∀ i : Fin l, f i = g (Fin.cast hl i)) : Alg l f = Alg K g := by
  subst hl; congr 1; exact funext hfg

private lemma alg_congr_finset (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ}
    (δ : Fin K → Δ) {I J : Finset (Fin K)} (hIJ : I = J) :
    Alg I.card (subSample δ I) = Alg J.card (subSample δ J) := by subst hIJ; rfl

private lemma alg_subSample_singleton (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E)
    {K : ℕ} (δ : Fin K → Δ) (a : Fin K) :
    Alg ({a} : Finset (Fin K)).card (subSample δ {a}) = Alg 1 ![δ a] := by
  refine alg_congr_len Alg (Finset.card_singleton a) fun j ↦ ?_
  have hcast : Fin.cast (Finset.card_singleton a) j = 0 := Subsingleton.elim _ _
  have hord : ({a} : Finset (Fin K)).orderEmbOfFin rfl j =
      ({a} : Finset (Fin K)).orderEmbOfFin (Finset.card_singleton a) 0 := by
    rw [← hcast]
    exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := rfl)
      (h' := Finset.card_singleton a)).mpr rfl
  rw [subSample_apply, hord, Finset.orderEmbOfFin_singleton, hcast]; rfl

private lemma alg_subSample_erase_finTwo (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E)
    (δ : Fin 2 → Δ) (i : Fin 2) :
    Alg (Finset.univ.erase i).card (subSample δ (Finset.univ.erase i)) = Alg 1 ![δ (1 - i)] := by
  fin_cases i
  · exact (alg_congr_finset Alg δ (by decide : Finset.univ.erase (0 : Fin 2) = {1})).trans
      (alg_subSample_singleton Alg δ 1)
  · exact (alg_congr_finset Alg δ (by decide : Finset.univ.erase (1 : Fin 2) = {0})).trans
      (alg_subSample_singleton Alg δ 0)

/-- The full index set `Finset.univ` is always a compression index set. -/
theorem isCompressionIndexSet_univ (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ}
    (δ : Fin K → Δ) : IsCompressionIndexSet Alg δ Finset.univ := by
  have hcard : (Finset.univ : Finset (Fin K)).card = K := Finset.card_fin K
  have hemb : (Finset.univ : Finset (Fin K)).orderEmbOfFin hcard = RelEmbedding.refl (· ≤ ·) :=
    (Finset.orderEmbOfFin_unique' hcard fun _ ↦ Finset.mem_univ _).symm
  rw [isCompressionIndexSet_iff]; refine alg_congr_len Alg hcard fun j ↦ ?_
  have h1 : (Finset.univ : Finset (Fin K)).orderEmbOfFin rfl j =
      (Finset.univ : Finset (Fin K)).orderEmbOfFin hcard (Fin.cast hcard j) :=
    (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := rfl) (h' := hcard)).mpr rfl
  rw [subSample_apply, h1, hemb]; rfl

/-- Index `i : Fin K` is a support index for `Alg` on `δ` if removing `i` changes `Alg`'s output. -/
def IsSupportIndex (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ} (δ : Fin K → Δ)
    (i : Fin K) : Prop :=
  Alg (Finset.univ.erase i).card (subSample δ (Finset.univ.erase i)) ≠ Alg K δ

theorem isSupportIndex_def (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ} (δ : Fin K → Δ)
    (i : Fin K) : IsSupportIndex Alg δ i ↔
      Alg (Finset.univ.erase i).card (subSample δ (Finset.univ.erase i)) ≠ Alg K δ := Iff.rfl

@[simp, grind =] theorem isSupportIndex_iff {Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E} {K : ℕ}
    {δ : Fin K → Δ} {i : Fin K} : IsSupportIndex Alg δ i ↔
      Alg (Finset.univ.erase i).card (subSample δ (Finset.univ.erase i)) ≠ Alg K δ := Iff.rfl

/-- The finite set of support indices of `Alg` on `δ : Fin K → Δ`. -/
noncomputable def supportIndexSet (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ}
    (δ : Fin K → Δ) : Finset (Fin K) :=
  @Finset.filter (Fin K) (IsSupportIndex Alg δ) (Classical.decPred _) Finset.univ

theorem supportIndexSet_def (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ} (δ : Fin K → Δ) :
    supportIndexSet Alg δ =
      @Finset.filter (Fin K) (IsSupportIndex Alg δ) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_supportIndexSet_iff {Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E} {K : ℕ}
    {δ : Fin K → Δ} {i : Fin K} : i ∈ supportIndexSet Alg δ ↔ IsSupportIndex Alg δ i := by
  simp [supportIndexSet_def]

/-- Cardinality of `supportIndexSet` is bounded by `K`. -/
theorem supportIndexSet_card_le (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) {K : ℕ}
    (δ : Fin K → Δ) : (supportIndexSet Alg δ).card ≤ K :=
  (Finset.card_le_univ _).trans_eq (Finset.card_fin K)

/-- An algorithm `Alg` is non-degenerate at sample size `K` under `P` if, `P^K`-almost surely,
`supportIndexSet Alg δ` is a compression index set. -/
def IsNonDegenerateAlg [MeasurableSpace Δ] (P : Measure Δ)
    (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) (K : ℕ) : Prop :=
  ∀ᵐ δ ∂Measure.pi (fun _ : Fin K ↦ P), IsCompressionIndexSet Alg δ (supportIndexSet Alg δ)

theorem isNonDegenerateAlg_def [MeasurableSpace Δ] (P : Measure Δ)
    (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E) (K : ℕ) : IsNonDegenerateAlg P Alg K ↔
      ∀ᵐ δ ∂Measure.pi (fun _ : Fin K ↦ P), IsCompressionIndexSet Alg δ (supportIndexSet Alg δ) :=
  Iff.rfl

@[grind =] theorem isNonDegenerateAlg_iff [MeasurableSpace Δ] {P : Measure Δ}
    {Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E} {K : ℕ} : IsNonDegenerateAlg P Alg K ↔
      ∀ᵐ δ ∂Measure.pi (fun _ : Fin K ↦ P), IsCompressionIndexSet Alg δ (supportIndexSet Alg δ) :=
  Iff.rfl
end Predicates
end Algorithms

/-! ### General compression-learning probability bound over `Measure.pi` -/

section CompressionBound
variable {Δ E : Type*} [MeasurableSpace Δ]

private lemma sum_powersetCard_eq_choose {K m : ℕ} (f : ℕ → ℝ) :
    ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin K) ↦ J.card < m), f J.card =
      ∑ i ∈ Finset.range m, (K.choose i : ℝ) * f i := by
  have hpart : Finset.univ.filter (fun J : Finset (Fin K) ↦ J.card < m) =
      (Finset.range m).biUnion (fun i ↦ Finset.univ.powersetCard i) := by
    ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨J.card, h, rfl⟩, fun ⟨i, hi, hcard⟩ ↦ hcard ▸ hi⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range m)
      (fun i ↦ (Finset.univ : Finset (Fin K)).powersetCard i) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro J hJi hJj
    rw [Finset.mem_powersetCard] at hJi hJj; exact hij (hJi.2.symm.trans hJj.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ J ∈ (Finset.univ : Finset (Fin K)).powersetCard i, f J.card =
      ∑ _J ∈ (Finset.univ : Finset (Fin K)).powersetCard i, f i :=
    Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

private lemma measurePreserving_piEquivPiSubtypeProd_finset (P : Measure Δ) [SigmaFinite P]
    {K : ℕ} (J : Finset (Fin K)) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K ↦ Δ) (fun i ↦ i ∈ J))
      (Measure.pi fun _ : Fin K ↦ P)
      ((Measure.pi fun _ : ↥J ↦ P).prod (Measure.pi fun _ : {i : Fin K // i ∉ J} ↦ P)) := by
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin K ↦ P) (fun i ↦ i ∈ J)
  have hpi : @Measure.pi ↥J (fun _ ↦ Δ) (Subtype.fintype (fun i ↦ i ∈ J)) _ (fun _ ↦ P) =
      Measure.pi (fun _ : ↥J ↦ P) := by congr 1; exact Subsingleton.elim _ _
  rwa [hpi] at he

private lemma measureReal_compressionSubset_le (P : Measure Δ) [IsProbabilityMeasure P]
    {K : ℕ} (C : Δ → Set E) (J : Finset (Fin K)) (SJ : (↥J → Δ) → Set E)
    {εJ : ℝ} (hε0 : 0 ≤ εJ) (hε1 : εJ ≤ 1)
    (hb : ∀ δJ : ↥J → Δ, NullMeasurableSet {ω | SJ δJ ⊆ C ω} P)
    (hm : NullMeasurableSet {δ : Fin K → Δ | (∀ r ∉ J, SJ (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
      εJ < setViolation P C (SJ (fun j ↦ δ j.1))} (Measure.pi (fun _ : Fin K ↦ P))) :
    (Measure.pi (fun _ : Fin K ↦ P)).real {δ : Fin K → Δ |
      (∀ r ∉ J, SJ (fun j ↦ δ j.1) ⊆ C (δ r)) ∧ εJ < setViolation P C (SJ (fun j ↦ δ j.1))} ≤
      (1 - εJ) ^ (K - J.card) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K ↦ Δ) (fun i ↦ i ∈ J)
  let EJ : Set (Fin K → Δ) := {δ |
    (∀ r ∉ J, SJ (fun j ↦ δ j.1) ⊆ C (δ r)) ∧ εJ < setViolation P C (SJ (fun j ↦ δ j.1))}
  have hes := (measurePreserving_piEquivPiSubtypeProd_finset P J).symm e
  have hcard_compl : Fintype.card {i : Fin K // i ∉ J} = K - J.card := by simp [Fintype.card_fin]
  have hsec : ∀ δJ : ↥J → Δ,
      (Measure.pi fun _ : {i : Fin K // i ∉ J} ↦ P) (Prod.mk δJ ⁻¹' (e.symm ⁻¹' EJ)) ≤
        (ENNReal.ofReal (1 - εJ)) ^ (K - J.card) := by
    intro δJ
    have hleft : ∀ δJc : {i : Fin K // i ∉ J} → Δ,
        (fun j : ↥J ↦ e.symm (δJ, δJc) j.1) = δJ := fun δJc ↦ by ext ⟨j, hj⟩; simp [e, hj]
    by_cases hbad : εJ < setViolation P C (SJ δJ)
    · have hsub_eq : Prod.mk δJ ⁻¹' (e.symm ⁻¹' EJ) =
          Set.univ.pi (fun _ : {i : Fin K // i ∉ J} ↦ {ω : Δ | SJ δJ ⊆ C ω}) := by
        ext δJc; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, EJ, hleft δJc]
        exact ⟨fun h ⟨r, hr⟩ ↦ by simpa [e, hr] using h.1 r hr,
          fun h ↦ ⟨fun r hr ↦ by simpa [e, hr] using h ⟨r, hr⟩, hbad⟩⟩
      rw [hsub_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_compl]
      exact pow_le_pow_left'
        (measure_subset_le_ofReal_one_sub_of_lt_setViolation hε0 hbad (hb δJ)) _
    · have hempty : Prod.mk δJ ⁻¹' (e.symm ⁻¹' EJ) = ∅ := by
        ext δJc; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, EJ, hleft δJc]; exact fun h ↦ hbad h.2
      rw [hempty, measure_empty]; simp
  have hle_enn : Measure.pi (fun _ : Fin K ↦ P) EJ ≤
      ENNReal.ofReal ((1 - εJ) ^ (K - J.card)) := by
    rw [← hes.measure_preimage_equiv EJ,
      Measure.prod_apply₀ (hm.preimage hes.quasiMeasurePreserving)]
    refine (lintegral_mono hsec).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow (sub_nonneg.mpr hε1)]
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (sub_nonneg.mpr hε1) _) hle_enn

private lemma nullMeasurableSet_compressionEvent_of_prod (P : Measure Δ) [IsProbabilityMeasure P]
    {K : ℕ} (C : Δ → Set E) (J : Finset (Fin K)) (SJ : (↥J → Δ) → Set E) (εJ : ℝ)
    (ha : NullMeasurableSet {δJ : ↥J → Δ | εJ < setViolation P C (SJ δJ)}
      (Measure.pi (fun _ : ↥J ↦ P)))
    (hbj : NullMeasurableSet {p : (↥J → Δ) × Δ | SJ p.1 ⊆ C p.2}
      ((Measure.pi (fun _ : ↥J ↦ P)).prod P)) :
    NullMeasurableSet {δ : Fin K → Δ | (∀ r ∉ J, SJ (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
      εJ < setViolation P C (SJ (fun j ↦ δ j.1))} (Measure.pi (fun _ : Fin K ↦ P)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin K ↦ Δ) (fun i ↦ i ∈ J)
  have he := measurePreserving_piEquivPiSubtypeProd_finset P J
  have hbad : NullMeasurableSet (({δJ : ↥J → Δ | εJ < setViolation P C (SJ δJ)}) ×ˢ
      (Set.univ : Set ({i : Fin K // i ∉ J} → Δ)))
      ((Measure.pi fun _ : ↥J ↦ P).prod (Measure.pi fun _ : {i : Fin K // i ∉ J} ↦ P)) :=
    ha.prod MeasurableSet.univ.nullMeasurableSet
  have hgood : ∀ r : {i : Fin K // i ∉ J},
      NullMeasurableSet {q : (↥J → Δ) × ({i : Fin K // i ∉ J} → Δ) | SJ q.1 ⊆ C (q.2 r)}
        ((Measure.pi fun _ : ↥J ↦ P).prod (Measure.pi fun _ : {i : Fin K // i ∉ J} ↦ P)) :=
    fun r ↦ hbj.preimage ((MeasurePreserving.id _).prod
      (measurePreserving_eval (fun _ : {i : Fin K // i ∉ J} ↦ P) r)).quasiMeasurePreserving
  have hpre : e ⁻¹' ((⋂ r : {i : Fin K // i ∉ J},
        {q : (↥J → Δ) × ({i : Fin K // i ∉ J} → Δ) | SJ q.1 ⊆ C (q.2 r)}) ∩
      (({δJ : ↥J → Δ | εJ < setViolation P C (SJ δJ)}) ×ˢ Set.univ)) =
      {δ : Fin K → Δ | (∀ r ∉ J, SJ (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        εJ < setViolation P C (SJ (fun j ↦ δ j.1))} := by
    ext δ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true, e]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r hr ↦ h1 ⟨r, hr⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ h1 r.1 r.2, h2⟩⟩
  rw [← hpre]
  exact ((NullMeasurableSet.iInter hgood).inter hbad).preimage he.quasiMeasurePreserving

private lemma measureReal_union_compression_le (P : Measure Δ) [IsProbabilityMeasure P]
    {K m : ℕ} (C : Δ → Set E) (A : Set (Fin K → Δ)) (ε : ℕ → ℝ)
    (hε : ∀ i < m, 0 ≤ ε i ∧ ε i ≤ 1) (SJ : ∀ J : Finset (Fin K), (↥J → Δ) → Set E)
    (hb : ∀ (J : Finset (Fin K)), J.card < m →
      ∀ δJ : ↥J → Δ, NullMeasurableSet {ω | SJ J δJ ⊆ C ω} P)
    (hm : ∀ (J : Finset (Fin K)), J.card < m →
      NullMeasurableSet {δ : Fin K → Δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))} (Measure.pi (fun _ : Fin K ↦ P)))
    (hcover : A ≤ᵐ[Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ J ∈ Finset.univ.filter (fun J : Finset (Fin K) ↦ J.card < m),
        {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
          ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))}) :
    (Measure.pi (fun _ : Fin K ↦ P)).real A ≤
      ∑ i ∈ Finset.range m, (K.choose i : ℝ) * (1 - ε i) ^ (K - i) := by
  let μK := Measure.pi (fun _ : Fin K ↦ P)
  let EJ : Finset (Fin K) → Set (Fin K → Δ) := fun J ↦
    {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
      ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))}
  have h1 := ENNReal.toReal_mono (measure_ne_top μK _) (measure_mono_ae hcover)
  have h2 := measureReal_biUnion_finset_le
    (Finset.univ.filter (fun J : Finset (Fin K) ↦ J.card < m)) EJ (μ := μK)
  have h3 : ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin K) ↦ J.card < m), μK.real (EJ J) ≤
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin K) ↦ J.card < m),
        (1 - ε J.card) ^ (K - J.card) := Finset.sum_le_sum fun J hJ ↦ by
    have hJm : J.card < m := (Finset.mem_filter.mp hJ).2
    exact measureReal_compressionSubset_le P C J (SJ J) (hε J.card hJm).1 (hε J.card hJm).2
      (hb J hJm) (hm J hJm)
  exact (h1.trans h2).trans (h3.trans_eq (sum_powersetCard_eq_choose fun i ↦ (1 - ε i) ^ (K - i)))

/-- General compression-learning probability bound under null-measurability of each compression
branch event `EJ`. -/
theorem measureReal_setViolation_gt_le_of_nullMeasurable (P : Measure Δ) [IsProbabilityMeasure P]
    (K : ℕ) (C : Δ → Set E) (S : (Fin K → Δ) → Set E) (c : (Fin K → Δ) → ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i < K, 0 ≤ ε i ∧ ε i ≤ 1) (SJ : ∀ J : Finset (Fin K), (↥J → Δ) → Set E)
    (hb : ∀ (J : Finset (Fin K)), J.card < K →
      ∀ δJ : ↥J → Δ, NullMeasurableSet {ω | SJ J δJ ⊆ C ω} P)
    (hm : ∀ (J : Finset (Fin K)), J.card < K →
      NullMeasurableSet {δ : Fin K → Δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))} (Measure.pi (fun _ : Fin K ↦ P)))
    (hc : {δ : Fin K → Δ | ε (c δ) < setViolation P C (S δ)} ≤ᵐ[Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ (J : Finset (Fin K)) (_ : J.card < K), {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))}) :
    (Measure.pi (fun _ : Fin K ↦ P)).real {δ | ε (c δ) < setViolation P C (S δ)} ≤
      ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε i) ^ (K - i) := by
  refine measureReal_union_compression_le P C _ ε hε SJ hb hm (hc.mono fun δ hδ ↦ ?_)
  simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and] using hδ

/-- General compression-learning probability bound via Fubini/Tonelli over `Measure.pi`
assuming marginal null-measurability of violation sets and joint null-measurability of
`SJ J δJ ⊆ C ω`. -/
theorem measureReal_setViolation_gt_le (P : Measure Δ) [IsProbabilityMeasure P] (K : ℕ)
    (C : Δ → Set E) (S : (Fin K → Δ) → Set E) (c : (Fin K → Δ) → ℕ) (ε : ℕ → ℝ)
    (hε : ∀ i < K, 0 ≤ ε i ∧ ε i ≤ 1) (SJ : ∀ J : Finset (Fin K), (↥J → Δ) → Set E)
    (ha : ∀ (J : Finset (Fin K)), J.card < K → NullMeasurableSet
      {δJ : ↥J → Δ | ε J.card < setViolation P C (SJ J δJ)} (Measure.pi (fun _ : ↥J ↦ P)))
    (hb : ∀ (J : Finset (Fin K)), J.card < K →
      ∀ δJ : ↥J → Δ, NullMeasurableSet {ω | SJ J δJ ⊆ C ω} P)
    (hb_joint : ∀ (J : Finset (Fin K)), J.card < K → NullMeasurableSet
      {p : (↥J → Δ) × Δ | SJ J p.1 ⊆ C p.2} ((Measure.pi (fun _ : ↥J ↦ P)).prod P))
    (hc : {δ : Fin K → Δ | ε (c δ) < setViolation P C (S δ)} ≤ᵐ[Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ (J : Finset (Fin K)) (_ : J.card < K), {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))}) :
    (Measure.pi (fun _ : Fin K ↦ P)).real {δ | ε (c δ) < setViolation P C (S δ)} ≤
      ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε i) ^ (K - i) :=
  measureReal_setViolation_gt_le_of_nullMeasurable P K C S c ε hε SJ hb
    (fun J hJK ↦ nullMeasurableSet_compressionEvent_of_prod P C J (SJ J) (ε J.card)
      (ha J hJK) (hb_joint J hJK)) hc

/-- A posteriori specialization with `ε k := if k < K then epsAposteriori K β else 1`. -/
theorem measureReal_setViolation_gt_epsAposteriori_le (P : Measure Δ) [IsProbabilityMeasure P]
    {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (C : Δ → Set E)
    (S : (Fin K → Δ) → Set E) (c : (Fin K → Δ) → ℕ) (SJ : ∀ J : Finset (Fin K), (↥J → Δ) → Set E)
    (ha : ∀ (J : Finset (Fin K)), J.card < K → NullMeasurableSet
      {δJ : ↥J → Δ | epsAposteriori K β < setViolation P C (SJ J δJ)}
      (Measure.pi (fun _ : ↥J ↦ P)))
    (hb : ∀ (J : Finset (Fin K)), J.card < K →
      ∀ δJ : ↥J → Δ, NullMeasurableSet {ω | SJ J δJ ⊆ C ω} P)
    (hb_joint : ∀ (J : Finset (Fin K)), J.card < K → NullMeasurableSet
      {p : (↥J → Δ) × Δ | SJ J p.1 ⊆ C p.2} ((Measure.pi (fun _ : ↥J ↦ P)).prod P))
    (hc : {δ : Fin K → Δ | (if c δ < K then epsAposteriori K β else 1) < setViolation P C (S δ)}
        ≤ᵐ[Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ (J : Finset (Fin K)) (_ : J.card < K), {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        epsAposteriori K β < setViolation P C (SJ J (fun j ↦ δ j.1))}) :
    (Measure.pi (fun _ : Fin K ↦ P)).real
      {δ | (if c δ < K then epsAposteriori K β else 1) < setViolation P C (S δ)} ≤ β := by
  let ε : ℕ → ℝ := fun k ↦ if k < K then epsAposteriori K β else 1
  have hε : ∀ i < K, 0 ≤ ε i ∧ ε i ≤ 1 := fun i hi ↦ by
    simp only [ε, hi, ↓reduceIte]
    exact ⟨(epsAposteriori_pos hK hβ).le, (epsAposteriori_lt_one hK hβ).le⟩
  have ha' : ∀ J : Finset (Fin K), J.card < K → NullMeasurableSet
      {δJ : ↥J → Δ | ε J.card < setViolation P C (SJ J δJ)} (Measure.pi (fun _ : ↥J ↦ P)) :=
    fun J hJK ↦ by simpa [ε, hJK] using ha J hJK
  have hc' : {δ : Fin K → Δ | ε (c δ) < setViolation P C (S δ)} ≤ᵐ[
        Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ (J : Finset (Fin K)) (_ : J.card < K), {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        ε J.card < setViolation P C (SJ J (fun j ↦ δ j.1))} := by
    refine hc.mono fun δ hδ hlt ↦ ?_
    simp only [ε, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hδ ⊢
    obtain ⟨J, hJK, h1, h2⟩ := hδ hlt; exact ⟨J, hJK, h1, by simpa [hJK] using h2⟩
  refine (measureReal_setViolation_gt_le P K C S c ε hε SJ ha' hb hb_joint hc').trans_eq ?_
  have hsum : ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - ε i) ^ (K - i) =
      ∑ i ∈ Finset.range K, (K.choose i : ℝ) * (1 - epsAposteriori K β) ^ (K - i) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ε, Finset.mem_range.mp hi]
  rw [hsum, sum_choose_mul_one_sub_epsAposteriori_eq hK hβ]

/-- Fixed-level specialization for a.e. compression cardinality `≤ d < K` and `εbar ∈ [0, 1]`. -/
theorem measureReal_setViolation_gt_const_le_of_card_le (P : Measure Δ) [IsProbabilityMeasure P]
    {K d : ℕ} (hd : d < K) {εbar : ℝ} (hεbar : εbar ∈ Set.Icc (0 : ℝ) 1) (C : Δ → Set E)
    (S : (Fin K → Δ) → Set E) (c : (Fin K → Δ) → ℕ) (SJ : ∀ J : Finset (Fin K), (↥J → Δ) → Set E)
    (hcd : ∀ᵐ δ ∂Measure.pi (fun _ : Fin K ↦ P), c δ ≤ d)
    (ha : ∀ (J : Finset (Fin K)), J.card ≤ d → NullMeasurableSet
      {δJ : ↥J → Δ | εbar < setViolation P C (SJ J δJ)} (Measure.pi (fun _ : ↥J ↦ P)))
    (hb : ∀ (J : Finset (Fin K)), J.card ≤ d →
      ∀ δJ : ↥J → Δ, NullMeasurableSet {ω | SJ J δJ ⊆ C ω} P)
    (hb_joint : ∀ (J : Finset (Fin K)), J.card ≤ d → NullMeasurableSet
      {p : (↥J → Δ) × Δ | SJ J p.1 ⊆ C p.2} ((Measure.pi (fun _ : ↥J ↦ P)).prod P))
    (hc : {δ : Fin K → Δ | εbar < setViolation P C (S δ)} ≤ᵐ[Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ (J : Finset (Fin K)), {δ | J.card ≤ c δ ∧
        (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        εbar < setViolation P C (SJ J (fun j ↦ δ j.1))}) :
    (Measure.pi (fun _ : Fin K ↦ P)).real {δ | εbar < setViolation P C (S δ)} ≤
      ∑ i ∈ Finset.range (d + 1), (K.choose i : ℝ) * (1 - εbar) ^ (K - i) := by
  have _ := hd
  refine measureReal_union_compression_le P C _ (fun _ ↦ εbar) (fun _ _ ↦ hεbar) SJ
    (fun J hJd ↦ hb J (Nat.lt_succ_iff.mp hJd))
    (fun J hJd ↦ nullMeasurableSet_compressionEvent_of_prod P C J (SJ J) εbar
      (ha J (Nat.lt_succ_iff.mp hJd)) (hb_joint J (Nat.lt_succ_iff.mp hJd))) ?_
  filter_upwards [hcd, hc] with δ hδc hδu hlt
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and] at hδu ⊢
  obtain ⟨J, hJc, h1, h2⟩ := hδu hlt; exact ⟨J, Nat.lt_succ_of_le (hJc.trans hδc), h1, h2⟩

/-- End-to-end a posteriori confidence bound for any consistent, non-degenerate algorithm. -/
theorem measureReal_setViolation_gt_epsAposteriori_le_of_alg (P : Measure Δ)
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (C : Δ → Set E) (Alg : ∀ l : ℕ, (Fin l → Δ) → Set E × E)
    (hcons : IsConsistentAlg C Alg) (hnd : IsNonDegenerateAlg P Alg K)
    (ha : ∀ (J : Finset (Fin K)), J.card < K →
      NullMeasurableSet {δJ : ↥J → Δ | epsAposteriori K β <
        setViolation P C (Alg J.card fun j ↦ δJ (J.orderIsoOfFin rfl j)).1}
        (Measure.pi (fun _ : ↥J ↦ P)))
    (hb : ∀ (J : Finset (Fin K)), J.card < K → ∀ δJ : ↥J → Δ, NullMeasurableSet
      {ω | (Alg J.card fun j ↦ δJ (J.orderIsoOfFin rfl j)).1 ⊆ C ω} P)
    (hb_joint : ∀ (J : Finset (Fin K)), J.card < K → NullMeasurableSet
      {p : (↥J → Δ) × Δ | (Alg J.card fun j ↦ p.1 (J.orderIsoOfFin rfl j)).1 ⊆ C p.2}
      ((Measure.pi (fun _ : ↥J ↦ P)).prod P)) :
    (Measure.pi (fun _ : Fin K ↦ P)).real
      {δ | (if (supportIndexSet Alg δ).card < K then epsAposteriori K β else 1) <
        setViolation P C (Alg K δ).1} ≤ β := by
  let SJ : ∀ J : Finset (Fin K), (↥J → Δ) → Set E := fun J δJ ↦
    (Alg J.card fun j ↦ δJ (J.orderIsoOfFin rfl j)).1
  have hc : {δ : Fin K → Δ | (if (supportIndexSet Alg δ).card < K then epsAposteriori K β else 1) <
        setViolation P C (Alg K δ).1} ≤ᵐ[Measure.pi (fun _ : Fin K ↦ P)]
      ⋃ (J : Finset (Fin K)) (_ : J.card < K), {δ | (∀ r ∉ J, SJ J (fun j ↦ δ j.1) ⊆ C (δ r)) ∧
        epsAposteriori K β < setViolation P C (SJ J (fun j ↦ δ j.1))} := by
    filter_upwards [hnd] with δ hcomp hlt
    have hlt_card : (supportIndexSet Alg δ).card < K := by
      by_contra hnot; simp only [hnot, ↓reduceIte] at hlt
      exact absurd hlt (not_lt.mpr (setViolation_le_one P C _))
    simp only [hlt_card, ↓reduceIte] at hlt
    have hSJ_eq : SJ (supportIndexSet Alg δ) (fun j ↦ δ j.1) = (Alg K δ).1 := by
      dsimp only [SJ]
      rw [show (fun j : Fin (supportIndexSet Alg δ).card ↦
            δ ((supportIndexSet Alg δ).orderIsoOfFin rfl j).1) =
            subSample δ (supportIndexSet Alg δ) by
          ext j; simp [subSample_apply, Finset.coe_orderIsoOfFin_apply],
        isCompressionIndexSet_iff.mp hcomp]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨supportIndexSet Alg δ, hlt_card, fun r _ ↦ ?_, by rwa [hSJ_eq]⟩
    rw [hSJ_eq]; exact hcons K δ r
  exact measureReal_setViolation_gt_epsAposteriori_le P hK hβ C
    (fun δ ↦ (Alg K δ).1) (fun δ ↦ (supportIndexSet Alg δ).card) SJ ha hb hb_joint hc
end CompressionBound

/-! ### Nontrivial witnesses: 1D interval threshold and Fin 3 cyclic scheme -/

section Witnesses

section IntervalWitness

/-- Uniform Lebesgue probability measure restricted to `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure_def, Real.volume_Icc]⟩

instance nullSingletonClass_unitIntervalMeasure : NullSingletonClass unitIntervalMeasure :=
  ⟨fun x ↦ by
    rw [unitIntervalMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton⟩

/-- Exact pointwise violation under `unitIntervalMeasure` for `C δ = {x : ℝ | δ ≤ x}`. -/
theorem pointViolation_unitIntervalMeasure_Ici (x : ℝ) :
    pointViolation unitIntervalMeasure (fun δ : ℝ ↦ {y : ℝ | δ ≤ y}) x =
      1 - max 0 (min 1 x) := by
  rw [pointViolation_apply, show {δ : ℝ | x ∉ {y : ℝ | δ ≤ y}} = Set.Ioi x by ext δ; simp,
    unitIntervalMeasure_def, Measure.real, Measure.restrict_apply measurableSet_Ioi]
  rcases le_total x 0 with hx0 | hx0
  · have hvol : volume (Set.Ioi x ∩ Set.Icc (0 : ℝ) 1) = 1 := le_antisymm
      ((measure_mono Set.inter_subset_right).trans (by simp [Real.volume_Icc]))
      ((by simp [Real.volume_Ioc] : (1 : ℝ≥0∞) ≤ volume (Set.Ioc (0 : ℝ) 1)).trans
        (measure_mono fun y hy ↦ ⟨hx0.trans_lt hy.1, hy.1.le, hy.2⟩))
    rw [hvol]; simp [hx0, min_eq_right (hx0.trans zero_le_one)]
  · rcases le_total x 1 with hx1 | hx1
    · rw [show Set.Ioi x ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨hxy, _, hy1⟩ ↦ ⟨hxy, hy1⟩, fun ⟨hxy, hy1⟩ ↦ ⟨hxy, hx0.trans hxy.le, hy1⟩⟩,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx1)]; simp [hx0, hx1]
    · rw [show Set.Ioi x ∩ Set.Icc (0 : ℝ) 1 = ∅ by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, _, h2⟩; linarith,
        measure_empty, ENNReal.toReal_zero]; simp [hx1]

/-- Exact set violation under `unitIntervalMeasure` for upper rays `Set.Ici a`. -/
theorem setViolation_unitIntervalMeasure_Ici (a : ℝ) :
    setViolation unitIntervalMeasure (fun δ : ℝ ↦ {y : ℝ | δ ≤ y}) (Set.Ici a) =
      1 - max 0 (min 1 a) := by
  refine le_antisymm ?_ ?_
  · refine setViolation_le_of_forall unitIntervalMeasure _ _ (by
      have h1 : max 0 (min 1 a) ≤ 1 := max_le zero_le_one (min_le_left 1 a); linarith) fun x hx ↦ ?_
    rw [pointViolation_unitIntervalMeasure_Ici]
    linarith [max_le_max_left (0 : ℝ) (min_le_min_left 1 hx)]
  · rw [← pointViolation_unitIntervalMeasure_Ici a]
    exact pointViolation_le_setViolation unitIntervalMeasure _ Set.self_mem_Ici

/-- Sample-maximum algorithm returning `(Set.Ici (max δ), max δ)` for `l ≥ 1`. -/
noncomputable def intervalThresholdAlg : ∀ l : ℕ, (Fin l → ℝ) → Set ℝ × ℝ
  | 0 => fun _ ↦ (Set.univ, 0)
  | _ + 1 => fun δ ↦ let m := Finset.univ.sup' Finset.univ_nonempty δ; (Set.Ici m, m)

private lemma finTwo_sup'_eq_max (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-- Consistency of `intervalThresholdAlg` for threshold constraints `C δ = {x | δ ≤ x}`. -/
theorem isConsistentAlg_intervalThresholdAlg :
    IsConsistentAlg (fun δ : ℝ ↦ {y : ℝ | δ ≤ y}) intervalThresholdAlg := by
  intro l δ i; cases l with
  | zero => exact i.elim0
  | succ _ => intro x hx; exact (Finset.le_sup' δ (Finset.mem_univ i)).trans hx

/-- Non-degeneracy of `intervalThresholdAlg` at sample size `K = 2` under `unitIntervalMeasure`. -/
theorem isNonDegenerateAlg_intervalThresholdAlg :
    IsNonDegenerateAlg unitIntervalMeasure intervalThresholdAlg 2 := by
  rw [isNonDegenerateAlg_iff]
  have hne : ∀ᵐ δ : Fin 2 → ℝ ∂Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure), δ 0 ≠ δ 1 := by
    let μ := Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure)
    have hnull : μ {δ : Fin 2 → ℝ | δ 0 = δ 1} = 0 := by
      let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
      have he := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ unitIntervalMeasure)
      rw [show {δ : Fin 2 → ℝ | δ 0 = δ 1} = e ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by ext δ; simp [e],
        he.measure_preimage_equiv,
        Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left
        (measurableSet_eq_fun measurable_fst measurable_snd)).aemeasurable).mpr ?_
      filter_upwards with x
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
        measure_singleton]; rfl
    exact ae_iff.mpr (by simpa [Set.compl_def] using hnull)
  have h1_eval : ∀ x : ℝ, intervalThresholdAlg 1 ![x] = (Set.Ici x, x) := fun x ↦ by
    simp [intervalThresholdAlg]
  filter_upwards [hne] with δ hδ
  have hstep : ∀ k : Fin 2, δ (1 - k) < δ k →
      IsCompressionIndexSet intervalThresholdAlg δ (supportIndexSet intervalThresholdAlg δ) := by
    intro k hk
    have hmax : max (δ 0) (δ 1) = δ k := by
      fin_cases k <;> dsimp at hk ⊢
      · exact max_eq_left hk.le
      · exact max_eq_right hk.le
    have h2 : intervalThresholdAlg 2 δ = (Set.Ici (δ k), δ k) := by
      simp [intervalThresholdAlg, finTwo_sup'_eq_max, hmax]
    have hsup : supportIndexSet intervalThresholdAlg δ = {k} := by
      ext i; rw [mem_supportIndexSet_iff, isSupportIndex_iff,
        alg_subSample_erase_finTwo intervalThresholdAlg, h1_eval, h2]
      by_cases hik : i = k
      · subst hik; simp [hk.ne]
      · have hi1 : 1 - i = k := by fin_cases i <;> fin_cases k <;> simp_all
        simp [hi1, hik]
    rw [isCompressionIndexSet_iff, hsup, alg_subSample_singleton intervalThresholdAlg, h1_eval, h2]
  rcases lt_or_gt_of_ne hδ with h01 | h10
  · exact hstep 1 h01
  · exact hstep 0 h10

/-- Exact failure probability `(1 - εbar)^2` for `intervalThresholdAlg` with `K = 2` on `[0, 1]`. -/
theorem measureReal_unitIntervalMeasure_piTwo_intervalThreshold_eq {εbar : ℝ}
    (hεbar : εbar ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure).real
      {δ : Fin 2 → ℝ | εbar < setViolation unitIntervalMeasure
        (fun ω : ℝ ↦ {y : ℝ | ω ≤ y}) (intervalThresholdAlg 2 δ).1} = (1 - εbar) ^ 2 := by
  let μ2 := Measure.pi (fun _ : Fin 2 ↦ unitIntervalMeasure)
  have hset_ae : {δ : Fin 2 → ℝ | εbar < setViolation unitIntervalMeasure
        (fun ω : ℝ ↦ {y : ℝ | ω ≤ y}) (intervalThresholdAlg 2 δ).1} =ᵐ[μ2]
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Iio (1 - εbar)) := by
    have hae01 : ∀ᵐ δ : Fin 2 → ℝ ∂μ2, ∀ i : Fin 2, δ i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff, show {δ : Fin 2 → ℝ | ¬ ∀ i : Fin 2, δ i ∈ Set.Icc (0 : ℝ) 1} =
          ⋃ i : Fin 2, Function.eval i ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ by
        ext δ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff,
          not_forall]]
      refine measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ ?_
      rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Icc.compl]; simp
    filter_upwards [hae01] with δ hδ01
    have hviol : setViolation unitIntervalMeasure (fun ω : ℝ ↦ {y : ℝ | ω ≤ y})
        (intervalThresholdAlg 2 δ).1 = 1 - max (δ 0) (δ 1) := by
      rw [show (intervalThresholdAlg 2 δ).1 = Set.Ici (max (δ 0) (δ 1)) by
          simp [intervalThresholdAlg, finTwo_sup'_eq_max],
        setViolation_unitIntervalMeasure_Ici]
      simp [le_max_of_le_left (hδ01 0).1, max_le (hδ01 0).2 (hδ01 1).2]
    simp only [hviol, Set.mem_univ_pi, Set.mem_Iio]
    refine ⟨fun h i ↦ ?_, fun h ↦ by linarith [max_lt (h 0) (h 1)]⟩
    fin_cases i <;> dsimp <;> linarith [le_max_left (δ 0) (δ 1), le_max_right (δ 0) (δ 1)]
  rw [measureReal_congr hset_ae, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
  have hunit : unitIntervalMeasure (Set.Iio (1 - εbar)) = ENNReal.ofReal (1 - εbar) := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iio,
      show Set.Iio (1 - εbar) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (1 - εbar) by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨hy1, hy0, _⟩ ↦ ⟨hy0, hy1⟩,
          fun ⟨hy0, hy1⟩ ↦ ⟨hy1, hy0, hy1.le.trans (sub_le_self 1 hεbar.1)⟩⟩,
      Real.volume_Ico, sub_zero]
  rw [hunit, ← ENNReal.ofReal_pow (sub_nonneg.mpr hεbar.2),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hεbar.2) 2)]

/-- Positive witness check: the exact failure probability `(1 - εbar)^2` on the 1D interval
threshold problem satisfies both the general `d = 1` bound and the a posteriori bound `≤ β`. -/
theorem unitIntervalMeasure_piTwo_intervalThreshold_bounds {εbar β : ℝ}
    (hεbar : εbar ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure).real
        {δ : Fin 2 → ℝ | εbar < setViolation unitIntervalMeasure
          (fun ω : ℝ ↦ {y : ℝ | ω ≤ y}) (intervalThresholdAlg 2 δ).1} ≤
        ∑ i ∈ Finset.range 2, (Nat.choose 2 i : ℝ) * (1 - εbar) ^ (2 - i) ∧
      (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure).real
        {δ : Fin 2 → ℝ | epsAposteriori 2 β < setViolation unitIntervalMeasure
          (fun ω : ℝ ↦ {y : ℝ | ω ≤ y}) (intervalThresholdAlg 2 δ).1} ≤ β := by
  constructor
  · rw [measureReal_unitIntervalMeasure_piTwo_intervalThreshold_eq hεbar, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hnonneg : 0 ≤ 1 - εbar := sub_nonneg.mpr hεbar.2; norm_num; linarith
  · rw [measureReal_unitIntervalMeasure_piTwo_intervalThreshold_eq
      (Set.Ioo_subset_Icc_self (epsAposteriori_mem_Ioo (by norm_num) hβ)), epsAposteriori_def]
    have hsq : ((1 + β) ^ ((2 : ℝ)⁻¹)) ^ 2 = 1 + β :=
      Real.rpow_inv_natCast_pow (by linarith [hβ.1]) (by norm_num)
    have hge1 : 1 ≤ (1 + β) ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow (by linarith [hβ.1]) (by norm_num)
    nlinarith [sq_nonneg ((1 + β) ^ ((2 : ℝ)⁻¹) - 1)]
end IntervalWitness

section CyclicFinThreeWitness

/-- Cyclic 3-constraint family on `Fin 3`: `C δ = {x : Fin 3 | x ≠ δ}`. -/
def cyclicFinThreeConstraint (δ : Fin 3) : Set (Fin 3) := {x : Fin 3 | x ≠ δ}

theorem cyclicFinThreeConstraint_def (δ : Fin 3) :
    cyclicFinThreeConstraint δ = {x : Fin 3 | x ≠ δ} := by rfl

@[simp, grind =] theorem mem_cyclicFinThreeConstraint_iff {δ x : Fin 3} :
    x ∈ cyclicFinThreeConstraint δ ↔ x ≠ δ := Iff.rfl

/-- Cyclic 3-constraint compression algorithm on `Fin 3`. -/
noncomputable def cyclicFinThreeAlg : ∀ l : ℕ, (Fin l → Fin 3) → Set (Fin 3) × Fin 3
  | 0 => fun _ ↦ (Set.univ, 0)
  | 1 => fun δ ↦ ({δ 0 + 1}, δ 0 + 1)
  | 2 => fun δ ↦
      if δ 0 = δ 1 then ({δ 0 + 1}, δ 0 + 1) else ({-(δ 0 + δ 1)}, -(δ 0 + δ 1))
  | l + 3 => fun δ ↦ by
      classical exact
        if h : ∃ x : Fin 3, ∀ i : Fin (l + 3), x ∈ cyclicFinThreeConstraint (δ i) then
          ({h.choose}, h.choose)
        else (∅, 0)

/-- Consistency of `cyclicFinThreeAlg` with `cyclicFinThreeConstraint`. -/
theorem isConsistentAlg_cyclicFinThreeAlg :
    IsConsistentAlg cyclicFinThreeConstraint cyclicFinThreeAlg := by
  classical
  have h1 : ∀ a : Fin 3, a + 1 ≠ a := by decide
  have h2 : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := by decide
  intro l δ i; rcases l with _ | _ | _ | l
  · exact i.elim0
  · fin_cases i; intro x hx
    rw [show x = δ 0 + 1 by simpa [cyclicFinThreeAlg] using hx, mem_cyclicFinThreeConstraint_iff]
    exact h1 (δ 0)
  · intro x hx; simp only [cyclicFinThreeAlg] at hx; split_ifs at hx with h01
    · rw [Set.mem_singleton_iff.mp hx, mem_cyclicFinThreeConstraint_iff]
      fin_cases i
      · exact h1 (δ 0)
      · change δ 0 + 1 ≠ δ 1; rw [← h01]; exact h1 (δ 0)
    · rw [Set.mem_singleton_iff.mp hx, mem_cyclicFinThreeConstraint_iff]
      fin_cases i <;> [exact (h2 (δ 0) (δ 1) h01).1; exact (h2 (δ 0) (δ 1) h01).2]
  · dsimp only [cyclicFinThreeAlg]; split_ifs with h
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h.choose_spec i
    · exact Set.empty_subset _

/-- `∅` is never a compression index set for `cyclicFinThreeAlg` at `K = 2`. -/
theorem not_isCompressionIndexSet_cyclicFinThreeAlg_empty (δ : Fin 2 → Fin 3) :
    ¬ IsCompressionIndexSet cyclicFinThreeAlg δ ∅ := by
  rw [isCompressionIndexSet_iff]; intro h
  have h1 := congrArg (fun p : Set (Fin 3) × Fin 3 ↦ (δ 0) ∈ p.1) h
  have hlhs : δ 0 ∈ (cyclicFinThreeAlg (∅ : Finset (Fin 2)).card
      (subSample δ (∅ : Finset (Fin 2)))).1 := by simp [cyclicFinThreeAlg]
  exact (isConsistentAlg_cyclicFinThreeAlg 2 δ 0 (h1.mp hlhs)) rfl

/-- Every 2-sample admits a compression index set of cardinality `1` under `cyclicFinThreeAlg`. -/
theorem exists_card_one_isCompressionIndexSet_cyclicFinThreeAlg (δ : Fin 2 → Fin 3) :
    ∃ I : Finset (Fin 2), I.card = 1 ∧ IsCompressionIndexSet cyclicFinThreeAlg δ I := by
  have hsum : ∀ a b : Fin 3, a ≠ b → a + 1 = -(a + b) ∨ b + 1 = -(a + b) := by decide
  have hstep : ∀ k : Fin 2, cyclicFinThreeAlg 1 ![δ k] = cyclicFinThreeAlg 2 δ →
      ∃ I : Finset (Fin 2), I.card = 1 ∧ IsCompressionIndexSet cyclicFinThreeAlg δ I :=
    fun k hk ↦ ⟨{k}, rfl, by
      rw [isCompressionIndexSet_iff, alg_subSample_singleton cyclicFinThreeAlg]; exact hk⟩
  by_cases h01 : δ 0 = δ 1
  · exact hstep 0 (by simp [cyclicFinThreeAlg, h01])
  · rcases hsum (δ 0) (δ 1) h01 with ha | hb
    · exact hstep 0 (by simp [cyclicFinThreeAlg, h01, ha])
    · exact hstep 1 (by simp [cyclicFinThreeAlg, h01, hb])

private lemma cyclicFinThree_support_aux {δ : Fin 2 → Fin 3} (h01 : δ 0 ≠ δ 1) {k : Fin 2}
    (hk_eq : δ k + 1 = -(δ 0 + δ 1)) (hk_ne : δ (1 - k) + 1 ≠ -(δ 0 + δ 1)) :
    (supportIndexSet cyclicFinThreeAlg δ).card = 1 ∧
      IsCompressionIndexSet cyclicFinThreeAlg δ (supportIndexSet cyclicFinThreeAlg δ) ∧
      ∀ J : Finset (Fin 2), J.card ≤ 1 → IsCompressionIndexSet cyclicFinThreeAlg δ J →
        J = supportIndexSet cyclicFinThreeAlg δ := by
  have hsup : supportIndexSet cyclicFinThreeAlg δ = {k} := by
    ext i; rw [mem_supportIndexSet_iff, isSupportIndex_iff,
      alg_subSample_erase_finTwo cyclicFinThreeAlg]
    simp only [cyclicFinThreeAlg, h01, ↓reduceIte, ne_eq, Prod.mk.injEq,
      Set.singleton_eq_singleton_iff, and_self, Finset.mem_singleton]
    by_cases hik : i = k
    · subst hik; simpa [ne_eq, eq_comm] using hk_ne
    · have hi1 : 1 - i = k := by fin_cases i <;> fin_cases k <;> simp_all
      simp [hi1, hk_eq, hik]
  refine ⟨by rw [hsup, Finset.card_singleton], ?_, fun J hJ1 hJc ↦ ?_⟩
  · rw [hsup, isCompressionIndexSet_iff, alg_subSample_singleton cyclicFinThreeAlg]
    simp [cyclicFinThreeAlg, h01, hk_eq]
  · have hne0 : J ≠ ∅ := fun h ↦ not_isCompressionIndexSet_cyclicFinThreeAlg_empty δ (h ▸ hJc)
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hJ1
      (Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0))))
    by_cases hjk : j = k
    · exact hsup ▸ congrArg singleton hjk
    · exfalso; have hj1 : j = 1 - k := by fin_cases j <;> fin_cases k <;> simp_all
      rw [hj1, isCompressionIndexSet_iff, alg_subSample_singleton cyclicFinThreeAlg] at hJc
      simp only [cyclicFinThreeAlg, h01, ↓reduceIte, Matrix.cons_val_zero, Prod.mk.injEq,
        Set.singleton_eq_singleton_iff, and_self] at hJc; exact hk_ne hJc

/-- Whenever `δ 0 ≠ δ 1`, `supportIndexSet cyclicFinThreeAlg δ` has cardinality `1` and is the
unique minimal compression index set of size `≤ 1`. -/
theorem supportIndexSet_cyclicFinThreeAlg_of_ne {δ : Fin 2 → Fin 3} (h01 : δ 0 ≠ δ 1) :
    (supportIndexSet cyclicFinThreeAlg δ).card = 1 ∧
      IsCompressionIndexSet cyclicFinThreeAlg δ (supportIndexSet cyclicFinThreeAlg δ) ∧
      ∀ J : Finset (Fin 2), J.card ≤ 1 → IsCompressionIndexSet cyclicFinThreeAlg δ J →
        J = supportIndexSet cyclicFinThreeAlg δ := by
  have hdisj : ∀ a b : Fin 3, a ≠ b →
      (a + 1 = -(a + b) ∧ b + 1 ≠ -(a + b)) ∨ (b + 1 = -(a + b) ∧ a + 1 ≠ -(a + b)) := by decide
  rcases hdisj (δ 0) (δ 1) h01 with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact cyclicFinThree_support_aux h01 (k := 0) ha hb
  · exact cyclicFinThree_support_aux h01 (k := 1) hb ha

/-- Pointwise violation under uniform `Fin 3` measure equals `1 / 3`. -/
theorem pointViolation_cyclicFinThree_eq (x : Fin 3) :
    pointViolation (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))
      cyclicFinThreeConstraint x = 1 / 3 := by
  rw [pointViolation_apply, show {δ : Fin 3 | x ∉ cyclicFinThreeConstraint δ} = {x} by
      ext δ; simp [cyclicFinThreeConstraint_def, eq_comm],
    Measure.real, ProbabilityTheory.uniformOn_univ]; simp

/-- Singleton set violation under uniform `Fin 3` measure equals `1 / 3`. -/
theorem setViolation_cyclicFinThree_singleton (x : Fin 3) :
    setViolation (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))
      cyclicFinThreeConstraint {x} = 1 / 3 := by
  rw [setViolation_singleton, pointViolation_cyclicFinThree_eq]

/-- For `K = 2`, the cyclic `Fin 3` scheme violates threshold `0.3` with probability `1`. -/
theorem measureReal_cyclicFinThree_gt_pointThree_eq_one :
    (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).real
      {δ : Fin 2 → Fin 3 | (0.3 : ℝ) < setViolation
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))
        cyclicFinThreeConstraint (cyclicFinThreeAlg 2 δ).1} = 1 := by
  rw [show {δ : Fin 2 → Fin 3 | (0.3 : ℝ) < setViolation
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))
      cyclicFinThreeConstraint (cyclicFinThreeAlg 2 δ).1} = Set.univ by
    ext δ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, cyclicFinThreeAlg]
    split_ifs <;> · simp [setViolation_cyclicFinThree_singleton]; norm_num, probReal_univ]

/-- Negative sharpness witness: on the `Fin 3` cyclic 3-constraint compression scheme (`K = 2`),
every 2-sample has minimal compression cardinality `1` (`d = 1`), yet the Campi–Garatti convex
formula `∑ i ∈ range 1, (2 choose i) (0.3)^i (1 - 0.3)^(2 - i) = 0.49` is strictly smaller than
the actual exceedance probability `1`. -/
theorem campiGarattiConvexBound_cyclicFinThree_lt :
    ∑ i ∈ Finset.range 1, (Nat.choose 2 i : ℝ) * (0.3 : ℝ) ^ i * (1 - 0.3) ^ (2 - i) <
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).real
        {δ : Fin 2 → Fin 3 | (0.3 : ℝ) < setViolation
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))
          cyclicFinThreeConstraint (cyclicFinThreeAlg 2 δ).1} := by
  rw [measureReal_cyclicFinThree_gt_pointThree_eq_one]; norm_num
end CyclicFinThreeWitness
end Witnesses
end PaperLib.ScenarioTheory
