module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Martingale.Semimartingale.Special
public import PaperLib.Probability.Martingale.StableSubspace
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag

import PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.WithDensity
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Structure Condition, Girsanov–Meyer Transform, and the Minimal Martingale Measure

This module develops the general semimartingale change-of-measure theory, the Föllmer–Schweizer
Structure Condition (SC), the intrinsic Girsanov–Meyer drift transformation, the general
continuous-plus-jump Doléans–Dade stochastic exponential, and the minimal martingale measure:

1. **Martingale densities and the Structure Condition**:
   `PaperLib.ProbabilityTheory.IsMartingaleDensity`, its normalization/probability-measure/
   equivalence API, change-of-measure martingale equivalence via
   `TauCeti.Probability.Martingale.WithDensity`, the pathwise
   `PaperLib.ProbabilityTheory.meanVarianceTradeoff` functional, its nonnegativity
   `PaperLib.ProbabilityTheory.meanVarianceTradeoff_nonneg`, and the pure relational predicate
   `PaperLib.ProbabilityTheory.SatisfiesStructureCondition`.
2. **Intrinsic covariation brackets and the Girsanov–Meyer transform**:
   `PaperLib.ProbabilityTheory.IsCovariationBracket` (strongly predictable càdlàg bounded-variation
   covariation bracket on `[0, T]`) with bridge to `MeasureTheory.IsCovariationBracket` and
   uniqueness `PaperLib.ProbabilityTheory.ae_eq_of_isCovariationBracket` directly from Meyer's
   predictable bounded-variation vanishing theorem
   (`PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing`);
   `PaperLib.ProbabilityTheory.girsanovTransformedProcess`, the Girsanov–Meyer martingale criterion
   (`PaperLib.ProbabilityTheory.martingale_girsanov_of_withDensity`,
   `PaperLib.ProbabilityTheory.martingale_sub_girsanovDrift_withDensity`), and preservation of
   martingales strongly orthogonal to the density
   (`PaperLib.ProbabilityTheory.martingale_withDensity_of_stronglyOrthogonal`).
3. **Doléans–Dade stochastic exponential with jumps and Gaussian `1/2`-factor witness**:
   `PaperLib.ProbabilityTheory.doleansDadeJumpExp` (including the true `-1/2` continuous
   quadratic-variation correction and finite-jump product), its `@[simp]`/`pos` API, the Gaussian
   counterexample `PaperLib.ProbabilityTheory.exists_doleansDade_without_half_not_martingale`
   showing that omitting the `1/2` factor breaks unit expectation (`exp (-1/2) ≠ 1`), and
   `PaperLib.ProbabilityTheory.IsDoleansDadeDensity`.
4. **Minimal martingale measure and Ansel–Stricker signed-density counterexample**:
   `PaperLib.ProbabilityTheory.IsMinimalMartingaleMeasure`, its Föllmer–Schweizer characterization
   via orthogonality-preserving densities
   (`PaperLib.ProbabilityTheory.isMinimalMartingaleMeasure_of_withDensity`,
   `PaperLib.ProbabilityTheory.isMinimalMartingaleMeasure_of_mem_stableSubspace`), uniqueness under
   the predictable representation / stable-subspace property
   (`PaperLib.ProbabilityTheory.eq_of_isMinimalMartingaleMeasure`), and the explicit 3-point
   Ansel–Stricker counterexample
   `PaperLib.ProbabilityTheory.exists_structureCondition_signed_doleansDade_finThree` on `Fin 3`
   proving that the Structure Condition alone does not ensure positivity of the candidate minimal
   martingale density.

## Main declarations

* `PaperLib.ProbabilityTheory.IsMartingaleDensity`,
  `PaperLib.ProbabilityTheory.IsMartingaleDensity.integral_eq_one`,
  `PaperLib.ProbabilityTheory.IsMartingaleDensity.withDensity_isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsMartingaleDensity.withDensity_mutuallyAbsolutelyContinuous`,
  `PaperLib.ProbabilityTheory.IsMartingaleDensity.martingale_const_min_withDensity_iff`.
* `PaperLib.ProbabilityTheory.meanVarianceTradeoff`,
  `PaperLib.ProbabilityTheory.meanVarianceTradeoff_nonneg`,
  `PaperLib.ProbabilityTheory.SatisfiesStructureCondition`.
* `PaperLib.ProbabilityTheory.IsCovariationBracket`,
  `PaperLib.ProbabilityTheory.IsCovariationBracket.toMeasureTheory`,
  `PaperLib.ProbabilityTheory.ae_eq_of_isCovariationBracket`,
  `PaperLib.ProbabilityTheory.girsanovTransformedProcess`,
  `PaperLib.ProbabilityTheory.martingale_girsanov_of_withDensity`,
  `PaperLib.ProbabilityTheory.martingale_sub_girsanovDrift_withDensity`,
  `PaperLib.ProbabilityTheory.martingale_withDensity_of_stronglyOrthogonal`.
* `PaperLib.ProbabilityTheory.doleansDadeJumpExp`,
  `PaperLib.ProbabilityTheory.doleansDadeJumpExp_zero`,
  `PaperLib.ProbabilityTheory.doleansDadeJumpExp_continuous`,
  `PaperLib.ProbabilityTheory.doleansDadeJumpExp_pos`,
  `PaperLib.ProbabilityTheory.exists_doleansDade_without_half_not_martingale`,
  `PaperLib.ProbabilityTheory.IsDoleansDadeDensity`.
* `PaperLib.ProbabilityTheory.IsMinimalMartingaleMeasure`,
  `PaperLib.ProbabilityTheory.isMinimalMartingaleMeasure_of_withDensity`,
  `PaperLib.ProbabilityTheory.isMinimalMartingaleMeasure_of_mem_stableSubspace`,
  `PaperLib.ProbabilityTheory.eq_of_isMinimalMartingaleMeasure`,
  `PaperLib.ProbabilityTheory.exists_structureCondition_signed_doleansDade_finThree`.
-/

public section

noncomputable section

open Filter Finset Function ProbabilityTheory Set
open MeasureTheory hiding IsCovariationBracket
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Martingale densities and the Structure Condition -/

section MartingaleDensityAndSC

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {Z : ℝ≥0 → Ω → ℝ}

/-- A strictly positive `(ℱ, P)`-martingale density on `[0, T]` normalized at `t = 0`:
`t ↦ Z (min t T)` is an `(ℱ, P)`-martingale, `0 < Z t` `P`-a.e. for every `t ∈ [0, T]`, and
`Z 0 =ᵐ[P] 1`. -/
@[expose]
def IsMartingaleDensity (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  Martingale (fun t ω ↦ Z (min t T) ω) ℱ P ∧
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, 0 < Z t ω) ∧ Z 0 =ᵐ[P] 1

@[grind =]
theorem isMartingaleDensity_iff :
    IsMartingaleDensity ℱ P T Z ↔
      Martingale (fun t ω ↦ Z (min t T) ω) ℱ P ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, 0 < Z t ω) ∧ Z 0 =ᵐ[P] 1 := Iff.rfl

/-- The clamped martingale property of a martingale density. -/
theorem IsMartingaleDensity.martingale (hZ : IsMartingaleDensity ℱ P T Z) :
    Martingale (fun t ω ↦ Z (min t T) ω) ℱ P := hZ.1

/-- Strict positivity of a martingale density at every `t ∈ [0, T]`. -/
theorem IsMartingaleDensity.ae_pos (hZ : IsMartingaleDensity ℱ P T Z)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : ∀ᵐ ω ∂P, 0 < Z t ω := hZ.2.1 t ht

/-- Time-zero normalization `Z 0 =ᵐ[P] 1`. -/
theorem IsMartingaleDensity.zero_ae_eq_one (hZ : IsMartingaleDensity ℱ P T Z) :
    Z 0 =ᵐ[P] 1 := hZ.2.2

/-- The constant process `1` is a martingale density on any probability space. -/
theorem isMartingaleDensity_one (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (T : ℝ≥0) : IsMartingaleDensity ℱ P T (fun _ _ ↦ 1) :=
  ⟨martingale_const ℱ P (1 : ℝ), fun _ _ ↦ .of_forall fun _ ↦ zero_lt_one, EventuallyEq.rfl⟩

/-- At every `t ∈ [0, T]`, a martingale density has unit expectation `∫ ω, Z t ω ∂P = 1`. -/
theorem IsMartingaleDensity.integral_eq_one [IsProbabilityMeasure P]
    (hZ : IsMartingaleDensity ℱ P T Z) {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    ∫ ω, Z t ω ∂P = 1 := by
  have h0 : ∫ ω, Z (min 0 T) ω ∂P = ∫ ω, Z (min t T) ω ∂P := by
    simpa only [Measure.restrict_univ] using
      hZ.martingale.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [min_eq_left zero_le, min_eq_left ht.2] at h0
  rw [← h0, integral_congr_ae hZ.zero_ae_eq_one]
  simp

/-- The terminal density `Z T` is `P`-integrable. -/
theorem IsMartingaleDensity.integrable_terminal (hZ : IsMartingaleDensity ℱ P T Z) :
    Integrable (Z T) P := by
  simpa only [min_self] using hZ.martingale.integrable T

/-- The terminal density `Z T` is `P`-a.e. measurable. -/
theorem IsMartingaleDensity.aemeasurable_terminal (hZ : IsMartingaleDensity ℱ P T Z) :
    AEMeasurable (Z T) P := hZ.integrable_terminal.aemeasurable

/-- The measure `P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))` is a probability measure. -/
theorem IsMartingaleDensity.withDensity_isProbabilityMeasure [IsProbabilityMeasure P]
    (hZ : IsMartingaleDensity ℱ P T Z) :
    IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hZ.integrable_terminal
      ((hZ.ae_pos ⟨zero_le, le_rfl⟩).mono fun _ h ↦ h.le),
    hZ.integral_eq_one ⟨zero_le, le_rfl⟩, ENNReal.ofReal_one]

/-- The tilted measure `Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))` is mutually
absolutely continuous with `P`. -/
theorem IsMartingaleDensity.withDensity_mutuallyAbsolutelyContinuous
    (hZ : IsMartingaleDensity ℱ P T Z) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) ≪ P ∧
      P ≪ P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) :=
  ⟨withDensity_absolutelyContinuous _ _,
    absolutelyContinuous_withDensity_ofReal hZ.aemeasurable_terminal
      (hZ.ae_pos ⟨zero_le, le_rfl⟩)⟩

/-- Conditional expectation identity `Z (min t T) =ᵐ[P] P[(ENNReal.ofReal (Z T ·)).toReal | ℱ t]`.
-/
theorem IsMartingaleDensity.ae_eq_condExp_toReal_terminal (hZ : IsMartingaleDensity ℱ P T Z)
    (t : ℝ≥0) :
    (fun ω ↦ Z (min t T) ω) =ᵐ[P]
      P[fun ω ↦ (ENNReal.ofReal (Z T ω)).toReal | ℱ t] := by
  have hcond : P[fun ω ↦ Z T ω | ℱ t] =ᵐ[P] fun ω ↦ Z (min t T) ω := by
    have h := hZ.martingale.condExp_ae_eq (le_max_left t T)
    have hmax : min (max t T) T = T := min_eq_right (le_max_right t T)
    simpa only [hmax] using h
  have htr : (fun ω ↦ (ENNReal.ofReal (Z T ω)).toReal) =ᵐ[P] Z T :=
    (hZ.ae_pos ⟨zero_le, le_rfl⟩).mono fun _ hpos ↦ ENNReal.toReal_ofReal hpos.le
  exact hcond.symm.trans (condExp_congr_ae htr.symm)

/-- **Change-of-measure martingale equivalence** via `TauCeti.Probability.Martingale.WithDensity`:
for a strictly positive martingale density `Z` on `[0, T]`, a strongly adapted `Q`-integrable
process `t ↦ X (min t T)` is an `(ℱ, Q)`-martingale iff `t ↦ Z (min t T) * X (min t T)` is an
`(ℱ, P)`-martingale. -/
theorem IsMartingaleDensity.martingale_const_min_withDensity_iff [IsProbabilityMeasure P]
    (hZ : IsMartingaleDensity ℱ P T Z) {X : ℝ≥0 → Ω → ℝ}
    (hX_sa : StronglyAdapted ℱ (fun t ω ↦ X (min t T) ω))
    (hX_int : ∀ t, Integrable (fun ω ↦ X (min t T) ω)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)))) :
    Martingale (fun t ω ↦ X (min t T) ω) ℱ
        (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) ↔
      Martingale (fun t ω ↦ Z (min t T) ω * X (min t T) ω) ℱ P := by
  have : IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) :=
    hZ.withDensity_isProbabilityMeasure
  simpa only [smul_eq_mul] using
    hX_sa.martingale_withDensity_iff_of_ae_eq_condExp
      (w := fun ω ↦ ENNReal.ofReal (Z T ω))
      (ENNReal.measurable_ofReal.comp_aemeasurable hZ.aemeasurable_terminal) hX_int
      hZ.martingale.stronglyAdapted hZ.ae_eq_condExp_toReal_terminal

/-- Pathwise mean-variance tradeoff integral
`K_T(ω) = ∫ s in Ioc 0 T, (lam_s(ω))ᵀ C_s(ω) lam_s(ω) d(ν ω)(s)`. -/
@[expose]
def meanVarianceTradeoff {ι : Type*} [Fintype ι] (T : ℝ≥0)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ν : Ω → Measure ℝ) (lam : ℝ → Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), covMatrixQuadForm (C s ω) (lam s ω) ∂(ν ω)

/-- Definitional unfolding lemma for `PaperLib.ProbabilityTheory.meanVarianceTradeoff`. -/
theorem meanVarianceTradeoff_def {ι : Type*} [Fintype ι] (T : ℝ≥0)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ν : Ω → Measure ℝ) (lam : ℝ → Ω → ι → ℝ) :
    meanVarianceTradeoff T C ν lam =
      fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), covMatrixQuadForm (C s ω) (lam s ω) ∂(ν ω) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.meanVarianceTradeoff`. -/
@[grind =]
theorem meanVarianceTradeoff_apply {ι : Type*} [Fintype ι] (T : ℝ≥0)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ν : Ω → Measure ℝ) (lam : ℝ → Ω → ι → ℝ) (ω : Ω) :
    meanVarianceTradeoff T C ν lam ω =
      ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), covMatrixQuadForm (C s ω) (lam s ω) ∂(ν ω) := rfl

/-- The mean-variance tradeoff vanishes at `T = 0`. -/
theorem meanVarianceTradeoff_zero {ι : Type*} [Fintype ι]
    (C : ℝ → Ω → Matrix ι ι ℝ) (ν : Ω → Measure ℝ) (lam : ℝ → Ω → ι → ℝ) (ω : Ω) :
    meanVarianceTradeoff 0 C ν lam ω = 0 := by
  simp [meanVarianceTradeoff_apply]

/-- Nonnegativity of `meanVarianceTradeoff` whenever the covariation density matrix `C s ω` is
positive semidefinite on `(0, T]`. -/
theorem meanVarianceTradeoff_nonneg {ι : Type*} [Fintype ι] {T : ℝ≥0}
    {C : ℝ → Ω → Matrix ι ι ℝ} {ν : Ω → Measure ℝ} {lam : ℝ → Ω → ι → ℝ} {ω : Ω}
    (hC : ∀ s ∈ Set.Ioc (0 : ℝ) (T : ℝ), (C s ω).PosSemidef) :
    0 ≤ meanVarianceTradeoff T C ν lam ω :=
  setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    covMatrixQuadForm_nonneg_of_posSemidef (hC s hs) (lam s ω)

/-- **Föllmer–Schweizer Structure Condition (SC)** on `[0, T]` as a pure relational predicate:
each coordinate `X i` admits a special semimartingale decomposition `(X₀ i, M i, A i)`, the
martingale covariation matrix `q` of `M` has density `C` with respect to the clock measure `ν`
(`IsCovariationDensityMatrix`), `lam` is strongly predictable (pulled back to `ℝ≥0`) with
`ν ω`-integrable quadratic form `lamᵀ C lam` on `(0, T]` a.s., and the predictable drift satisfies
`A i t ω = ∫ s in Ioc 0 t, (∑ j, C s ω i j * lam s ω j) d(ν ω)` a.e. for all `i` and
`t ∈ [0, T]`. -/
@[expose]
def SatisfiesStructureCondition (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    {ι : Type*} [Fintype ι] (X M A : ι → ℝ≥0 → Ω → ℝ) (X₀ : ι → Ω → ℝ)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ν : Ω → Measure ℝ) (lam : ℝ → Ω → ι → ℝ) : Prop :=
  (∀ i, IsSpecialSemimartingaleDecomp ℱ P T (X i) (X₀ i) (M i) (A i)) ∧
  (∃ q : ι → ι → ℝ → Ω → ℝ,
    (∀ᵐ ω ∂P, IsCovariationDensityMatrix q ν C 0 (T : ℝ) ω) ∧
    (∀ i j, Martingale (fun s ω ↦ M i (min s T) ω * M j (min s T) ω -
      q i j ((min s T : ℝ≥0) : ℝ) ω) ℱ P)) ∧
  IsStronglyPredictable ℱ (fun (t : ℝ≥0) ω ↦ lam (t : ℝ) ω) ∧
  (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ covMatrixQuadForm (C s ω) (lam s ω))
    (Set.Ioc (0 : ℝ) (T : ℝ)) (ν ω)) ∧
  ∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
    A i t =ᵐ[P] fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (∑ j : ι, C s ω i j * lam s ω j) ∂(ν ω)

@[grind =]
theorem satisfiesStructureCondition_iff {ι : Type*} [Fintype ι]
    {X M A : ι → ℝ≥0 → Ω → ℝ} {X₀ : ι → Ω → ℝ}
    {C : ℝ → Ω → Matrix ι ι ℝ} {ν : Ω → Measure ℝ} {lam : ℝ → Ω → ι → ℝ} :
    SatisfiesStructureCondition ℱ P T X M A X₀ C ν lam ↔
      (∀ i, IsSpecialSemimartingaleDecomp ℱ P T (X i) (X₀ i) (M i) (A i)) ∧
      (∃ q : ι → ι → ℝ → Ω → ℝ,
        (∀ᵐ ω ∂P, IsCovariationDensityMatrix q ν C 0 (T : ℝ) ω) ∧
        (∀ i j, Martingale (fun s ω ↦ M i (min s T) ω * M j (min s T) ω -
          q i j ((min s T : ℝ≥0) : ℝ) ω) ℱ P)) ∧
      IsStronglyPredictable ℱ (fun (t : ℝ≥0) ω ↦ lam (t : ℝ) ω) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ covMatrixQuadForm (C s ω) (lam s ω))
        (Set.Ioc (0 : ℝ) (T : ℝ)) (ν ω)) ∧
      ∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        A i t =ᵐ[P] fun ω ↦
          ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (∑ j : ι, C s ω i j * lam s ω j) ∂(ν ω) := Iff.rfl

/-- Under `SatisfiesStructureCondition`, the pathwise mean-variance tradeoff is `P`-a.e.
nonnegative. -/
theorem SatisfiesStructureCondition.ae_meanVarianceTradeoff_nonneg {ι : Type*} [Fintype ι]
    {X M A : ι → ℝ≥0 → Ω → ℝ} {X₀ : ι → Ω → ℝ}
    {C : ℝ → Ω → Matrix ι ι ℝ} {ν : Ω → Measure ℝ} {lam : ℝ → Ω → ι → ℝ}
    (hSC : SatisfiesStructureCondition ℱ P T X M A X₀ C ν lam) :
    ∀ᵐ ω ∂P, 0 ≤ meanVarianceTradeoff T C ν lam ω := by
  obtain ⟨_, ⟨q, hqC, _⟩, _, _, _⟩ := hSC
  filter_upwards [hqC] with ω hω
  exact meanVarianceTradeoff_nonneg hω.1

end MartingaleDensityAndSC

/-! ### Intrinsic covariation brackets and the Girsanov–Meyer transform -/

section GirsanovMeyer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {X Y M Z B B₁ B₂ : ℝ≥0 → Ω → ℝ}

/-- Intrinsic horizon-`T` predictable covariation bracket `⟨X, Y⟩ = B` on `[0, T]`: `B` is strongly
predictable, everywhere càdlàg, pathwise locally of bounded variation with `B 0 =ᵐ[P] 0`, and the
compensated product `t ↦ X (min t T) * Y (min t T) - B (min t T)` is an `(ℱ, P)`-martingale. -/
@[expose]
def IsCovariationBracket (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (X Y B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ B ∧ (∀ ω, IsCadlag (fun t ↦ B t ω)) ∧
    (∀ ω, LocallyBoundedVariationOn (fun t ↦ B t ω) Set.univ) ∧ (B 0 =ᵐ[P] 0) ∧
    Martingale (fun t ω ↦ X (min t T) ω * Y (min t T) ω - B (min t T) ω) ℱ P

@[grind =]
theorem isCovariationBracket_iff :
    IsCovariationBracket ℱ P T X Y B ↔
      IsStronglyPredictable ℱ B ∧ (∀ ω, IsCadlag (fun t ↦ B t ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (fun t ↦ B t ω) Set.univ) ∧ (B 0 =ᵐ[P] 0) ∧
        Martingale (fun t ω ↦ X (min t T) ω * Y (min t T) ω - B (min t T) ω) ℱ P := Iff.rfl

/-- Symmetry of `PaperLib.ProbabilityTheory.IsCovariationBracket`. -/
theorem IsCovariationBracket.symm (h : IsCovariationBracket ℱ P T X Y B) :
    IsCovariationBracket ℱ P T Y X B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa only [mul_comm] using h.2.2.2.2⟩

/-- Bridge from `PaperLib.ProbabilityTheory.IsCovariationBracket` to the clamped
`MeasureTheory.IsCovariationBracket` when `X` and `Y` are square-integrable on `[0, T]` and `B` is
integrable on `[0, T]`. -/
theorem IsCovariationBracket.toMeasureTheory (h : IsCovariationBracket ℱ P T X Y B)
    (hX : ∀ t ∈ Set.Icc 0 T, MemLp (X t) 2 P) (hY : ∀ t ∈ Set.Icc 0 T, MemLp (Y t) 2 P)
    (hB_int : ∀ t ∈ Set.Icc 0 T, Integrable (B t) P) :
    _root_.MeasureTheory.IsCovariationBracket ℱ P 0
      (fun t ω ↦ X (min t T) ω) (fun t ω ↦ Y (min t T) ω) (fun t ω ↦ B (min t T) ω) := by
  refine ⟨fun t ↦ (h.1.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
    fun t ↦ hB_int (min t T) ⟨zero_le, min_le_right _ _⟩,
    by simpa only [min_eq_left zero_le] using h.2.2.2.1,
    fun t ↦ hX (min t T) ⟨zero_le, min_le_right _ _⟩,
    fun t ↦ hY (min t T) ⟨zero_le, min_le_right _ _⟩, h.2.2.2.2⟩

/-- **Uniqueness of the intrinsic covariation bracket**: any two strongly predictable càdlàg
bounded-variation covariation brackets `B₁`, `B₂` of `(X, Y)` on `[0, T]` with integrable total
variation of `B₂ - B₁` agree `P`-almost surely at every `t ∈ [0, T]`. Proved directly from Meyer's
predictable BV martingale vanishing theorem
(`PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing`). -/
theorem ae_eq_of_isCovariationBracket [IsFiniteMeasure P]
    (h₁ : IsCovariationBracket ℱ P T X Y B₁) (h₂ : IsCovariationBracket ℱ P T X Y B₂)
    (hB_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess (B₂ - B₁) 0 T ω) P)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : B₁ t =ᵐ[P] B₂ t := by
  have hB_pred : IsStronglyPredictable ℱ (B₂ - B₁) := by
    have heq : B₂ - B₁ = fun s ω ↦ B₂ s ω + (-1 : ℝ) * B₁ s ω := by
      ext s ω; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact h₂.1.add (h₁.1.const_mul (-1))
  have hB_mart : Martingale (fun s ω ↦ (B₂ - B₁) (min s T) ω) ℱ P := by
    have hdiff := h₁.2.2.2.2.sub h₂.2.2.2.2
    convert hdiff using 1
    ext s ω; simp only [Pi.sub_apply]; ring
  have hB_zero : (B₂ - B₁) 0 =ᵐ[P] 0 := by
    filter_upwards [h₁.2.2.2.1, h₂.2.2.2.1] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, sub_self]
  have hB_cadlag (ω : Ω) : IsCadlag (fun s ↦ (B₂ - B₁) s ω) :=
    ⟨fun s ↦ ((h₂.2.1 ω).isRightContinuous s).sub ((h₁.2.1 ω).isRightContinuous s),
      fun s ↦ ⟨Function.leftLim (fun u ↦ B₂ u ω) s - Function.leftLim (fun u ↦ B₁ u ω) s,
        ((h₂.2.1 ω).tendsto_nhdsLT_leftLim s).sub ((h₁.2.1 ω).tendsto_nhdsLT_leftLim s)⟩⟩
  have hB_bv (ω : Ω) : BoundedVariationOn (fun s ↦ (B₂ - B₁) s ω) (Set.Icc 0 T) := by
    have h1 : BoundedVariationOn (fun s ↦ B₁ s ω) (Set.Icc 0 T) := by
      simpa only [Set.univ_inter] using h₁.2.2.1 ω 0 T (Set.mem_univ _) (Set.mem_univ _)
    have h2 : BoundedVariationOn (fun s ↦ B₂ s ω) (Set.Icc 0 T) := by
      simpa only [Set.univ_inter] using h₂.2.2.1 ω 0 T (Set.mem_univ _) (Set.mem_univ _)
    exact h2.sub h1
  have hvanish := ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc
    hB_mart hB_pred hB_zero hB_cadlag hB_bv hB_int ht
  filter_upwards [hvanish] with ω hω
  simp only [Pi.sub_apply, Pi.zero_apply] at hω
  linarith

/-- The Girsanov–Meyer drift-subtracted process `M^B_t(ω) = M_t(ω) - B_t(ω)`. -/
@[expose]
def girsanovTransformedProcess (M B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M t ω - B t ω

/-- Definitional unfolding lemma for `PaperLib.ProbabilityTheory.girsanovTransformedProcess`. -/
theorem girsanovTransformedProcess_def (M B : ℝ≥0 → Ω → ℝ) :
    girsanovTransformedProcess M B = fun t ω ↦ M t ω - B t ω := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.girsanovTransformedProcess`. -/
@[grind =]
theorem girsanovTransformedProcess_apply (M B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    girsanovTransformedProcess M B t ω = M t ω - B t ω := rfl

/-- Zero-drift specialization of `girsanovTransformedProcess`. -/
@[simp]
theorem girsanovTransformedProcess_zero_drift (M : ℝ≥0 → Ω → ℝ) :
    girsanovTransformedProcess M 0 = M := by
  ext t ω; simp [girsanovTransformedProcess_apply]

/-- **Girsanov–Meyer martingale criterion**: under `Q = P.withDensity (ENNReal.ofReal ∘ Z T)` for
a strictly positive martingale density `Z` on `[0, T]`, if `M` is strongly adapted on `[0, T]`, `B`
is strongly predictable, `girsanovTransformedProcess M B` is `Q`-integrable on `[0, T]`, and the
weighted process `t ↦ Z (min t T) * (M (min t T) - B (min t T))` is an `(ℱ, P)`-martingale, then
`t ↦ girsanovTransformedProcess M B (min t T)` is an `(ℱ, Q)`-martingale. -/
theorem martingale_girsanov_of_withDensity [IsProbabilityMeasure P]
    (hZ : IsMartingaleDensity ℱ P T Z)
    (hM_sa : StronglyAdapted ℱ (fun t ω ↦ M (min t T) ω))
    (hB_pred : IsStronglyPredictable ℱ B)
    (hMB_int : ∀ t, Integrable (fun ω ↦ girsanovTransformedProcess M B (min t T) ω)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))))
    (hZMB_mart : Martingale (fun t ω ↦ Z (min t T) ω * girsanovTransformedProcess M B (min t T) ω)
      ℱ P) :
    Martingale (fun t ω ↦ girsanovTransformedProcess M B (min t T) ω) ℱ
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := by
  have hB_sa : StronglyAdapted ℱ (fun t ω ↦ B (min t T) ω) := fun t ↦
    (hB_pred.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T))
  exact (hZ.martingale_const_min_withDensity_iff (hM_sa.sub hB_sa) hMB_int).mpr hZMB_mart

/-- **Girsanov–Meyer drift-cancellation criterion via intrinsic covariation bracket**:
suppose `Z` is a strictly positive martingale density on `[0, T]`, `M` is strongly adapted on
`[0, T]`, `B` is strongly predictable, `girsanovTransformedProcess M B` is `Q`-integrable on
`[0, T]`, and `C` is the intrinsic covariation bracket `IsCovariationBracket ℱ P T M Z C`. If the
integration-by-parts drift-cancellation identity
`t ↦ Z (min t T) * B (min t T) - C (min t T)` is an `(ℱ, P)`-martingale (encoding
`d(Z B) - d⟨M, Z⟩ = B dZ + Z dB - d⟨M, Z⟩ = B dZ` when `Z_{t-} dB_t = d⟨M, Z⟩_t`), then
`t ↦ girsanovTransformedProcess M B (min t T)` is an `(ℱ, Q)`-martingale. -/
theorem martingale_sub_girsanovDrift_withDensity [IsProbabilityMeasure P]
    (hZ : IsMartingaleDensity ℱ P T Z)
    (hM_sa : StronglyAdapted ℱ (fun t ω ↦ M (min t T) ω))
    (hB_pred : IsStronglyPredictable ℱ B)
    (hMB_int : ∀ t, Integrable (fun ω ↦ girsanovTransformedProcess M B (min t T) ω)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))))
    {C : ℝ≥0 → Ω → ℝ} (hcov : IsCovariationBracket ℱ P T M Z C)
    (hcancel : Martingale (fun t ω ↦ Z (min t T) ω * B (min t T) ω - C (min t T) ω) ℱ P) :
    Martingale (fun t ω ↦ girsanovTransformedProcess M B (min t T) ω) ℱ
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := by
  refine martingale_girsanov_of_withDensity hZ hM_sa hB_pred hMB_int ?_
  have hdiff := hcov.2.2.2.2.sub hcancel
  convert hdiff using 1
  ext t ω
  simp only [Pi.sub_apply, girsanovTransformedProcess_apply]
  ring

/-- **Strong-orthogonality invariance under equivalent change of measure**:
if `Z` is a strictly positive martingale density on `[0, T]` and `L` is an `(ℱ, P)`-martingale
whose clamped version is strongly orthogonal to `t ↦ Z (min t T)` under `P` (so `⟨L, Z⟩ = 0` and
the Girsanov–Meyer drift vanishes), then `t ↦ L (min t T)` remains an `(ℱ, Q)`-martingale under
`Q = P.withDensity (ENNReal.ofReal ∘ Z T)`. -/
theorem martingale_withDensity_of_stronglyOrthogonal [IsProbabilityMeasure P]
    (hZ : IsMartingaleDensity ℱ P T Z) {L : ℝ≥0 → Ω → ℝ}
    (horth : IsStronglyOrthogonalMartingales ℱ P 0
      (fun t ω ↦ L (min t T) ω) (fun t ω ↦ Z (min t T) ω))
    (hL_int : ∀ t, Integrable (fun ω ↦ L (min t T) ω)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)))) :
    Martingale (fun t ω ↦ L (min t T) ω) ℱ
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := by
  have hL0_const : Martingale (fun _ ω ↦ L 0 ω * Z 0 ω) ℱ P := by
    have hL0 : StronglyMeasurable[ℱ 0] (L 0) := by
      simpa only [min_eq_left zero_le] using horth.1.1.stronglyMeasurable 0
    have hZ0 : StronglyMeasurable[ℱ 0] (Z 0) := by
      simpa only [min_eq_left zero_le] using horth.2.1.1.stronglyMeasurable 0
    have hint0 : Integrable (fun ω ↦ L 0 ω * Z 0 ω) P := by
      have h := (horth.1.2 0).integrable_mul (horth.2.1.2 0)
      simpa only [min_eq_left zero_le, Pi.mul_def] using h
    refine ⟨fun t ↦ (hL0.mul hZ0).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)), fun s t _ ↦ ?_⟩
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hL0.mul hZ0).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s))) hint0)
  have hZL_mart : Martingale (fun t ω ↦ Z (min t T) ω * L (min t T) ω) ℱ P := by
    have hsum := horth.2.2.add hL0_const
    convert hsum using 1
    ext t ω
    simp only [Pi.add_apply, min_eq_left zero_le]
    ring
  exact (hZ.martingale_const_min_withDensity_iff horth.1.1.stronglyAdapted hL_int).mpr hZL_mart

end GirsanovMeyer

/-! ### Doléans–Dade stochastic exponential with jumps and Gaussian `1/2`-factor witness -/

section DoleansDadeJump

variable {Ω : Type*}

/-- General continuous-plus-multi-jump **Doléans–Dade stochastic exponential**:
$$\mathcal{E}(N)_t(\omega)
  = \exp\!\left(N_t(\omega) - \tfrac{1}{2} q^c_t(\omega)\right)
    \prod_{s \in J(\omega),\, s \le t} (1 + \Delta N_s(\omega)) \exp(-\Delta N_s(\omega)),$$
with the true `-1/2` factor on the continuous quadratic variation `qC` and genuine finite-set jump
product over `jumps ω`. -/
@[expose]
def doleansDadeJumpExp (N qC : ℝ≥0 → Ω → ℝ) (jumps : Ω → Finset ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (N t ω - (1 / 2 : ℝ) * qC t ω) *
    ∏ s ∈ (jumps ω).filter (· ≤ t), (1 + jumpProcess N s ω) * Real.exp (-jumpProcess N s ω)

/-- Definitional unfolding lemma for `PaperLib.ProbabilityTheory.doleansDadeJumpExp`. -/
theorem doleansDadeJumpExp_def (N qC : ℝ≥0 → Ω → ℝ) (jumps : Ω → Finset ℝ≥0) :
    doleansDadeJumpExp N qC jumps = fun t ω ↦
      Real.exp (N t ω - (1 / 2 : ℝ) * qC t ω) *
        ∏ s ∈ (jumps ω).filter (· ≤ t),
          (1 + jumpProcess N s ω) * Real.exp (-jumpProcess N s ω) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.doleansDadeJumpExp`. -/
@[grind =]
theorem doleansDadeJumpExp_apply (N qC : ℝ≥0 → Ω → ℝ) (jumps : Ω → Finset ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    doleansDadeJumpExp N qC jumps t ω =
      Real.exp (N t ω - (1 / 2 : ℝ) * qC t ω) *
        ∏ s ∈ (jumps ω).filter (· ≤ t),
          (1 + jumpProcess N s ω) * Real.exp (-jumpProcess N s ω) := rfl

/-- At `t = 0`, `doleansDadeJumpExp` equals `1` whenever `N 0 ω = 0`, `qC 0 ω = 0`, and
`0 ∉ jumps ω`. -/
theorem doleansDadeJumpExp_zero {N qC : ℝ≥0 → Ω → ℝ} {jumps : Ω → Finset ℝ≥0} {ω : Ω}
    (hN0 : N 0 ω = 0) (hq0 : qC 0 ω = 0) (h0 : (0 : ℝ≥0) ∉ jumps ω) :
    doleansDadeJumpExp N qC jumps 0 ω = 1 := by
  have hempty : (jumps ω).filter (· ≤ (0 : ℝ≥0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs hle
    exact h0 (le_antisymm hle zero_le ▸ hs)
  rw [doleansDadeJumpExp_apply, hN0, hq0, hempty]
  simp

/-- When `jumps ω = ∅`, `doleansDadeJumpExp` reduces to the continuous Doléans–Dade exponential
`exp (N t ω - (1 / 2) * qC t ω)`. -/
theorem doleansDadeJumpExp_continuous {N qC : ℝ≥0 → Ω → ℝ} {jumps : Ω → Finset ℝ≥0}
    {t : ℝ≥0} {ω : Ω} (hJ : jumps ω = ∅) :
    doleansDadeJumpExp N qC jumps t ω = Real.exp (N t ω - (1 / 2 : ℝ) * qC t ω) := by
  simp [doleansDadeJumpExp_apply, hJ]

/-- Strict positivity of `doleansDadeJumpExp` under the explicit jump lower-bound guard
`∀ s ∈ jumps ω, s ≤ t → -1 < jumpProcess N s ω`. -/
theorem doleansDadeJumpExp_pos {N qC : ℝ≥0 → Ω → ℝ} {jumps : Ω → Finset ℝ≥0}
    {t : ℝ≥0} {ω : Ω} (hjump : ∀ s ∈ jumps ω, s ≤ t → -1 < jumpProcess N s ω) :
    0 < doleansDadeJumpExp N qC jumps t ω := by
  rw [doleansDadeJumpExp_apply]
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun s hs ↦ ?_)
  obtain ⟨hsJ, hst⟩ := Finset.mem_filter.mp hs
  exact mul_pos (by linarith [hjump s hsJ hst]) (Real.exp_pos _)

/-- **Gaussian `1/2`-factor witness for the Doléans–Dade exponential**:
for a standard Gaussian `W₁ ~ N(0, 1)` (representing Brownian motion at `t = 1` with `⟨W⟩₁ = 1`):
1. With the true `-1/2` factor, `∫ exp (-x - (1/2) * 1) d(N(0,1)) = 1` (true martingale mean).
2. Without the `1/2` factor, `∫ exp (-x - 1) d(N(0,1)) = exp (-1/2) ≠ 1` (fails to have unit
   expectation, hence cannot be a normalized martingale density). -/
theorem exists_doleansDade_without_half_not_martingale :
    (∫ x : ℝ, Real.exp (-x - (1 / 2 : ℝ) * 1) ∂(gaussianReal 0 1) = 1) ∧
    (∫ x : ℝ, Real.exp (-x - 1) ∂(gaussianReal 0 1) = Real.exp (-(1 / 2 : ℝ))) ∧
    (∫ x : ℝ, Real.exp (-x - 1) ∂(gaussianReal 0 1) ≠ 1) := by
  have hmgf : ∫ x : ℝ, Real.exp (-1 * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2 : ℝ) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (-1 : ℝ)
    simpa [mgf] using h
  have htrue : ∫ x : ℝ, Real.exp (-x - (1 / 2 : ℝ) * 1) ∂(gaussianReal 0 1) = 1 := by
    have hfac : (fun x : ℝ ↦ Real.exp (-x - (1 / 2 : ℝ) * 1)) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-1 * x) := funext fun x ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac, integral_const_mul, hmgf, ← Real.exp_add]
    norm_num
  have hfalse : ∫ x : ℝ, Real.exp (-x - 1) ∂(gaussianReal 0 1) = Real.exp (-(1 / 2 : ℝ)) := by
    have hfac : (fun x : ℝ ↦ Real.exp (-x - 1)) =
        fun x : ℝ ↦ Real.exp (-1 : ℝ) * Real.exp (-1 * x) := funext fun x ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac, integral_const_mul, hmgf, ← Real.exp_add]
    norm_num
  refine ⟨htrue, hfalse, ?_⟩
  rw [hfalse, ne_eq, Real.exp_eq_one_iff]
  norm_num

/-- Predicate stating that `Z` is the Doléans–Dade martingale density associated with a Structure
Condition driver `N` (typically `N = -∫ lam dM`), continuous quadratic variation `qC`, and finite
jump-time set `jumps`: `Z` agrees with `doleansDadeJumpExp N qC jumps` on `[0, T]` and satisfies
`IsMartingaleDensity ℱ P T Z`. -/
@[expose]
def IsDoleansDadeDensity {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (N qC : ℝ≥0 → Ω → ℝ) (jumps : Ω → Finset ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  IsMartingaleDensity ℱ P T Z ∧
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, ∀ s ∈ jumps ω, s ≤ t → -1 < jumpProcess N s ω) ∧
    ∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] doleansDadeJumpExp N qC jumps t

@[grind =]
theorem isDoleansDadeDensity_iff {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {N qC : ℝ≥0 → Ω → ℝ} {jumps : Ω → Finset ℝ≥0} {Z : ℝ≥0 → Ω → ℝ} :
    IsDoleansDadeDensity ℱ P T N qC jumps Z ↔
      IsMartingaleDensity ℱ P T Z ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, ∀ s ∈ jumps ω, s ≤ t → -1 < jumpProcess N s ω) ∧
        ∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] doleansDadeJumpExp N qC jumps t := Iff.rfl

end DoleansDadeJump

/-! ### Minimal martingale measure and Ansel–Stricker counterexample -/

section MinimalMartingaleMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω} {T : ℝ≥0}

/-- **Föllmer–Schweizer Minimal Martingale Measure (MMM)** on `[0, T]`:
a probability measure `Q` equivalent to `P` such that:
1. every coordinate `t ↦ X i (min t T)` is an `(ℱ, Q)`-martingale; and
2. every `L²(P)`-martingale `L` whose clamped version is strongly orthogonal to all `M i` under
   `P` (and `Q`-integrable on `[0, T]`) remains an `(ℱ, Q)`-martingale on `[0, T]`. -/
@[expose]
def IsMinimalMartingaleMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    {ι : Type*} (X M : ι → ℝ≥0 → Ω → ℝ) (Q : Measure Ω) : Prop :=
  IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    (∀ i, Martingale (fun t ω ↦ X i (min t T) ω) ℱ Q) ∧
    ∀ L : ℝ≥0 → Ω → ℝ,
      (∀ i, IsStronglyOrthogonalMartingales ℱ P 0
        (fun t ω ↦ L (min t T) ω) (fun t ω ↦ M i (min t T) ω)) →
      (∀ t, Integrable (fun ω ↦ L (min t T) ω) Q) →
      Martingale (fun t ω ↦ L (min t T) ω) ℱ Q

@[grind =]
theorem isMinimalMartingaleMeasure_iff {ι : Type*} {X M : ι → ℝ≥0 → Ω → ℝ} :
    IsMinimalMartingaleMeasure ℱ P T X M Q ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
        (∀ i, Martingale (fun t ω ↦ X i (min t T) ω) ℱ Q) ∧
        ∀ L : ℝ≥0 → Ω → ℝ,
          (∀ i, IsStronglyOrthogonalMartingales ℱ P 0
            (fun t ω ↦ L (min t T) ω) (fun t ω ↦ M i (min t T) ω)) →
          (∀ t, Integrable (fun ω ↦ L (min t T) ω) Q) →
          Martingale (fun t ω ↦ L (min t T) ω) ℱ Q := Iff.rfl

/-- **Föllmer–Schweizer Minimal Martingale Measure Characterization**:
if `Z` is a strictly positive martingale density on `[0, T]` whose clamped martingale preserves
strong orthogonality to the orthogonal complement of `M` (that is, every `L` strongly orthogonal to
all `M i` under `P` is also strongly orthogonal to `Z` under `P`), and every `X i` is a
`Q`-martingale under `Q = P.withDensity (ENNReal.ofReal ∘ Z T)`, then `Q` is a minimal martingale
measure. -/
theorem isMinimalMartingaleMeasure_of_withDensity [IsProbabilityMeasure P] {ι : Type*}
    {X M : ι → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsMartingaleDensity ℱ P T Z)
    (hX_mart : ∀ i, Martingale (fun t ω ↦ X i (min t T) ω) ℱ
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))))
    (hZ_orth : ∀ L : ℝ≥0 → Ω → ℝ,
      (∀ i, IsStronglyOrthogonalMartingales ℱ P 0
        (fun t ω ↦ L (min t T) ω) (fun t ω ↦ M i (min t T) ω)) →
      IsStronglyOrthogonalMartingales ℱ P 0
        (fun t ω ↦ L (min t T) ω) (fun t ω ↦ Z (min t T) ω)) :
    IsMinimalMartingaleMeasure ℱ P T X M (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := by
  refine ⟨hZ.withDensity_isProbabilityMeasure,
    hZ.withDensity_mutuallyAbsolutelyContinuous.1,
    hZ.withDensity_mutuallyAbsolutelyContinuous.2, hX_mart, fun L hLM hL_int ↦ ?_⟩
  exact martingale_withDensity_of_stronglyOrthogonal hZ (hZ_orth L hLM) hL_int

/-- **Stable-subspace Minimal Martingale Measure Criterion**:
when the centered density `Z - 1` (extended from `ℝ≥0` to `ℝ`) lies in the stable subspace
`stableSubspace J` of a vector stochastic integral `J` driven by `M` (`StableSubspace.lean`),
Jacod's strong-orthogonality preservation theorem automatically guarantees that `Z` is strongly
orthogonal to every `L` strongly orthogonal to all `M i`, so
`Q = P.withDensity (ENNReal.ofReal ∘ Z T)` is a minimal martingale measure whenever each `X i` is a
`Q`-martingale. -/
theorem isMinimalMartingaleMeasure_of_mem_stableSubspace [IsProbabilityMeasure P]
    {ι L_space : Type*} [Fintype ι] [AddCommGroup L_space] [Module ℝ L_space]
    {ℱR : Filtration ℝ mΩ}
    (hℱ_eq : ∀ t : ℝ≥0, ℱR (t : ℝ) = ℱ t)
    {X M : ι → ℝ≥0 → Ω → ℝ} {MR : ι → ℝ → Ω → ℝ}
    {ν : Ω → Measure ℝ} {C : ℝ → Ω → Matrix ι ι ℝ}
    {toProc : L_space →ₗ[ℝ] (ℝ → Ω → ι → ℝ)} {J : L_space →ₗ[ℝ] (ℝ → Ω → ℝ)}
    (hJ : IsVectorStochasticIntegral ℱR P 0 (T : ℝ) MR ν C toProc J)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsMartingaleDensity ℱ P T Z)
    (hZ_L2 : IsL2Martingale ℱ P (fun t ω ↦ Z (min t T) ω))
    (hZ_mem : ∃ N ∈ stableSubspace J, ∀ t : ℝ≥0, (fun ω ↦ Z (min t T) ω - 1) = N (t : ℝ))
    (hX_mart : ∀ i, Martingale (fun t ω ↦ X i (min t T) ω) ℱ
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))))
    (hLift : ∀ L : ℝ≥0 → Ω → ℝ,
      (∀ i, IsStronglyOrthogonalMartingales ℱ P 0
        (fun t ω ↦ L (min t T) ω) (fun t ω ↦ M i (min t T) ω)) →
      ∃ LR : ℝ → Ω → ℝ, (∀ t : ℝ≥0, LR (t : ℝ) = L (min t T)) ∧
        IsL2Martingale ℱR P LR ∧
        ∀ i, IsStronglyOrthogonalMartingales ℱR P 0 (MR i) LR) :
    IsMinimalMartingaleMeasure ℱ P T X M (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := by
  obtain ⟨N, hN_mem, hZN⟩ := hZ_mem
  obtain ⟨h, rfl⟩ := mem_stableSubspace_iff.mp hN_mem
  refine isMinimalMartingaleMeasure_of_withDensity hZ hX_mart fun L hLM ↦ ?_
  obtain ⟨LR, hLR_eq, hLR_L2, hMR_LR⟩ := hLift L hLM
  have horthR : IsStronglyOrthogonalMartingales ℱR P 0 (J h) LR :=
    hJ.stronglyOrthogonal_of_forall_component hLR_L2 hMR_LR h
  have hL_L2 : IsL2Martingale ℱ P (fun t ω ↦ L (min t T) ω) := by
    refine ⟨⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩, fun t ↦ ?_⟩
    · dsimp only
      rw [← hℱ_eq t, show (fun ω ↦ L (min t T) ω) = LR (t : ℝ) from (hLR_eq t).symm]
      exact hLR_L2.1.stronglyMeasurable (t : ℝ)
    · dsimp only
      rw [← hℱ_eq s, show (fun ω ↦ L (min t T) ω) = LR (t : ℝ) from (hLR_eq t).symm,
        show (fun ω ↦ L (min s T) ω) = LR (s : ℝ) from (hLR_eq s).symm]
      exact hLR_L2.1.condExp_ae_eq (NNReal.coe_le_coe.mpr hst)
    · dsimp only
      rw [show (fun ω ↦ L (min t T) ω) = LR (t : ℝ) from (hLR_eq t).symm]
      exact hLR_L2.2 (t : ℝ)
  have hprod_eq (u : ℝ≥0) :
      (fun ω ↦ (Z (min u T) ω - 1) * L (min u T) ω - (Z 0 ω - 1) * L 0 ω) =
        fun ω ↦ J h (u : ℝ) ω * LR (u : ℝ) ω - J h (0 : ℝ) ω * LR (0 : ℝ) ω := by
    ext ω
    have hZ0 : Z 0 ω - 1 = J h (0 : ℝ) ω := by
      simpa only [min_eq_left zero_le, NNReal.coe_zero] using congrFun (hZN 0) ω
    have hL0 : L 0 ω = LR (0 : ℝ) ω := by
      simpa only [min_eq_left zero_le, NNReal.coe_zero] using (congrFun (hLR_eq 0) ω).symm
    rw [congrFun (hZN u) ω, ← congrFun (hLR_eq u) ω, hZ0, hL0]
  have hJL_mart : Martingale
      (fun t ω ↦ (Z (min t T) ω - 1) * L (min t T) ω - (Z 0 ω - 1) * L 0 ω) ℱ P := by
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · dsimp only
      rw [← hℱ_eq t, hprod_eq t]
      exact horthR.2.2.stronglyMeasurable (t : ℝ)
    · dsimp only
      rw [← hℱ_eq s, hprod_eq t, hprod_eq s]
      exact horthR.2.2.condExp_ae_eq (NNReal.coe_le_coe.mpr hst)
  have hL_diff_mart : Martingale (fun t ω ↦ L (min t T) ω - L 0 ω) ℱ P := by
    have hL0 : Martingale (fun _ ω ↦ L 0 ω) ℱ P := by
      have h0_sm : StronglyMeasurable[ℱ 0] (L 0) := by
        simpa only [min_eq_left zero_le] using hL_L2.1.stronglyMeasurable 0
      have h0_int : Integrable (L 0) P := by
        simpa only [min_eq_left zero_le] using hL_L2.1.integrable 0
      refine ⟨fun t ↦ h0_sm.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)), fun s t _ ↦ ?_⟩
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
        (h0_sm.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s))) h0_int)
    exact hL_L2.1.sub hL0
  refine ⟨hL_L2, hZ_L2, ?_⟩
  have hsum := hJL_mart.add hL_diff_mart
  convert hsum using 1
  ext t ω
  simp only [Pi.add_apply, min_eq_left zero_le]
  ring

/-- **Uniqueness of the minimal martingale measure**:
if `Q₁` and `Q₂` are two minimal martingale measures on `[0, T]` with densities `Z₁`, `Z₂` relative
to `P` such that `Z₁ - Z₂` is strongly orthogonal to every `M i` (as occurs when the two densities
agree on the `M`-generated subspace) and `Z₁ - Z₂` is `Q₁`- and `Q₂`-integrable, then `Q₁ = Q₂`. -/
theorem eq_of_isMinimalMartingaleMeasure {ι : Type*}
    {X M : ι → ℝ≥0 → Ω → ℝ} {Z₁ Z₂ : ℝ≥0 → Ω → ℝ}
    (hZ₁ : IsMartingaleDensity ℱ P T Z₁) (hZ₂ : IsMartingaleDensity ℱ P T Z₂)
    (hQ₁ : IsMinimalMartingaleMeasure ℱ P T X M
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z₁ T ω))))
    (hQ₂ : IsMinimalMartingaleMeasure ℱ P T X M
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z₂ T ω))))
    (horth : ∀ i, IsStronglyOrthogonalMartingales ℱ P 0
      (fun t ω ↦ Z₁ (min t T) ω - Z₂ (min t T) ω) (fun t ω ↦ M i (min t T) ω))
    (hint₁ : ∀ t, Integrable (fun ω ↦ Z₁ (min t T) ω - Z₂ (min t T) ω)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z₁ T ω))))
    (hint₂ : ∀ t, Integrable (fun ω ↦ Z₁ (min t T) ω - Z₂ (min t T) ω)
      (P.withDensity (fun ω ↦ ENNReal.ofReal (Z₂ T ω)))) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (Z₁ T ω)) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (Z₂ T ω)) := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z₁ t ω - Z₂ t ω
  have hL0 : L 0 =ᵐ[P] 0 := by
    filter_upwards [hZ₁.zero_ae_eq_one, hZ₂.zero_ae_eq_one] with ω h1 h2
    simp only [L, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hzero {Z : ℝ≥0 → Ω → ℝ} (hZ : IsMartingaleDensity ℱ P T Z)
      (hQ : IsMinimalMartingaleMeasure ℱ P T X M
        (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))))
      (hint : ∀ t, Integrable (fun ω ↦ L (min t T) ω)
        (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)))) :
      Integrable (fun ω ↦ Z T ω * L T ω) P ∧ ∫ ω, Z T ω * L T ω ∂P = 0 := by
    have : IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) := hQ.1
    have hL_Q := hQ.2.2.2.2 L horth hint
    have hQ0 : ∫ ω, L T ω ∂(P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))) = 0 := by
      have heq := hL_Q.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
      simp only [Measure.restrict_univ, min_eq_left zero_le, min_self] at heq
      rw [← heq, integral_congr_ae (hQ.2.1.ae_eq hL0)]; simp
    have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z T ω)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable hZ.aemeasurable_terminal
    have hlt : ∀ᵐ ω ∂P, ENNReal.ofReal (Z T ω) < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hae : (fun ω ↦ (ENNReal.ofReal (Z T ω)).toReal • L T ω) =ᵐ[P]
        fun ω ↦ Z T ω * L T ω :=
      (hZ.ae_pos ⟨zero_le, le_rfl⟩).mono fun ω hpos ↦ by
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hpos.le]
    refine ⟨((integrable_withDensity_iff_integrable_smul₀' hof hlt).mp
        (by simpa only [min_self] using hint T)).congr hae, ?_⟩
    rw [← integral_congr_ae hae,
      ← integral_withDensity_eq_integral_toReal_smul₀ hof hlt (L T), hQ0]
  obtain ⟨hZ1L_int, hZ1L_eq⟩ := hzero hZ₁ hQ₁ hint₁
  obtain ⟨hZ2L_int, hZ2L_eq⟩ := hzero hZ₂ hQ₂ hint₂
  have hsq_eq : (fun ω ↦ (Z₁ T ω - Z₂ T ω) ^ 2) =
      fun ω ↦ Z₁ T ω * L T ω - Z₂ T ω * L T ω := funext fun ω ↦ by dsimp only [L]; ring
  have hsq_int : Integrable (fun ω ↦ (Z₁ T ω - Z₂ T ω) ^ 2) P :=
    hsq_eq ▸ hZ1L_int.sub hZ2L_int
  have hsq_zero : ∫ ω, (Z₁ T ω - Z₂ T ω) ^ 2 ∂P = 0 := by
    rw [hsq_eq, integral_sub hZ1L_int hZ2L_int, hZ1L_eq, hZ2L_eq, sub_self]
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hsq_zero
  exact withDensity_congr_ae <| hae_sq.mono fun ω hω ↦ by
    simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hω; dsimp only; rw [hω]

/-! ### Ansel–Stricker 3-point signed-density counterexample (Remark 2.3) -/

private noncomputable def finThreeProb : Measure (Fin 3) :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac 0 +
  (ENNReal.ofReal (1 / 4)) • Measure.dirac 1 +
  (ENNReal.ofReal (1 / 4)) • Measure.dirac 2

private lemma isProbabilityMeasure_finThreeProb : IsProbabilityMeasure finThreeProb := by
  refine ⟨?_⟩
  simp only [finThreeProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_finThreeProb (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂finThreeProb = (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 + (1 / 4 : ℝ) * f 2 := by
  have : IsFiniteMeasure ((ENNReal.ofReal (1 / 2)) • Measure.dirac (0 : Fin 3)) := ⟨by simp⟩
  have : IsFiniteMeasure ((ENNReal.ofReal (1 / 4)) • Measure.dirac (1 : Fin 3)) := ⟨by simp⟩
  have : IsFiniteMeasure ((ENNReal.ofReal (1 / 4)) • Measure.dirac (2 : Fin 3)) := ⟨by simp⟩
  have : IsFiniteMeasure ((ENNReal.ofReal (1 / 2)) • Measure.dirac (0 : Fin 3) +
      (ENNReal.ofReal (1 / 4)) • Measure.dirac (1 : Fin 3)) :=
    ⟨by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
        Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_lt_top⟩
  simp only [finThreeProb, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]

private def finThreeFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 3)) where
  seq t := if (1 : ℝ≥0) ≤ t then inferInstance else ⊥
  mono' s t hst := by
    dsimp only; split_ifs with hs ht
    · exact le_rfl
    · exact absurd (hs.trans hst) ht
    · exact bot_le
    · exact le_rfl
  le' t := by split_ifs; exacts [le_rfl, bot_le]

private def finThreeJumpVal : Fin 3 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 2

private def finThreeM (t : ℝ≥0) (ω : Fin 3) : ℝ :=
  if (1 : ℝ≥0) ≤ t then finThreeJumpVal ω else 0

private def finThreeA (t : ℝ≥0) (_ : Fin 3) : ℝ :=
  if (1 : ℝ≥0) ≤ t then (3 / 2 : ℝ) else 0

private def finThreeX (t : ℝ≥0) (ω : Fin 3) : ℝ := finThreeM t ω + finThreeA t ω

private def finThreeZ (t : ℝ≥0) (ω : Fin 3) : ℝ := 1 - (1 : ℝ) * finThreeM t ω

private lemma martingale_finThree_step {g : Fin 3 → ℝ} (hint : ∫ ω, g ω ∂finThreeProb = 0) :
    Martingale (fun t ω ↦ if (1 : ℝ≥0) ≤ t then g ω else 0) finThreeFiltration finThreeProb := by
  have : IsProbabilityMeasure finThreeProb := isProbabilityMeasure_finThreeProb
  have hadp : StronglyAdapted finThreeFiltration (fun t ω ↦ if (1 : ℝ≥0) ≤ t then g ω else 0) :=
    fun t ↦ by
      by_cases ht : (1 : ℝ≥0) ≤ t
      · rw [show finThreeFiltration t = (inferInstance : MeasurableSpace (Fin 3)) by
          simp [finThreeFiltration, ht]]
        exact Measurable.stronglyMeasurable Measurable.of_discrete
      · rw [show finThreeFiltration t = ⊥ by simp [finThreeFiltration, ht]]
        simpa only [ht, ↓reduceIte] using stronglyMeasurable_const
  rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ Integrable.of_finite]
  intro s t hst A hA
  by_cases hs : (1 : ℝ≥0) ≤ s
  · simp [hs, hs.trans hst]
  · rw [show finThreeFiltration s = ⊥ by simp [finThreeFiltration, hs]] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, hs, ↓reduceIte, integral_zero]
      by_cases ht : (1 : ℝ≥0) ≤ t
      · simpa only [ht, ↓reduceIte] using hint.symm
      · simp [ht]

/-- **Ansel–Stricker (1992) signed-density counterexample**:
on the nontrivial 3-point space `Fin 3` (`P = (1/2) δ₀ + (1/4) δ₁ + (1/4) δ₂`) with one-step
filtration `ℱ_t = ⊥` (`t < 1`), `ℱ_t = ⊤` (`t ≥ 1`), the semimartingale
`X_t = M_t + A_t` with jump martingale `M_1 = (-1, 0, 2)` (mean `0`, variance `⟨M⟩_1 = 3/2`) and
predictable drift `A_1 = 3/2 = λ ⟨M⟩_1` (`λ = 1`) satisfies `SatisfiesStructureCondition`, and its
Doléans–Dade candidate density `Z_1 = 1 - λ M_1 = (2, 1, -1)` satisfies `E_P[Z_1] = 1` and
`E_P[Z_1 X_1] = 0`, **yet takes the strictly negative value `Z_1(2) = -1 < 0` on the atom `{2}` of
positive probability `P({2}) = 1/4 > 0`**. Thus the Structure Condition alone does not guarantee
positivity of the minimal signed martingale measure density. -/
theorem exists_structureCondition_signed_doleansDade_finThree :
    ∃ (P : Measure (Fin 3)) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 3)))
      (X M A : Fin 1 → ℝ≥0 → Fin 3 → ℝ) (X₀ : Fin 1 → Fin 3 → ℝ)
      (C : ℝ → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ) (ν : Fin 3 → Measure ℝ)
      (lam : ℝ → Fin 3 → Fin 1 → ℝ) (Z : ℝ≥0 → Fin 3 → ℝ),
      Nontrivial (Fin 3) ∧ IsProbabilityMeasure P ∧
      SatisfiesStructureCondition ℱ P 1 X M A X₀ C ν lam ∧
      (∀ t ω, Z t ω = doleansDadeJumpExp (fun s ω' ↦ -(lam 1 ω' 0 * M 0 s ω')) 0
        (fun _ ↦ {1}) t ω) ∧
      (∀ t ω, Z t ω = 1 - lam 1 ω 0 * M 0 t ω) ∧
      Martingale (fun t ω ↦ Z (min t 1) ω) ℱ P ∧
      Martingale (fun t ω ↦ Z (min t 1) ω * X 0 (min t 1) ω) ℱ P ∧
      Z 0 =ᵐ[P] 1 ∧ (∫ ω, Z 1 ω ∂P = 1) ∧ (∫ ω, Z 1 ω * X 0 1 ω ∂P = 0) ∧
      (0 < P {(2 : Fin 3)}) ∧ (Z 1 2 < 0) := by
  have : IsProbabilityMeasure finThreeProb := isProbabilityMeasure_finThreeProb
  have hM_mart : Martingale finThreeM finThreeFiltration finThreeProb :=
    martingale_finThree_step (by rw [integral_finThreeProb]; norm_num [finThreeJumpVal])
  have hMsq_mart : Martingale (fun t ω ↦
      finThreeM (min t 1) ω * finThreeM (min t 1) ω -
        if (1 : ℝ) ≤ ((min t 1 : ℝ≥0) : ℝ) then (3 / 2 : ℝ) else 0)
      finThreeFiltration finThreeProb := by
    have hstep := martingale_finThree_step
      (g := fun ω ↦ finThreeJumpVal ω * finThreeJumpVal ω - (3 / 2 : ℝ))
      (by rw [integral_finThreeProb]; norm_num [finThreeJumpVal])
    convert hstep using 1
    ext t ω
    by_cases ht : (1 : ℝ≥0) ≤ t
    · simp [finThreeM, ht]
    · have ht' : ¬ ((1 : ℝ) ≤ (t : ℝ)) := by exact_mod_cast ht
      simp [finThreeM, min_eq_left (le_of_not_ge ht), ht, ht']
  let q : Fin 1 → Fin 1 → ℝ → Fin 3 → ℝ :=
    fun _ _ t _ ↦ if (1 : ℝ) ≤ t then (3 / 2 : ℝ) else 0
  let C : ℝ → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Matrix.of fun _ _ ↦ (3 / 2 : ℝ)
  let ν : Fin 3 → Measure ℝ := fun _ ↦ Measure.dirac (1 : ℝ)
  let lam : ℝ → Fin 3 → Fin 1 → ℝ := fun _ _ _ ↦ (1 : ℝ)
  have hA_pred : IsStronglyPredictable finThreeFiltration finThreeA :=
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      finThreeFiltration.measurable_fst_predictable).stronglyMeasurable
  have hSC : SatisfiesStructureCondition finThreeFiltration finThreeProb 1
      (fun _ ↦ finThreeX) (fun _ ↦ finThreeM) (fun _ ↦ finThreeA) (fun _ _ ↦ 0) C ν lam := by
    refine ⟨fun _ ↦ ?_, ⟨q, .of_forall fun ω ↦ ?_, fun _ _ ↦ hMsq_mart⟩,
      stronglyMeasurable_const, .of_forall fun _ ↦ ?_, fun _ t _ ↦ ?_⟩
    · refine ⟨stronglyMeasurable_const, Locally.of_prop hM_mart,
        .of_forall fun _ ↦ by simp [finThreeM], hA_pred,
        .of_forall fun _ ↦ by simp [finThreeA], fun _ a b _ _ ↦ ?_,
        fun t _ ↦ .of_forall fun ω ↦ by simp [finThreeX]⟩
      rw [Set.univ_inter]
      have hmono : MonotoneOn (fun s ↦ finThreeA s (0 : Fin 3)) (Set.Icc a b) :=
        fun x _ y _ hxy ↦ by
        dsimp only [finThreeA]; split_ifs with hx hy
        · exact le_rfl
        · exact absurd (hx.trans hxy) hy
        · norm_num
        · exact le_rfl
      exact hmono.boundedVariationOn (C := 3 / 2) fun x _ ↦ by
        dsimp only [finThreeA]; split_ifs <;> norm_num
    · refine ⟨fun _ _ ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by ext i j; simp [C], fun v ↦ by
          simp only [C, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
          nlinarith [sq_nonneg (v 0)]⟩,
        fun i j s t _ hst _ ↦ ⟨integrableOn_const (measure_ne_top (ν ω) _), ?_⟩⟩
      simp only [q, C, ν, Matrix.of_apply, setIntegral_const, smul_eq_mul, Measure.real]
      by_cases hs1 : (1 : ℝ) ≤ s
      · have hnotmem : (1 : ℝ) ∉ Set.Ioc s t := fun h ↦ not_lt_of_ge hs1 h.1
        simp [hs1, hs1.trans hst, Measure.dirac_apply' _ measurableSet_Ioc, hnotmem]
      · by_cases ht1' : (1 : ℝ) ≤ t
        · have hmem : (1 : ℝ) ∈ Set.Ioc s t := ⟨lt_of_not_ge hs1, ht1'⟩
          simp [hs1, ht1', Measure.dirac_apply' _ measurableSet_Ioc, hmem]
        · have hnotmem : (1 : ℝ) ∉ Set.Ioc s t := fun h ↦ ht1' h.2
          simp [hs1, ht1', Measure.dirac_apply' _ measurableSet_Ioc, hnotmem]
    · simp only [covMatrixQuadForm_apply, C, lam, Fin.sum_univ_one, Matrix.of_apply, mul_one]
      exact integrableOn_const (measure_ne_top (ν 0) _)
    · refine .of_forall fun ω ↦ ?_
      simp only [finThreeA, C, ν, lam, Fin.sum_univ_one, Matrix.of_apply, mul_one,
        setIntegral_const, smul_eq_mul, Measure.real]
      by_cases ht1 : (1 : ℝ≥0) ≤ t
      · have hmem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (t : ℝ) := ⟨zero_lt_one, by exact_mod_cast ht1⟩
        simp [ht1, Measure.dirac_apply' _ measurableSet_Ioc, hmem]
      · have ht1R : ¬ ((1 : ℝ) ≤ (t : ℝ)) := by exact_mod_cast ht1
        have hnotmem : (1 : ℝ) ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h ↦ ht1R h.2
        simp [ht1, Measure.dirac_apply' _ measurableSet_Ioc, hnotmem]
  have hZ_dd (t : ℝ≥0) (ω : Fin 3) :
      finThreeZ t ω = doleansDadeJumpExp (fun s ω' ↦ -(lam 1 ω' 0 * finThreeM s ω')) 0
        (fun _ ↦ {1}) t ω := by
    have hjump1 : jumpProcess (fun s ω' ↦ -(lam 1 ω' 0 * finThreeM s ω')) 1 ω =
        -finThreeJumpVal ω := by
      have hleft : leftLimProcess (fun s ω' ↦ -(lam 1 ω' 0 * finThreeM s ω')) 1 ω = 0 := by
        have hev : (fun s : ℝ≥0 ↦ -(lam 1 ω 0 * finThreeM s ω)) =ᶠ[𝓝[<] 1] fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
          simp [finThreeM, not_le_of_gt hs]
        have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
        exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' hev.symm)
      rw [jumpProcess_apply, hleft, sub_zero]
      simp [lam, finThreeM]
    rw [doleansDadeJumpExp_apply]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · have hflt : ({1} : Finset ℝ≥0).filter (· ≤ t) = {1} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun hs ↦ ⟨hs, hs ▸ ht⟩⟩
      rw [hflt, Finset.prod_singleton, hjump1]
      simp only [lam, finThreeZ, finThreeM, ht, ↓reduceIte, one_mul, Pi.zero_apply, mul_zero,
        sub_zero]
      calc 1 - finThreeJumpVal ω
          = (1 + -finThreeJumpVal ω) * (Real.exp (-finThreeJumpVal ω) *
              Real.exp (- -finThreeJumpVal ω)) := by
            rw [← Real.exp_add, neg_neg, neg_add_cancel, Real.exp_zero, mul_one]; ring
        _ = Real.exp (-finThreeJumpVal ω) *
              ((1 + -finThreeJumpVal ω) * Real.exp (- -finThreeJumpVal ω)) := by ring
    · have hflt : ({1} : Finset ℝ≥0).filter (· ≤ t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hs hle
        exact ht ((Finset.mem_singleton.mp hs) ▸ hle)
      simp [finThreeZ, finThreeM, ht, hflt]
  have hZ_mart : Martingale (fun t ω ↦ finThreeZ (min t 1) ω) finThreeFiltration finThreeProb := by
    convert (martingale_const finThreeFiltration finThreeProb (1 : ℝ)).sub (hM_mart.const_min 1)
      using 1
    ext t ω
    simp [finThreeZ, min_comm]
  have hZX_mart :
      Martingale (fun t ω ↦ finThreeZ (min t 1) ω * finThreeX (min t 1) ω)
        finThreeFiltration finThreeProb := by
    have hstep := martingale_finThree_step
      (g := fun ω ↦ (1 - finThreeJumpVal ω) * (finThreeJumpVal ω + (3 / 2 : ℝ)))
      (by rw [integral_finThreeProb]; norm_num [finThreeJumpVal])
    convert hstep using 1
    ext t ω
    by_cases ht : (1 : ℝ≥0) ≤ t
    · simp [finThreeZ, finThreeX, finThreeM, finThreeA, ht]
    · simp [finThreeZ, finThreeX, finThreeM, finThreeA, min_eq_left (le_of_not_ge ht), ht]
  have hP2_pos : 0 < finThreeProb {(2 : Fin 3)} := by
    simp only [finThreeProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_of_mem,
      Set.mem_singleton_iff]
    norm_num
  exact ⟨finThreeProb, finThreeFiltration, fun _ ↦ finThreeX, fun _ ↦ finThreeM,
    fun _ ↦ finThreeA, fun _ _ ↦ 0, C, ν, lam, finThreeZ, inferInstance,
    isProbabilityMeasure_finThreeProb, hSC, hZ_dd, fun _ _ ↦ rfl, hZ_mart, hZX_mart,
    .of_forall fun _ ↦ by simp [finThreeZ, finThreeM],
    by rw [integral_finThreeProb]; norm_num [finThreeZ, finThreeM, finThreeJumpVal],
    by rw [integral_finThreeProb]; norm_num [finThreeZ, finThreeX, finThreeM, finThreeA,
      finThreeJumpVal],
    hP2_pos, by norm_num [finThreeZ, finThreeM, finThreeJumpVal]⟩

end MinimalMartingaleMeasure

end PaperLib.ProbabilityTheory
