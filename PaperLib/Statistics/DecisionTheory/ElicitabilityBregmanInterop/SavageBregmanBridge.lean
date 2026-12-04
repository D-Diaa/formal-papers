module

public import PaperLib.Statistics.Estimation.Elicitability.Measure
public import PaperLib.Statistics.IsotonicRegression.Bregman

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Density

/-!
# Pointwise & Measure Consistency and the Savage--Bregman Bridge

This module connects density-level and measure-level scoring-rule elicitability and identifiability
(`PaperLib.Statistics.Estimation.Elicitability.Measure`) with the pointwise Bregman divergence
calculus (`PaperLib.Statistics.IsotonicRegression.Bregman`), establishing Savage's consistency
theorem and Pythagorean expectation decomposition under standard Lean axioms.

## Main declarations

In `namespace PaperLib.Statistics.DecisionTheory`:

1. **Density / random-variable / measure-law consistency bridge**:
   - `isConsistent_iff_isMeasureConsistent_law`,
     `isStrictlyConsistent_iff_isMeasureStrictlyConsistent`,
     `isMeasureConsistent_withDensity_image_iff`,
     `isMeasureStrictlyConsistent_withDensity_image_iff`,
     `isElicitable_iff_isMeasureElicitable_law`,
     `isIdentifiable_iff_isMeasureIdentifiable_law`.
   - `isMeasureConsistent_map_image_iff`,
     `isMeasureStrictlyConsistent_map_image_iff`,
     `integrable_comp_of_hasLaw_withDensity`,
     `integral_comp_eq_of_hasLaw_withDensity`,
     `meanSet_eq_meanMeasureSet_withDensity`.
2. **Savage's theorem and Bregman Pythagorean expectation decomposition**:
   - `integrable_bregmanPointwiseLoss`,
     `bregmanPointwiseLoss_pythagoreanExpectation_decomp`,
     `bregmanPointwiseLoss_pythagoreanExpectation_rv`,
     `bregmanPointwiseLoss_expectation_at_mean_eq_jensenGap`,
     `bregmanPointwiseLoss_jensen_ineq`.
   - `bregmanPointwiseLoss_add_affine_eq`,
     `bregmanPointwiseLoss_const_mul_eq`,
     `measurable_bregmanPointwiseLoss_of_convexOn_differentiable`.
   - `bregmanPointwiseLoss_consistent_mean`,
     `bregmanPointwiseLoss_strictlyConsistent_mean`,
     `bregmanPointwiseLoss_strictlyConsistent_meanSet`,
     `bregmanPointwiseLoss_mean_elicitable`,
     `bregmanPointwiseLoss_expectedScore_le_on`,
     `bregmanPointwiseLoss_expectedScore_lt_on`.
   - `hasDerivAt_bregmanPointwiseLoss_forecast`,
     `bregmanDerivIdentFun_isMeasureStrictlyIdentifiable_mean`.
3. **Concrete benchmarks and sharpness witnesses**:
   - `bregmanPointwiseLoss_sqrtQuad_strictlyConsistent_mean`,
     `bregmanPointwiseLoss_id_consistent_not_strict_mean`,
     `bregmanPointwiseLoss_negSq_not_consistent_mean`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.Statistics Set
open scoped NNReal

namespace PaperLib.Statistics.DecisionTheory

/-! ### Section 1: Density, Random-Variable, and Measure-Law Consistency Bridge -/

section LawBridge

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Exact equivalence between density-level consistency with respect to `μ` and measure-level
consistency on the induced density-measure family
`{P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))}`. -/
theorem isConsistent_iff_isMeasureConsistent_law {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tf : (α → ℝ) → Set β} {Tm : Measure α → Set β}
    (hcompat : ∀ f ∈ F', Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Tf f)
    {s : β × α → ℝ} :
    IsConsistent μ F' Tf s ↔
      IsMeasureConsistent
        {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} Tm s := by
  have hint_eq : ∀ f ∈ F', ∀ x : β,
      Integrable (fun y ↦ s (x, y)) (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) ↔
        Integrable (fun y ↦ s (x, y) * f y) μ := fun f hf x ↦ by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff (hF'_meas f hf) (hF'_nn f hf)]
    simp only [smul_eq_mul, mul_comm]
  have hval_eq : ∀ f ∈ F', ∀ x : β,
      ∫ y, s (x, y) ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) =
        ∫ y, s (x, y) * f y ∂μ := fun f hf x ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal (hF'_meas f hf) (hF'_nn f hf)]
    simp only [smul_eq_mul, mul_comm]
  constructor
  · intro hd
    rcases isConsistent_iff.1 hd with ⟨hs_meas, hd_body⟩
    refine isMeasureConsistent_iff.2 ⟨hs_meas, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ x
    rcases hd_body f hf x with ⟨hint, hle⟩
    refine ⟨(hint_eq f hf x).mpr hint, fun t htm ↦ ?_⟩
    have htf : t ∈ Tf f := (hcompat f hf) ▸ htm
    rw [hval_eq f hf t, hval_eq f hf x]
    exact hle t htf
  · intro hm
    rcases isMeasureConsistent_iff.1 hm with ⟨hs_meas, hm_body⟩
    refine isConsistent_iff.2 ⟨hs_meas, fun f hf x ↦ ?_⟩
    have hP : μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∈
        {P | ∃ g ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (g y))} := ⟨f, hf, rfl⟩
    rcases hm_body _ hP x with ⟨hint, hle⟩
    refine ⟨(hint_eq f hf x).mp hint, fun t htf ↦ ?_⟩
    have htm : t ∈ Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := (hcompat f hf).symm ▸ htf
    have hle' := hle t htm
    rwa [hval_eq f hf t, hval_eq f hf x] at hle'

/-- Exact equivalence between density-level strict consistency and measure-level strict consistency
on the induced density-measure family. -/
theorem isStrictlyConsistent_iff_isMeasureStrictlyConsistent {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tf : (α → ℝ) → Set β} {Tm : Measure α → Set β}
    (hcompat : ∀ f ∈ F', Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Tf f)
    {s : β × α → ℝ} :
    IsStrictlyConsistent μ F' Tf s ↔
      IsMeasureStrictlyConsistent
        {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} Tm s :=
  (PaperLib.Statistics.isStrictlyConsistent_withDensity_iff hF'_meas hF'_nn hcompat).symm

private lemma image_withDensity_eq_setOf {μ : Measure α} (F' : Set (α → ℝ)) :
    (fun f ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) '' F' =
      {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} := by
  ext P
  simp [eq_comm]

/-- Image formulation of the density-to-measure consistency bridge for `μ.withDensity`. -/
theorem isMeasureConsistent_withDensity_image_iff {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tm : Measure α → Set β} {s : β × α → ℝ} :
    IsMeasureConsistent
        ((fun f ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) '' F') Tm s ↔
      IsConsistent μ F' (fun f ↦ Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) s := by
  rw [image_withDensity_eq_setOf]
  exact (isConsistent_iff_isMeasureConsistent_law hF'_meas hF'_nn (fun _ _ ↦ rfl)).symm

/-- Image formulation of the density-to-measure strict consistency bridge for `μ.withDensity`. -/
theorem isMeasureStrictlyConsistent_withDensity_image_iff {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tm : Measure α → Set β} {s : β × α → ℝ} :
    IsMeasureStrictlyConsistent
        ((fun f ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) '' F') Tm s ↔
      IsStrictlyConsistent μ F' (fun f ↦ Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) s := by
  rw [image_withDensity_eq_setOf]
  exact PaperLib.Statistics.isStrictlyConsistent_withDensity_iff hF'_meas hF'_nn (fun _ _ ↦ rfl)

/-- Density-level elicitability on `F'` is equivalent to measure-level elicitability on the
corresponding `withDensity` family. -/
theorem isElicitable_iff_isMeasureElicitable_law {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tf : (α → ℝ) → Set β} {Tm : Measure α → Set β}
    (hcompat : ∀ f ∈ F', Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Tf f) :
    IsElicitable μ F' Tf ↔
      IsMeasureElicitable
        {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} Tm := by
  simp only [isElicitable_iff, isMeasureElicitable_iff,
    isStrictlyConsistent_iff_isMeasureStrictlyConsistent hF'_meas hF'_nn hcompat]

/-- Density-level identifiability on `F'` is equivalent to measure-level identifiability on the
corresponding `withDensity` family. -/
theorem isIdentifiable_iff_isMeasureIdentifiable_law {μ : Measure α} {F' : Set (α → ℝ)}
    (hF'_meas : ∀ f ∈ F', AEMeasurable f μ) (hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[μ] f)
    {Tf : (α → ℝ) → Set β} {Tm : Measure α → Set β}
    (hcompat : ∀ f ∈ F', Tm (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Tf f) :
    IsIdentifiable μ F' Tf ↔
      IsMeasureIdentifiable
        {P | ∃ f ∈ F', P = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))} Tm := by
  simp only [isIdentifiable_iff, isMeasureIdentifiable_iff,
    (PaperLib.Statistics.isStrictlyIdentifiable_withDensity_iff hF'_meas hF'_nn hcompat).symm]

/-- Measure-level consistency on the pushforward family `Measure.map Y '' 𝒢` is equivalent to
consistency on `𝒢` with the pulled-back functional `P ↦ Tm (P.map Y)` and scoring function
`(x, ω) ↦ s (x, Y ω)`. -/
theorem isMeasureConsistent_map_image_iff {Y : Ω → α} (hY : Measurable Y)
    {𝒢 : Set (Measure Ω)} {Tm : Measure α → Set β} {s : β × α → ℝ} (hs : Measurable s) :
    IsMeasureConsistent (Measure.map Y '' 𝒢) Tm s ↔
      IsMeasureConsistent 𝒢 (fun P ↦ Tm (P.map Y)) (fun p ↦ s (p.1, Y p.2)) := by
  have hs_pull : Measurable (fun p : β × Ω ↦ s (p.1, Y p.2)) :=
    hs.comp (measurable_fst.prodMk (hY.comp measurable_snd))
  have hs_slice : ∀ x : β, Measurable (fun y : α ↦ s (x, y)) :=
    fun x ↦ hs.comp (measurable_const.prodMk measurable_id)
  have hint_eq : ∀ (P : Measure Ω) (x : β),
      Integrable (fun y ↦ s (x, y)) (P.map Y) ↔ Integrable (fun ω ↦ s (x, Y ω)) P :=
    fun P x ↦ integrable_map_measure (hs_slice x).aestronglyMeasurable hY.aemeasurable
  have hval_eq : ∀ (P : Measure Ω) (x : β),
      ∫ y, s (x, y) ∂(P.map Y) = ∫ ω, s (x, Y ω) ∂P :=
    fun P x ↦ integral_map hY.aemeasurable (hs_slice x).aestronglyMeasurable
  constructor
  · intro hm
    rcases isMeasureConsistent_iff.1 hm with ⟨_, hm_body⟩
    refine isMeasureConsistent_iff.2 ⟨hs_pull, fun P hP x ↦ ?_⟩
    rcases hm_body (P.map Y) ⟨P, hP, rfl⟩ x with ⟨hint, hle⟩
    refine ⟨(hint_eq P x).mp hint, fun t ht ↦ ?_⟩
    have hle' := hle t ht
    rwa [hval_eq P t, hval_eq P x] at hle'
  · intro hp
    rcases isMeasureConsistent_iff.1 hp with ⟨_, hp_body⟩
    refine isMeasureConsistent_iff.2 ⟨hs, ?_⟩
    rintro _ ⟨P, hP, rfl⟩ x
    rcases hp_body P hP x with ⟨hint, hle⟩
    refine ⟨(hint_eq P x).mpr hint, fun t ht ↦ ?_⟩
    rw [hval_eq P t, hval_eq P x]
    exact hle t ht

/-- Measure-level strict consistency on the pushforward family `Measure.map Y '' 𝒢` is equivalent
to strict consistency on `𝒢` with the pulled-back functional `P ↦ Tm (P.map Y)` and scoring
function `(x, ω) ↦ s (x, Y ω)`. -/
theorem isMeasureStrictlyConsistent_map_image_iff {Y : Ω → α} (hY : Measurable Y)
    {𝒢 : Set (Measure Ω)} {Tm : Measure α → Set β} {s : β × α → ℝ} (hs : Measurable s) :
    IsMeasureStrictlyConsistent (Measure.map Y '' 𝒢) Tm s ↔
      IsMeasureStrictlyConsistent 𝒢 (fun P ↦ Tm (P.map Y)) (fun p ↦ s (p.1, Y p.2)) := by
  have hs_pull : Measurable (fun p : β × Ω ↦ s (p.1, Y p.2)) :=
    hs.comp (measurable_fst.prodMk (hY.comp measurable_snd))
  have hs_slice : ∀ x : β, Measurable (fun y : α ↦ s (x, y)) :=
    fun x ↦ hs.comp (measurable_const.prodMk measurable_id)
  have hint_eq : ∀ (P : Measure Ω) (x : β),
      Integrable (fun y ↦ s (x, y)) (P.map Y) ↔ Integrable (fun ω ↦ s (x, Y ω)) P :=
    fun P x ↦ integrable_map_measure (hs_slice x).aestronglyMeasurable hY.aemeasurable
  have hval_eq : ∀ (P : Measure Ω) (x : β),
      ∫ y, s (x, y) ∂(P.map Y) = ∫ ω, s (x, Y ω) ∂P :=
    fun P x ↦ integral_map hY.aemeasurable (hs_slice x).aestronglyMeasurable
  constructor
  · intro hm
    rcases isMeasureStrictlyConsistent_iff.1 hm with ⟨_, hm_body⟩
    refine isMeasureStrictlyConsistent_iff.2 ⟨hs_pull, fun P hP x ↦ ?_⟩
    rcases hm_body (P.map Y) ⟨P, hP, rfl⟩ x with ⟨hint, hle⟩
    refine ⟨(hint_eq P x).mp hint, fun t ht ↦ ?_⟩
    rcases hle t ht with ⟨h1, h2⟩
    rw [hval_eq P t, hval_eq P x] at h1 h2
    exact ⟨h1, h2⟩
  · intro hp
    rcases isMeasureStrictlyConsistent_iff.1 hp with ⟨_, hp_body⟩
    refine isMeasureStrictlyConsistent_iff.2 ⟨hs, ?_⟩
    rintro _ ⟨P, hP, rfl⟩ x
    rcases hp_body P hP x with ⟨hint, hle⟩
    refine ⟨(hint_eq P x).mpr hint, fun t ht ↦ ?_⟩
    rcases hle t ht with ⟨h1, h2⟩
    rw [hval_eq P t, hval_eq P x]
    exact ⟨h1, h2⟩

/-- Integrability of `g ∘ Y` for a random variable `Y` with density `f` relative to `μ` is
equivalent to `μ`-integrability of `y ↦ g y * f y`. -/
theorem integrable_comp_of_hasLaw_withDensity {P : Measure Ω} {μ : Measure α} {Y : Ω → α}
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hY : HasLaw Y (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) P)
    {g : α → ℝ} (hmeas : Measurable g) :
    Integrable (fun ω ↦ g (Y ω)) P ↔ Integrable (fun y ↦ g y * f y) μ := by
  have h1 : Integrable g (P.map Y) ↔ Integrable (g ∘ Y) P :=
    integrable_map_measure hmeas.aestronglyMeasurable hY.aemeasurable
  rw [hY.map_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas hf_nn] at h1
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using h1.symm

/-- Expectation formula for `g ∘ Y` when `Y` has density `f` relative to `μ`. -/
theorem integral_comp_eq_of_hasLaw_withDensity {P : Measure Ω} {μ : Measure α} {Y : Ω → α}
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hY : HasLaw Y (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) P)
    {g : α → ℝ} (hmeas : Measurable g) :
    ∫ ω, g (Y ω) ∂P = ∫ y, g y * f y ∂μ := by
  have h1 := hY.integral_comp hmeas.aestronglyMeasurable
  rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn] at h1
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using h1

/-- Compatibility of `meanMeasureSet` and `meanSet` along `volume.withDensity`. -/
@[simp]
theorem meanSet_eq_meanMeasureSet_withDensity {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) :
    meanMeasureSet (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) = meanSet f := by
  rw [meanMeasureSet_def, meanSet_def,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
  simp only [smul_eq_mul, mul_comm]

end LawBridge

/-! ### Section 2: Savage's Theorem & Bregman Pythagorean Expectation Decomposition -/

section SavageBregman

/-- Pointwise Bregman loss `y ↦ D_φ(y, x)` is integrable whenever `id` and `φ` are integrable
under a probability measure `P`. -/
theorem integrable_bregmanPointwiseLoss {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP_id : Integrable id P) (hP_φ : Integrable φ P) (x : ℝ) :
    Integrable (fun y ↦ bregmanPointwiseLoss φ y x) P := by
  simp_rw [bregmanPointwiseLoss_def]
  exact (hP_φ.sub (integrable_const (φ x))).sub
    ((hP_id.sub (integrable_const x)).const_mul (deriv φ x))

/-- Pythagorean expectation decomposition for the pointwise Bregman loss: the expected Bregman
loss of any forecast `x` splits orthogonally into the irreducible expected loss at the mean
plus the deterministic Bregman divergence `D_φ(𝔼[Y], x)`. -/
theorem bregmanPointwiseLoss_pythagoreanExpectation_decomp {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP_id : Integrable id P) (hP_φ : Integrable φ P) (x : ℝ) :
    ∫ y, bregmanPointwiseLoss φ y x ∂P =
      ∫ y, bregmanPointwiseLoss φ y (∫ u, u ∂P) ∂P +
        bregmanPointwiseLoss φ (∫ u, u ∂P) x := by
  set m : ℝ := ∫ u, u ∂P
  have h1 : Integrable (fun y ↦ bregmanPointwiseLoss φ y m) P :=
    integrable_bregmanPointwiseLoss hP_id hP_φ m
  have h2 : Integrable (fun _ : ℝ ↦ bregmanPointwiseLoss φ m x) P :=
    integrable_const _
  have h12 : Integrable (fun y ↦ bregmanPointwiseLoss φ y m + bregmanPointwiseLoss φ m x) P :=
    h1.add h2
  have h3 : Integrable (fun y : ℝ ↦ (y - m) * (deriv φ m - deriv φ x)) P :=
    (hP_id.sub (integrable_const m)).mul_const _
  have hpt : (fun y ↦ bregmanPointwiseLoss φ y x) =
      fun y ↦ (bregmanPointwiseLoss φ y m + bregmanPointwiseLoss φ m x) +
        (y - m) * (deriv φ m - deriv φ x) := by
    ext y
    exact bregmanPointwiseLoss_three_point φ y m x
  rw [hpt, integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
    one_smul, integral_mul_const,
    integral_sub (show Integrable (fun y : ℝ ↦ y) P from hP_id) (integrable_const m),
    integral_const, probReal_univ, one_smul]
  ring

/-- Random-variable form of the Bregman Pythagorean expectation decomposition. -/
theorem bregmanPointwiseLoss_pythagoreanExpectation_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → ℝ} {Y : Ω → ℝ}
    (hY : Integrable Y P) (hφY : Integrable (φ ∘ Y) P) (x : ℝ) :
    ∫ ω, bregmanPointwiseLoss φ (Y ω) x ∂P =
      ∫ ω, bregmanPointwiseLoss φ (Y ω) (∫ ω', Y ω' ∂P) ∂P +
        bregmanPointwiseLoss φ (∫ ω', Y ω' ∂P) x := by
  set m : ℝ := ∫ ω', Y ω' ∂P
  have h1 : Integrable (fun ω ↦ bregmanPointwiseLoss φ (Y ω) m) P := by
    simp_rw [bregmanPointwiseLoss_def]
    exact (hφY.sub (integrable_const (φ m))).sub
      ((hY.sub (integrable_const m)).const_mul (deriv φ m))
  have h2 : Integrable (fun _ : Ω ↦ bregmanPointwiseLoss φ m x) P :=
    integrable_const _
  have h12 : Integrable (fun ω ↦ bregmanPointwiseLoss φ (Y ω) m + bregmanPointwiseLoss φ m x) P :=
    h1.add h2
  have h3 : Integrable (fun ω : Ω ↦ (Y ω - m) * (deriv φ m - deriv φ x)) P :=
    (hY.sub (integrable_const m)).mul_const _
  have hpt : (fun ω ↦ bregmanPointwiseLoss φ (Y ω) x) =
      fun ω ↦ (bregmanPointwiseLoss φ (Y ω) m + bregmanPointwiseLoss φ m x) +
        (Y ω - m) * (deriv φ m - deriv φ x) := by
    ext ω
    exact bregmanPointwiseLoss_three_point φ (Y ω) m x
  rw [hpt, integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
    one_smul, integral_mul_const, integral_sub hY (integrable_const m),
    integral_const, probReal_univ, one_smul]
  ring

/-- The expected Bregman loss evaluated at the mean equals the Jensen gap
`𝔼[φ(Y)] - φ(𝔼[Y])`. -/
theorem bregmanPointwiseLoss_expectation_at_mean_eq_jensenGap {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP_id : Integrable id P) (hP_φ : Integrable φ P) :
    ∫ y, bregmanPointwiseLoss φ y (∫ u, u ∂P) ∂P = (∫ y, φ y ∂P) - φ (∫ u, u ∂P) := by
  set m : ℝ := ∫ u, u ∂P
  have hpt : (fun y ↦ bregmanPointwiseLoss φ y m) =
      fun y ↦ (φ y - φ m) - deriv φ m * (y - m) := by
    ext y
    exact bregmanPointwiseLoss_def φ y m
  have h1 : Integrable (fun y ↦ φ y - φ m) P := hP_φ.sub (integrable_const (φ m))
  have h2 : Integrable (fun y ↦ deriv φ m * (y - m)) P :=
    (hP_id.sub (integrable_const m)).const_mul (deriv φ m)
  rw [hpt, integral_sub h1 h2, integral_sub hP_φ (integrable_const (φ m)),
    integral_const_mul,
    integral_sub (show Integrable (fun y : ℝ ↦ y) P from hP_id) (integrable_const m),
    integral_const, integral_const, probReal_univ, one_smul, one_smul]
  ring

/-- Jensen's inequality derived directly from nonnegativity of the pointwise Bregman loss
at the mean. -/
theorem bregmanPointwiseLoss_jensen_ineq {s : Set ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP_id : Integrable id P) (hP_φ : Integrable φ P)
    (hφ : ConvexOn ℝ s φ) (hmean : (∫ u, u ∂P) ∈ s)
    (hdiff : DifferentiableAt ℝ φ (∫ u, u ∂P)) (hsupp : ∀ᵐ y ∂P, y ∈ s) :
    φ (∫ u, u ∂P) ≤ ∫ y, φ y ∂P := by
  have hae : 0 ≤ᵐ[P] fun y ↦ bregmanPointwiseLoss φ y (∫ u, u ∂P) :=
    hsupp.mono fun y hy ↦ bregmanPointwiseLoss_nonneg hφ hy hmean hdiff
  have hnonneg : 0 ≤ ∫ y, bregmanPointwiseLoss φ y (∫ u, u ∂P) ∂P :=
    integral_nonneg_of_ae hae
  rw [bregmanPointwiseLoss_expectation_at_mean_eq_jensenGap hP_id hP_φ] at hnonneg
  linarith

/-- Adding an affine function `u ↦ a * u + b` to the convex generator `φ` leaves the pointwise
Bregman loss unchanged at every point where `φ` is differentiable. -/
theorem bregmanPointwiseLoss_add_affine_eq {φ : ℝ → ℝ} (a b y x : ℝ)
    (hdiff : DifferentiableAt ℝ φ x) :
    bregmanPointwiseLoss (fun u ↦ φ u + (a * u + b)) y x = bregmanPointwiseLoss φ y x := by
  have hderiv : HasDerivAt (fun u ↦ φ u + (a * u + b)) (deriv φ x + a) x := by
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    exact hdiff.hasDerivAt.add hlin
  rw [bregmanPointwiseLoss_def, bregmanPointwiseLoss_def, hderiv.deriv]
  ring

/-- Scaling the generator `φ` by a constant `c` scales the pointwise Bregman loss by `c` at
every point where `φ` is differentiable. -/
theorem bregmanPointwiseLoss_const_mul_eq (c : ℝ) {φ : ℝ → ℝ} (y x : ℝ)
    (hdiff : DifferentiableAt ℝ φ x) :
    bregmanPointwiseLoss (fun u ↦ c * φ u) y x = c * bregmanPointwiseLoss φ y x := by
  have hderiv : HasDerivAt (fun u ↦ c * φ u) (c * deriv φ x) x :=
    hdiff.hasDerivAt.const_mul c
  rw [bregmanPointwiseLoss_def, bregmanPointwiseLoss_def, hderiv.deriv]
  ring

/-- Joint Borel measurability of the Bregman scoring function `(x, y) ↦ D_φ(y, x)` for any
globally convex differentiable generator `φ : ℝ → ℝ`, via monotonicity of `deriv φ`. -/
theorem measurable_bregmanPointwiseLoss_of_convexOn_differentiable {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    Measurable (fun p : ℝ × ℝ ↦ bregmanPointwiseLoss φ p.2 p.1) := by
  have hφ_meas : Measurable φ := hdiff.continuous.measurable
  have hmono : Monotone (deriv φ) := by
    intro a b hab
    exact hφ.monotoneOn_deriv (fun x _ ↦ hdiff x) trivial trivial hab
  have hd_meas : Measurable (deriv φ) := hmono.measurable
  have hfun : (fun p : ℝ × ℝ ↦ bregmanPointwiseLoss φ p.2 p.1) =
      fun p : ℝ × ℝ ↦ φ p.2 - φ p.1 - deriv φ p.1 * (p.2 - p.1) := by
    ext p
    exact bregmanPointwiseLoss_def φ p.2 p.1
  rw [hfun]
  exact ((hφ_meas.comp measurable_snd).sub (hφ_meas.comp measurable_fst)).sub
    ((hd_meas.comp measurable_fst).mul (measurable_snd.sub measurable_fst))

/-- Domain-restricted expected-score inequality for a convex generator `φ` on `s : Set ℝ`:
whenever `𝔼[Y] ∈ s`, `x ∈ s`, and `φ` is differentiable at `x`, forecasting the mean minimizes
the expected Bregman loss. -/
theorem bregmanPointwiseLoss_expectedScore_le_on {s : Set ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP_id : Integrable id P) (hP_φ : Integrable φ P)
    (hφ : ConvexOn ℝ s φ) (hmean : (∫ u, u ∂P) ∈ s) {x : ℝ} (hx : x ∈ s)
    (hdiff : DifferentiableAt ℝ φ x) :
    ∫ y, bregmanPointwiseLoss φ y (∫ u, u ∂P) ∂P ≤ ∫ y, bregmanPointwiseLoss φ y x ∂P := by
  rw [bregmanPointwiseLoss_pythagoreanExpectation_decomp hP_id hP_φ x]
  linarith [bregmanPointwiseLoss_nonneg hφ hmean hx hdiff]

/-- Domain-restricted strict expected-score inequality for a strictly convex generator `φ` on
`s : Set ℝ`: every forecast `x ∈ s` distinct from `𝔼[Y] ∈ s` incurs strictly larger expected
Bregman loss. -/
theorem bregmanPointwiseLoss_expectedScore_lt_on {s : Set ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP_id : Integrable id P) (hP_φ : Integrable φ P)
    (hφ : StrictConvexOn ℝ s φ) (hmean : (∫ u, u ∂P) ∈ s) {x : ℝ} (hx : x ∈ s)
    (hx_ne : x ≠ ∫ u, u ∂P) (hdiff : DifferentiableAt ℝ φ x) :
    ∫ y, bregmanPointwiseLoss φ y (∫ u, u ∂P) ∂P < ∫ y, bregmanPointwiseLoss φ y x ∂P := by
  rw [bregmanPointwiseLoss_pythagoreanExpectation_decomp hP_id hP_φ x]
  linarith [bregmanPointwiseLoss_pos_of_ne hφ hmean hx hx_ne.symm hdiff]

/-- **Savage's consistency theorem (convex case)**: every pointwise Bregman loss generated by a
convex differentiable function `φ : ℝ → ℝ` is measure-consistent for the mean functional on all
probability measures with finite first moment and `φ`-moment. -/
theorem bregmanPointwiseLoss_consistent_mean {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    IsMeasureConsistent
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧ Integrable φ P}
      meanMeasureSet (fun p ↦ bregmanPointwiseLoss φ p.2 p.1) := by
  refine isMeasureConsistent_iff.2
    ⟨measurable_bregmanPointwiseLoss_of_convexOn_differentiable hφ hdiff, ?_⟩
  rintro P ⟨hP_prob, hP_id, hP_φ⟩ x
  have : IsProbabilityMeasure P := hP_prob
  refine ⟨integrable_bregmanPointwiseLoss hP_id hP_φ x, fun t ht ↦ ?_⟩
  rw [mem_meanMeasureSet_iff] at ht
  subst ht
  exact bregmanPointwiseLoss_expectedScore_le_on hP_id hP_φ hφ trivial trivial (hdiff x)

/-- **Savage's strict consistency theorem (strictly convex case)**: every pointwise Bregman loss
generated by a strictly convex differentiable function `φ : ℝ → ℝ` is strictly measure-consistent
for the mean functional on `{P | IsProbabilityMeasure P ∧ Integrable id P ∧ Integrable φ P}`. -/
theorem bregmanPointwiseLoss_strictlyConsistent_mean {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    IsMeasureStrictlyConsistent
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧ Integrable φ P}
      meanMeasureSet (fun p ↦ bregmanPointwiseLoss φ p.2 p.1) := by
  refine isMeasureStrictlyConsistent_iff.2
    ⟨measurable_bregmanPointwiseLoss_of_convexOn_differentiable hφ.convexOn hdiff, ?_⟩
  rintro P ⟨hP_prob, hP_id, hP_φ⟩ x
  have : IsProbabilityMeasure P := hP_prob
  refine ⟨integrable_bregmanPointwiseLoss hP_id hP_φ x, fun t ht ↦ ?_⟩
  rw [mem_meanMeasureSet_iff] at ht
  subst ht
  refine ⟨bregmanPointwiseLoss_expectedScore_le_on hP_id hP_φ hφ.convexOn trivial trivial (hdiff x),
    fun heq ↦ ?_⟩
  by_contra hx
  rw [mem_meanMeasureSet_iff] at hx
  have hlt :=
    bregmanPointwiseLoss_expectedScore_lt_on hP_id hP_φ hφ trivial trivial hx (hdiff x)
  exact hlt.ne heq.symm

/-- **Density-level Savage strict consistency theorem**: transferred from
`bregmanPointwiseLoss_strictlyConsistent_mean` via
`isStrictlyConsistent_iff_isMeasureStrictlyConsistent` and
`meanSet_eq_meanMeasureSet_withDensity`. -/
theorem bregmanPointwiseLoss_strictlyConsistent_meanSet {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    IsStrictlyConsistent (volume : Measure ℝ)
      {f : ℝ → ℝ | IsProbDensity volume f ∧
        Integrable (fun y ↦ y * f y) volume ∧ Integrable (fun y ↦ φ y * f y) volume}
      meanSet (fun p ↦ bregmanPointwiseLoss φ p.2 p.1) := by
  let F' : Set (ℝ → ℝ) :=
    {f : ℝ → ℝ | IsProbDensity volume f ∧
      Integrable (fun y ↦ y * f y) volume ∧ Integrable (fun y ↦ φ y * f y) volume}
  have hF'_meas : ∀ f ∈ F', AEMeasurable f volume := fun _ hf ↦ hf.1.aemeasurable
  have hF'_nn : ∀ f ∈ F', 0 ≤ᵐ[volume] f := fun _ hf ↦ hf.1.ae_nonneg
  have hcompat : ∀ f ∈ F',
      meanMeasureSet (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) = meanSet f :=
    fun f hf ↦ meanSet_eq_meanMeasureSet_withDensity (hF'_meas f hf) (hF'_nn f hf)
  rw [isStrictlyConsistent_iff_isMeasureStrictlyConsistent hF'_meas hF'_nn hcompat]
  refine (bregmanPointwiseLoss_strictlyConsistent_mean hφ hdiff).mono ?_
  rintro _ ⟨f, ⟨hf_prob, hf_m1, hf_φ⟩, rfl⟩
  refine ⟨hf_prob.isProbabilityMeasure_withDensity, ?_, ?_⟩
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      hf_prob.aemeasurable hf_prob.ae_nonneg]
    simpa only [id_eq, smul_eq_mul, mul_comm] using hf_m1
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      hf_prob.aemeasurable hf_prob.ae_nonneg]
    simpa only [smul_eq_mul, mul_comm] using hf_φ

/-- Elicitability of `meanMeasureSet` on `{P | IsProbabilityMeasure P ∧ Integrable id P ∧
Integrable φ P}` witnessed by any strictly convex differentiable Bregman generator `φ`. -/
theorem bregmanPointwiseLoss_mean_elicitable {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    IsMeasureElicitable
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P ∧ Integrable φ P}
      meanMeasureSet :=
  isMeasureElicitable_iff.2
    ⟨fun p ↦ bregmanPointwiseLoss φ p.2 p.1,
      bregmanPointwiseLoss_strictlyConsistent_mean hφ hdiff⟩

/-- First-order forecast derivative of the pointwise Bregman loss:
`∂/∂x D_φ(y, x) = φ''(x) · (x - y)`. -/
theorem hasDerivAt_bregmanPointwiseLoss_forecast {φ : ℝ → ℝ} {y x : ℝ}
    (hdiff₁ : DifferentiableAt ℝ φ x) (hdiff₂ : DifferentiableAt ℝ (deriv φ) x) :
    HasDerivAt (fun u ↦ bregmanPointwiseLoss φ y u) (deriv (deriv φ) x * (x - y)) x := by
  have hfun : (fun u ↦ bregmanPointwiseLoss φ y u) =
      fun u ↦ φ y - φ u - deriv φ u * (y - u) := by
    ext u
    exact bregmanPointwiseLoss_def φ y u
  rw [hfun]
  have hsub : HasDerivAt (fun u : ℝ ↦ y - u) (-1) x := (hasDerivAt_id x).const_sub y
  have hprod : HasDerivAt (fun u ↦ deriv φ u * (y - u))
      (deriv (deriv φ) x * (y - x) + deriv φ x * (-1)) x :=
    hdiff₂.hasDerivAt.mul hsub
  have hall : HasDerivAt (fun u ↦ φ y - φ u - deriv φ u * (y - u))
      (0 - deriv φ x - (deriv (deriv φ) x * (y - x) + deriv φ x * (-1))) x :=
    ((hasDerivAt_const x (φ y)).sub hdiff₁.hasDerivAt).sub hprod
  convert hall using 1
  ring

/-- The Bregman first-order forecast derivative `v (x, y) := ∂/∂x D_φ(y, x) = φ''(x) · (x - y)`
strictly identifies `meanMeasureSet` on all probability measures with finite first moment whenever
`φ` is twice differentiable with strictly positive second derivative everywhere. -/
theorem bregmanDerivIdentFun_isMeasureStrictlyIdentifiable_mean {φ : ℝ → ℝ}
    (hdiff₁ : Differentiable ℝ φ) (hdiff₂ : Differentiable ℝ (deriv φ))
    (hpos : ∀ x, 0 < deriv (deriv φ) x) :
    IsMeasureStrictlyIdentifiable
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P}
      meanMeasureSet (fun p ↦ deriv (fun u ↦ bregmanPointwiseLoss φ p.2 u) p.1) := by
  have hv_eq : (fun p : ℝ × ℝ ↦ deriv (fun u ↦ bregmanPointwiseLoss φ p.2 u) p.1) =
      fun p : ℝ × ℝ ↦ deriv (deriv φ) p.1 * (p.1 - p.2) := by
    ext p
    exact (hasDerivAt_bregmanPointwiseLoss_forecast (hdiff₁ p.1) (hdiff₂ p.1)).deriv
  rw [hv_eq]
  have hd2_meas : Measurable (deriv (deriv φ)) := measurable_deriv (deriv φ)
  refine isMeasureStrictlyIdentifiable_iff.2
    ⟨(hd2_meas.comp measurable_fst).mul (measurable_fst.sub measurable_snd), ?_⟩
  rintro P ⟨hP_prob, hP_id⟩ x
  have : IsProbabilityMeasure P := hP_prob
  have hint : Integrable (fun y : ℝ ↦ deriv (deriv φ) x * (x - y)) P :=
    ((integrable_const x).sub hP_id).const_mul (deriv (deriv φ) x)
  refine ⟨hint, ?_⟩
  dsimp only
  rw [integral_const_mul,
    integral_sub (integrable_const x) (show Integrable (fun y : ℝ ↦ y) P from hP_id),
    integral_const, probReal_univ, one_smul, mul_eq_zero]
  simp only [(hpos x).ne', false_or, sub_eq_zero, mem_meanMeasureSet_iff]

end SavageBregman

/-! ### Section 3: Concrete Benchmarks and Sharpness Witnesses -/

section Benchmarks

private lemma hasDerivAt_sqrtQuad (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) (z / √(1 + z ^ 2)) z := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add (1 : ℝ)
  have hcomp : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2))
      (1 / (2 * √(1 + z ^ 2)) * (2 * z)) z :=
    (Real.hasDerivAt_sqrt hpos.ne').comp z hinner
  convert hcomp using 1
  have hsq_ne : √(1 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq_ne]

private lemma deriv_sqrtQuad (z : ℝ) :
    deriv (fun u : ℝ ↦ √(1 + u ^ 2)) z = z / √(1 + z ^ 2) :=
  (hasDerivAt_sqrtQuad z).deriv

private lemma hasDerivAt_deriv_sqrtQuad (z : ℝ) :
    HasDerivAt (deriv (fun u : ℝ ↦ √(1 + u ^ 2))) (1 / (√(1 + z ^ 2)) ^ 3) z := by
  have hfun : deriv (fun u : ℝ ↦ √(1 + u ^ 2)) = fun u ↦ u / √(1 + u ^ 2) := by
    ext u
    exact deriv_sqrtQuad u
  rw [hfun]
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + z ^ 2) := Real.sqrt_pos.mpr hpos
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / √(1 + u ^ 2))
      ((1 * √(1 + z ^ 2) - z * (z / √(1 + z ^ 2))) / √(1 + z ^ 2) ^ 2) z :=
    (hasDerivAt_id z).div (hasDerivAt_sqrtQuad z) hsqrt_pos.ne'
  convert hdiv using 1
  have hsq : √(1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsqrt_pos.ne']
  nlinarith [hsq]

private lemma strictConvexOn_sqrtQuad :
    StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ √(1 + z ^ 2)) := by
  have hdiff : Differentiable ℝ (fun z : ℝ ↦ √(1 + z ^ 2)) :=
    fun z ↦ (hasDerivAt_sqrtQuad z).differentiableAt
  refine strictConvexOn_of_deriv2_pos convex_univ hdiff.continuous.continuousOn ?_
  intro z _
  change 0 < deriv (deriv (fun u : ℝ ↦ √(1 + u ^ 2))) z
  rw [(hasDerivAt_deriv_sqrtQuad z).deriv]
  positivity

private lemma integrable_id_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable id (gaussianReal μ v) := by
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def]
  have hprob := gaussianPDFReal_isProbDensity (μ := μ) hv
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hprob.aemeasurable hprob.ae_nonneg]
  simpa only [id_eq, smul_eq_mul, mul_comm] using gaussianPDFReal_integrable_mul μ hv

private lemma integrable_sq_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal μ v) := by
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def]
  have hprob := gaussianPDFReal_isProbDensity (μ := μ) hv
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hprob.aemeasurable hprob.ae_nonneg]
  simpa only [smul_eq_mul, mul_comm] using gaussianPDFReal_integrable_sq_mul μ hv

/-- **First-moment Savage benchmark**: the hyperbolic generator `φ(z) := √(1 + z ^ 2)` has linear
growth `|φ(z)| ≤ 1 + |z|`, so its pointwise Bregman loss is strictly measure-consistent for
`meanMeasureSet` on the full finite-first-moment class `{P | IsProbabilityMeasure P ∧
Integrable id P}` without any second-moment assumption. -/
theorem bregmanPointwiseLoss_sqrtQuad_strictlyConsistent_mean :
    IsMeasureStrictlyConsistent
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable id P}
      meanMeasureSet (fun p ↦ bregmanPointwiseLoss (fun z ↦ √(1 + z ^ 2)) p.2 p.1) := by
  have hdiff : Differentiable ℝ (fun z : ℝ ↦ √(1 + z ^ 2)) :=
    fun z ↦ (hasDerivAt_sqrtQuad z).differentiableAt
  refine (bregmanPointwiseLoss_strictlyConsistent_mean strictConvexOn_sqrtQuad hdiff).mono ?_
  rintro P ⟨hP_prob, hP_id⟩
  have : IsProbabilityMeasure P := hP_prob
  refine ⟨hP_prob, hP_id, ?_⟩
  have hdom : Integrable (fun z : ℝ ↦ 1 + |z|) P := (integrable_const 1).add hP_id.abs
  refine hdom.mono' hdiff.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have habs : |z| ^ 2 = z ^ 2 := sq_abs z
  nlinarith [abs_nonneg z, habs]

/-- **Sharpness witness (convexity without strict convexity)**: the linear generator `φ = id`
yields a consistent but NOT strictly consistent Bregman scoring function for `meanMeasureSet`
on `{P | IsProbabilityMeasure P ∧ Integrable id P}`, witnessed on `gaussianReal 0 1`. -/
theorem bregmanPointwiseLoss_id_consistent_not_strict_mean :
    let ℱ₁ : Set (Measure ℝ) := {P | IsProbabilityMeasure P ∧ Integrable id P}
    IsMeasureConsistent ℱ₁ meanMeasureSet (fun p ↦ bregmanPointwiseLoss id p.2 p.1) ∧
      ¬ IsMeasureStrictlyConsistent ℱ₁ meanMeasureSet
        (fun p ↦ bregmanPointwiseLoss id p.2 p.1) := by
  intro ℱ₁
  have hcons : IsMeasureConsistent ℱ₁ meanMeasureSet
      (fun p ↦ bregmanPointwiseLoss id p.2 p.1) := by
    have hbase := bregmanPointwiseLoss_consistent_mean (convexOn_id convex_univ) differentiable_id
    rcases isMeasureConsistent_iff.1 hbase with ⟨hmeas, hbody⟩
    refine isMeasureConsistent_iff.2 ⟨hmeas, fun P hP x ↦ ?_⟩
    exact hbody P ⟨hP.1, hP.2, hP.2⟩ x
  refine ⟨hcons, fun hstrict ↦ ?_⟩
  have hG_mem : gaussianReal 0 1 ∈ ℱ₁ :=
    ⟨inferInstance, integrable_id_gaussianReal 0 one_ne_zero⟩
  have h0 : (0 : ℝ) ∈ meanMeasureSet (gaussianReal 0 1) := by
    rw [mem_meanMeasureSet_iff, integral_id_gaussianReal]
  have h1 : (1 : ℝ) ∉ meanMeasureSet (gaussianReal 0 1) := by
    rw [mem_meanMeasureSet_iff, integral_id_gaussianReal]
    norm_num
  have hlt := hstrict.expectedScore_lt hG_mem h0 h1
  have hzero : ∀ y x : ℝ, bregmanPointwiseLoss id y x = 0 := fun y x ↦ by
    rw [bregmanPointwiseLoss_def, deriv_id]
    simp
  simp only [hzero, integral_zero, lt_self_iff_false] at hlt

/-- **Sharpness witness (non-convex generator)**: the concave generator `φ(u) := -(u ^ 2)` fails
measure-consistency for `meanMeasureSet` on `{P | IsProbabilityMeasure P ∧ Integrable (· ^ 2) P}`,
witnessed on `gaussianReal 0 1`. -/
theorem bregmanPointwiseLoss_negSq_not_consistent_mean :
    let ℱ₂ : Set (Measure ℝ) :=
      {P | IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P}
    ¬ IsMeasureConsistent ℱ₂ meanMeasureSet
      (fun p ↦ bregmanPointwiseLoss (fun u ↦ -(u ^ 2)) p.2 p.1) := by
  intro ℱ₂ hcons
  have hG_prob : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have hG_id : Integrable id (gaussianReal 0 1) := integrable_id_gaussianReal 0 one_ne_zero
  have hG_sq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
    integrable_sq_gaussianReal 0 one_ne_zero
  have hG_mem : gaussianReal 0 1 ∈ ℱ₂ := ⟨hG_prob, hG_sq⟩
  have h0 : (0 : ℝ) ∈ meanMeasureSet (gaussianReal 0 1) := by
    rw [mem_meanMeasureSet_iff, integral_id_gaussianReal]
  have hle := ((isMeasureConsistent_iff.1 hcons).2 (gaussianReal 0 1) hG_mem 1).2 0 h0
  have hneg : ∀ y x : ℝ, bregmanPointwiseLoss (fun u ↦ -(u ^ 2)) y x = -(y - x) ^ 2 := by
    intro y x
    have hfun : (fun u : ℝ ↦ -(u ^ 2)) = fun u ↦ (-1 : ℝ) * u ^ 2 := by
      ext u; ring
    rw [hfun, bregmanPointwiseLoss_const_mul_eq (-1) y x (differentiableAt_pow 2),
      bregmanPointwiseLoss_sq_eq]
    ring
  have hdecomp :=
    bregmanPointwiseLoss_pythagoreanExpectation_decomp (φ := fun u : ℝ ↦ -(u ^ 2))
      hG_id hG_sq.neg 1
  rw [integral_id_gaussianReal] at hdecomp
  rw [hdecomp, hneg 0 1] at hle
  norm_num at hle

/-- **Concrete Gaussian density/law & Savage Pythagorean witness**: for `N(3, 2)`,
`gaussianPDFReal 3 2` is a probability density whose induced `withDensity` measure equals
`gaussianReal 3 2`, both `meanSet` and `meanMeasureSet` equal `{3}`, and for any
`gaussianReal 3 2`-integrable generator `φ`, the expected Bregman loss at forecast `x = 1`
exceeds the expected loss at `3` by exactly `D_φ(3, 1)`. -/
private theorem savage_withDensity_gaussian_witness {φ : ℝ → ℝ}
    (hφ_int : Integrable φ (gaussianReal 3 2)) :
    IsProbDensity volume (gaussianPDFReal 3 2) ∧
      gaussianReal 3 2 =
        volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 3 2 y)) ∧
      meanSet (gaussianPDFReal 3 2) = {3} ∧
      meanMeasureSet (gaussianReal 3 2) = {3} ∧
      ∫ y, bregmanPointwiseLoss φ y 1 ∂gaussianReal 3 2 =
        ∫ y, bregmanPointwiseLoss φ y 3 ∂gaussianReal 3 2 +
          bregmanPointwiseLoss φ 3 1 := by
  have hv : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hprob : IsProbDensity volume (gaussianPDFReal 3 2) := gaussianPDFReal_isProbDensity hv
  have hlaw : gaussianReal 3 2 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 3 2 y)) := by
    rw [gaussianReal_of_var_ne_zero 3 hv, gaussianPDF_def]
  have hmean_dens : meanSet (gaussianPDFReal 3 2) = {3} := gaussianPDFReal_meanSet 3 hv
  have hmean_meas : meanMeasureSet (gaussianReal 3 2) = {3} := by
    rw [hlaw, meanSet_eq_meanMeasureSet_withDensity hprob.aemeasurable hprob.ae_nonneg, hmean_dens]
  have hgap :=
    bregmanPointwiseLoss_pythagoreanExpectation_decomp
      (integrable_id_gaussianReal 3 hv) hφ_int 1
  rw [integral_id_gaussianReal] at hgap
  exact ⟨hprob, hlaw, hmean_dens, hmean_meas, hgap⟩

end Benchmarks

end PaperLib.Statistics.DecisionTheory
