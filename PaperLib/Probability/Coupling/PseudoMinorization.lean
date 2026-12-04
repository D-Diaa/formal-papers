module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.MaximalCoupling
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Pairwise Pseudo-Minorization, Split-Chain Coupling, and Stationary Measures

Extends `PaperLib.Probability.Coupling.DoeblinMinorization` and
`PaperLib.Probability.Coupling.MaximalCoupling` with:

1. **Probability-scale total variation bridge**: eventwise supremum and coupling inequalities for
   `MeasureTheory.tvDist μ ν / 2`, plus subadditivity, left-additive cancellation, and positive
   homogeneity of `etvDist` and `tvDist`.
2. **Doeblin residual measures and split-chain couplings**: `doeblinResidualMeasure`,
   `splitCouplingMeasure`, `Kernel.doeblinResidualKernel`, and `Kernel.splitCouplingKernel` with
   geometric decay of off-diagonal mass.
3. **Roberts–Rosenthal pairwise pseudo-minorization and Banach–Cauchy stationarity**:
   `IsSmallSetPseudoMinorized`, `IsPseudoMinorized`, Dobrushin contraction without measurable
   diagonal, multi-step (`κ ^ n₀`) geometric mixing, and Banach–Cauchy existence and uniqueness of
   stationary probability measures on arbitrary nonempty measurable spaces.
4. **Finite-state matrix minorization formulas**: column-infimum Doeblin and row-overlap
   pseudo-minorization constants and distributions bridged to `Matrix.rowStochastic.toKernel`.

## Main declarations

* `ProbabilityTheory.abs_measureReal_sub_le_tvDist_div_two`,
  `ProbabilityTheory.tvDist_div_two_le_iff`, `ProbabilityTheory.tvDist_div_two_eq_iSup_abs`,
  `ProbabilityTheory.tvDist_div_two_le_measureReal_compl_diagonal`,
  `ProbabilityTheory.tvDist_div_two_le_measureReal_ne_of_hasLaw`, `ProbabilityTheory.tvDist_add_le`,
  `ProbabilityTheory.tvDist_add_left_cancel`, `ProbabilityTheory.tvDist_smul`.
* `ProbabilityTheory.doeblinResidualMeasure`, `ProbabilityTheory.splitCouplingMeasure`,
  `ProbabilityTheory.Kernel.doeblinResidualKernel`,
  `ProbabilityTheory.Kernel.splitCouplingKernel`.
* `ProbabilityTheory.IsSmallSetPseudoMinorized`, `ProbabilityTheory.IsPseudoMinorized`,
  `ProbabilityTheory.IsPseudoMinorized.dobrushinCoeff_le`,
  `ProbabilityTheory.IsPseudoMinorized.tvDist_pow_comp_le_mul_of_pow`,
  `ProbabilityTheory.IsPseudoMinorized.tvDist_div_two_pow_comp_invariant_le_of_pow`,
  `ProbabilityTheory.IsPseudoMinorized.existsUnique_invariant_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.existsUnique_invariant_pow`.
* `Matrix.colInf`, `Matrix.doeblinColSum`, `Matrix.doeblinColDist`, `Matrix.rowOverlap`,
  `Matrix.pseudoMinorizationConst`, `Matrix.pseudoMinorizationDist`,
  `Matrix.rowStochastic.isDoeblinMinorized_toKernel_pow_doeblinColSum`,
  `Matrix.rowStochastic.isPseudoMinorized_toKernel_pow_pseudoMinorizationConst`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Probability-Scale Total Variation Bridge and Algebraic Properties -/

section ProbabilityScaleTV

variable {E : Type*} [MeasurableSpace E]

private lemma measureReal_sub_le_tvDist_div_two {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {A : Set E} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  by_cases hle : ν A ≤ μ A
  · have hsub : 2 * (μ A - ν A) ≤ etvDist μ ν := by
      rw [etvDist_eq_two_mul_iSup_sub h]; gcongr; exact le_iSup₂_of_le A hA le_rfl
    have htr := ENNReal.toReal_mono (etvDist_ne_top μ ν) hsub
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_sub_of_le hle (measure_ne_top μ A), ← measureReal_def, ← measureReal_def,
      ← tvDist] at htr
    linarith
  · have hreal : μ.real A ≤ ν.real A := ENNReal.toReal_mono (measure_ne_top ν A) (le_of_not_ge hle)
    linarith [tvDist_nonneg (μ := μ) (ν := ν)]

/-- For finite equal-mass measures `μ, ν`, `|μ.real A - ν.real A| ≤ tvDist μ ν / 2` for measurable
`A`. -/
theorem abs_measureReal_sub_le_tvDist_div_two {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {A : Set E} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  refine abs_sub_le_iff.mpr ⟨measureReal_sub_le_tvDist_div_two h hA, ?_⟩
  simpa only [tvDist_comm ν μ] using measureReal_sub_le_tvDist_div_two h.symm hA

/-- For finite equal-mass measures `μ, ν` and `0 ≤ c`, `tvDist μ ν / 2 ≤ c` iff
`|μ.real A - ν.real A| ≤ c` for all measurable `A`. -/
theorem tvDist_div_two_le_iff {μ ν : Measure E} [IsFiniteMeasure μ] (h : μ univ = ν univ)
    {c : ℝ} (hc : 0 ≤ c) :
    tvDist μ ν / 2 ≤ c ↔ ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  refine ⟨fun htv A hA ↦ (abs_measureReal_sub_le_tvDist_div_two h hA).trans htv, fun hall ↦ ?_⟩
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    refine (etvDist_le_two_mul_iff h).mpr fun A hA ↦ ?_
    have hof := ENNReal.ofReal_le_ofReal (show μ.real A ≤ ν.real A + c by
      linarith [(abs_sub_le_iff.mp (hall A hA)).1])
    rwa [ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal, ofReal_measureReal] at hof
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc, ← tvDist] at htr
  linarith

/-- For finite equal-mass measures `μ, ν`, `tvDist μ ν / 2` equals the supremum of
`|μ.real A - ν.real A|` over measurable events `A`. -/
theorem tvDist_div_two_eq_iSup_abs {μ ν : Measure E} [IsFiniteMeasure μ] (h : μ univ = ν univ) :
    tvDist μ ν / 2 = ⨆ (A : Set E) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
  have hbdd : BddAbove (range fun A : Set E ↦ ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) := by
    refine ⟨tvDist μ ν / 2, ?_⟩
    rintro _ ⟨A, rfl⟩
    by_cases hA : MeasurableSet A
    · simpa [hA] using abs_measureReal_sub_le_tvDist_div_two h hA
    · simpa [hA] using div_nonneg (tvDist_nonneg (μ := μ) (ν := ν)) zero_le_two
  have hnonneg : 0 ≤ ⨆ (A : Set E) (_ : MeasurableSet A), |μ.real A - ν.real A| :=
    (by simp : (0 : ℝ) = ⨆ (_ : MeasurableSet (∅ : Set E)), |μ.real ∅ - ν.real ∅|).le.trans
      (le_ciSup hbdd ∅)
  refine le_antisymm ((tvDist_div_two_le_iff h hnonneg).mpr fun A hA ↦
      (by simp [hA] : |μ.real A - ν.real A| = _).le.trans (le_ciSup hbdd A))
    (ciSup_le fun A ↦ by
      by_cases hA : MeasurableSet A
      · simpa [hA] using abs_measureReal_sub_le_tvDist_div_two h hA
      · simpa [hA] using div_nonneg (tvDist_nonneg (μ := μ) (ν := ν)) zero_le_two)

/-- Probability-scale coupling inequality: `tvDist μ ν / 2 ≤ π.real (Set.diagonal E)ᶜ`. -/
theorem tvDist_div_two_le_measureReal_compl_diagonal {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) : tvDist μ ν / 2 ≤ π.real (diagonal E)ᶜ := by
  linarith [tvDist_le_two_mul_measureReal_compl_diagonal hπ]

/-- Probability-scale random-variable coupling inequality for laws under a finite measure `P`. -/
theorem tvDist_div_two_le_measureReal_ne_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableEq E] {P : Measure Ω} [IsFiniteMeasure P] {ξ η : Ω → E} {μ ν : Measure E}
    (hξ : HasLaw ξ μ P) (hη : HasLaw η ν P) : tvDist μ ν / 2 ≤ P.real {ω | ξ ω ≠ η ω} := by
  linarith [tvDist_le_two_mul_measureReal_ne_of_hasLaw hξ hη]

/-- Subadditivity of `etvDist` under pairwise addition of finite measures. -/
theorem etvDist_add_le (μ₁ μ₂ ν₁ ν₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    etvDist (μ₁ + μ₂) (ν₁ + ν₂) ≤ etvDist μ₁ ν₁ + etvDist μ₂ ν₂ := by
  simp only [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist, Measure.toSignedMeasure_add]
  have hsub :
      (μ₁.toSignedMeasure + μ₂.toSignedMeasure) - (ν₁.toSignedMeasure + ν₂.toSignedMeasure) =
        (μ₁.toSignedMeasure - ν₁.toSignedMeasure) + (μ₂.toSignedMeasure - ν₂.toSignedMeasure) := by
    abel
  rw [hsub]; exact VectorMeasure.variation_add_le univ

/-- Subadditivity of `tvDist` under pairwise addition of finite measures. -/
theorem tvDist_add_le (μ₁ μ₂ ν₁ ν₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    tvDist (μ₁ + μ₂) (ν₁ + ν₂) ≤ tvDist μ₁ ν₁ + tvDist μ₂ ν₂ := by
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨etvDist_ne_top μ₁ ν₁, etvDist_ne_top μ₂ ν₂⟩)
    (etvDist_add_le μ₁ μ₂ ν₁ ν₂)
  rwa [ENNReal.toReal_add (etvDist_ne_top μ₁ ν₁) (etvDist_ne_top μ₂ ν₂), ← tvDist, ← tvDist,
    ← tvDist] at hle

/-- Left-additive cancellation of `etvDist` for finite measures. -/
@[simp] theorem etvDist_add_left_cancel (ξ μ ν : Measure E) [IsFiniteMeasure ξ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : etvDist (ξ + μ) (ξ + ν) = etvDist μ ν := by
  simp only [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist, Measure.toSignedMeasure_add,
    add_sub_add_left_eq_sub]

/-- Left-additive cancellation of `tvDist` for finite measures. -/
@[simp] theorem tvDist_add_left_cancel (ξ μ ν : Measure E) [IsFiniteMeasure ξ] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : tvDist (ξ + μ) (ξ + ν) = tvDist μ ν := by
  simp only [tvDist, etvDist_add_left_cancel]

/-- Positive homogeneity of `etvDist` under finite scalar multiplication `c ≠ ∞`. -/
theorem etvDist_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : etvDist (c • μ) (c • ν) = c * etvDist μ ν := by
  lift c to ℝ≥0 using hc
  have h1 : (c : ℝ≥0∞) • μ = c • μ := rfl
  have h2 : (c : ℝ≥0∞) • ν = c • ν := rfl
  rw [h1, h2, etvDist_eq_etvDist_toSignedMeasure, etvDist_eq_etvDist_toSignedMeasure,
    VectorMeasure.etvDist, VectorMeasure.etvDist, Measure.toSignedMeasure_smul,
    Measure.toSignedMeasure_smul, ← smul_sub]
  have hsmul : c • (μ.toSignedMeasure - ν.toSignedMeasure) =
      (c : ℝ) • (μ.toSignedMeasure - ν.toSignedMeasure) := rfl
  rw [hsmul, VectorMeasure.variation_smul, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
    Real.nnNorm_of_nonneg c.coe_nonneg]
  rfl

/-- Positive homogeneity of `tvDist` under finite scalar multiplication `c ≠ ∞`. -/
theorem tvDist_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : tvDist (c • μ) (c • ν) = c.toReal * tvDist μ ν := by
  rw [tvDist, etvDist_smul hc μ ν, ENNReal.toReal_mul, ← tvDist]

end ProbabilityScaleTV

/-! ### Doeblin Residual Measures and Pairwise Split-Chain Coupling -/

section DoeblinResidualAndSplitCoupling

variable {E : Type*} [MeasurableSpace E]

/-- **Doeblin residual measure**: `(ENNReal.ofReal (1 - ε))⁻¹ • (μ - ENNReal.ofReal ε • ν)`. -/
def doeblinResidualMeasure (μ ν : Measure E) (ε : ℝ) : Measure E :=
  (ENNReal.ofReal (1 - ε))⁻¹ • (μ - ENNReal.ofReal ε • ν)

/-- Definitional unfolding of `doeblinResidualMeasure`. -/
theorem doeblinResidualMeasure_def (μ ν : Measure E) (ε : ℝ) :
    doeblinResidualMeasure μ ν ε =
      (ENNReal.ofReal (1 - ε))⁻¹ • (μ - ENNReal.ofReal ε • ν) := by rfl

@[simp, grind =]
theorem doeblinResidualMeasure_apply (μ ν : Measure E) (ε : ℝ) (A : Set E) :
    doeblinResidualMeasure μ ν ε A =
      (ENNReal.ofReal (1 - ε))⁻¹ * (μ - ENNReal.ofReal ε • ν) A := by
  simp [doeblinResidualMeasure]

/-- Setwise evaluation of `doeblinResidualMeasure` under `ENNReal.ofReal ε • ν ≤ μ`. -/
theorem doeblinResidualMeasure_apply_of_le {μ ν : Measure E} {ε : ℝ} [IsFiniteMeasure ν]
    (hdom : ENNReal.ofReal ε • ν ≤ μ) {A : Set E} (hA : MeasurableSet A) :
    doeblinResidualMeasure μ ν ε A =
      (ENNReal.ofReal (1 - ε))⁻¹ * (μ A - ENNReal.ofReal ε * ν A) := by
  have : IsFiniteMeasure (ENNReal.ofReal ε • ν) :=
    ⟨by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩
  rw [doeblinResidualMeasure_apply, Measure.sub_apply hA hdom, _root_.smul_apply, smul_eq_mul]

/-- Real-valued setwise evaluation of `doeblinResidualMeasure` when `0 ≤ ε < 1`. -/
theorem doeblinResidualMeasure_real_apply {μ ν : Measure E} {ε : ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hdom : ENNReal.ofReal ε • ν ≤ μ)
    {A : Set E} (hA : MeasurableSet A) :
    (doeblinResidualMeasure μ ν ε).real A = (μ.real A - ε * ν.real A) / (1 - ε) := by
  have hle : ENNReal.ofReal ε * ν A ≤ μ A := by
    simpa only [_root_.smul_apply, smul_eq_mul] using Measure.measure_mono_left hdom A
  rw [measureReal_def, doeblinResidualMeasure_apply_of_le hdom hA, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le),
    ENNReal.toReal_sub_of_le hle (measure_ne_top μ A), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε0, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

/-- For `0 ≤ ε < 1` and probability measures `μ, ν` with `ENNReal.ofReal ε • ν ≤ μ`,
`doeblinResidualMeasure μ ν ε` is a probability measure. -/
theorem isProbabilityMeasure_doeblinResidualMeasure {μ ν : Measure E} {ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdom : ENNReal.ofReal ε • ν ≤ μ) : IsProbabilityMeasure (doeblinResidualMeasure μ ν ε) := by
  refine ⟨?_⟩
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal ε = ENNReal.ofReal (1 - ε) := by
    rw [ENNReal.ofReal_sub 1 hε0, ENNReal.ofReal_one]
  rw [doeblinResidualMeasure_apply_of_le hdom .univ, measure_univ, measure_univ, mul_one, h1,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε1)).ne' ENNReal.ofReal_ne_top]

private lemma eq_of_le_of_univ_eq {μ ν : Measure E} [IsFiniteMeasure μ] (hle : ν ≤ μ)
    (huniv : ν univ = μ univ) : ν = μ := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hle
  ext A hA
  have hsum : ν A + ν Aᶜ = μ A + μ Aᶜ := by
    rw [measure_add_measure_compl hA, measure_add_measure_compl hA, huniv]
  by_contra hne
  exact (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top ν Aᶜ)
    (lt_of_le_of_ne (Measure.measure_mono_left hle A) hne) (Measure.measure_mono_left hle Aᶜ)).ne
    hsum

/-- Measure-level marginal recovery for `doeblinResidualMeasure` when `ε ≤ 1`. -/
theorem smul_add_smul_doeblinResidualMeasure {μ ν : Measure E} {ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hε1 : ε ≤ 1)
    (hdom : ENNReal.ofReal ε • ν ≤ μ) :
    ENNReal.ofReal ε • ν + ENNReal.ofReal (1 - ε) • doeblinResidualMeasure μ ν ε = μ := by
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · simp only [sub_self, ENNReal.ofReal_zero, zero_smul, add_zero, ENNReal.ofReal_one, one_smul]
    rw [ENNReal.ofReal_one, one_smul] at hdom; exact eq_of_le_of_univ_eq hdom (by simp)
  · have hsmul :
        ENNReal.ofReal (1 - ε) • doeblinResidualMeasure μ ν ε = μ - ENNReal.ofReal ε • ν := by
      rw [doeblinResidualMeasure, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' ENNReal.ofReal_ne_top,
        one_smul]
    have : IsFiniteMeasure (ENNReal.ofReal ε • ν) := ⟨by simp⟩
    rw [hsmul, add_comm, Measure.sub_add_cancel_of_le hdom]

/-- Real-valued marginal recovery `ε * ν.real A + (1 - ε) * (doeblinResidualMeasure μ ν ε).real A =
μ.real A` for `0 ≤ ε ≤ 1` and measurable `A`. -/
theorem marginal_recovery_doeblinResidualMeasure {μ ν : Measure E} {ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdom : ENNReal.ofReal ε • ν ≤ μ) {A : Set E} (hA : MeasurableSet A) :
    ε * ν.real A + (1 - ε) * (doeblinResidualMeasure μ ν ε).real A = μ.real A := by
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · rw [ENNReal.ofReal_one, one_smul] at hdom; simp [eq_of_le_of_univ_eq hdom (by simp)]
  · rw [doeblinResidualMeasure_real_apply hε0 hlt hdom hA]
    have hne : 1 - ε ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hne]; ring

/-- **Pairwise split coupling plan**: `ε` mass on `ν.diagonalCoupling` plus `(1 - ε)` mass on the
independent product of the Doeblin residual measures. -/
def splitCouplingMeasure (μ₁ μ₂ ν : Measure E) (ε : ℝ) : Measure (E × E) :=
  ENNReal.ofReal ε • ν.diagonalCoupling +
    ENNReal.ofReal (1 - ε) • (doeblinResidualMeasure μ₁ ν ε).prod (doeblinResidualMeasure μ₂ ν ε)

/-- Definitional unfolding of `splitCouplingMeasure`. -/
theorem splitCouplingMeasure_def (μ₁ μ₂ ν : Measure E) (ε : ℝ) :
    splitCouplingMeasure μ₁ μ₂ ν ε =
      ENNReal.ofReal ε • ν.diagonalCoupling +
        ENNReal.ofReal (1 - ε) •
          (doeblinResidualMeasure μ₁ ν ε).prod (doeblinResidualMeasure μ₂ ν ε) := by rfl

/-- For `0 ≤ ε ≤ 1` and dominated probability measures `μ₁, μ₂, ν`, `splitCouplingMeasure` is a
coupling of `μ₁` and `μ₂`. -/
theorem isCoupling_splitCouplingMeasure {μ₁ μ₂ ν : Measure E} {ε : ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h₁ : ENNReal.ofReal ε • ν ≤ μ₁)
    (h₂ : ENNReal.ofReal ε • ν ≤ μ₂) : IsCoupling (splitCouplingMeasure μ₁ μ₂ ν ε) μ₁ μ₂ := by
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · rw [ENNReal.ofReal_one, one_smul] at h₁ h₂
    rw [splitCouplingMeasure, sub_self, ENNReal.ofReal_zero, zero_smul, add_zero,
      ENNReal.ofReal_one, one_smul, ← eq_of_le_of_univ_eq h₁ (by simp),
      ← eq_of_le_of_univ_eq h₂ (by simp)]
    exact ν.isCoupling_diagonalCoupling
  · have := isProbabilityMeasure_doeblinResidualMeasure hε0 hlt h₁
    have := isProbabilityMeasure_doeblinResidualMeasure hε0 hlt h₂
    have hadd := (ν.isCoupling_diagonalCoupling.smul (ENNReal.ofReal ε)).add
      ((isCoupling_prod (doeblinResidualMeasure μ₁ ν ε)
        (doeblinResidualMeasure μ₂ ν ε)).smul (ENNReal.ofReal (1 - ε)))
    rwa [smul_add_smul_doeblinResidualMeasure hε1 h₁,
      smul_add_smul_doeblinResidualMeasure hε1 h₂] at hadd

/-- Under the domination hypotheses, `splitCouplingMeasure μ₁ μ₂ ν ε` is a probability measure. -/
theorem isProbabilityMeasure_splitCouplingMeasure {μ₁ μ₂ ν : Measure E} {ε : ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h₁ : ENNReal.ofReal ε • ν ≤ μ₁)
    (h₂ : ENNReal.ofReal ε • ν ≤ μ₂) : IsProbabilityMeasure (splitCouplingMeasure μ₁ μ₂ ν ε) :=
  (isCoupling_splitCouplingMeasure hε0 hε1 h₁ h₂).isProbabilityMeasure

/-- Off-diagonal mass bound in `ℝ≥0∞` for `splitCouplingMeasure`. -/
theorem splitCouplingMeasure_compl_diagonal_le [MeasurableEq E] {μ₁ μ₂ ν : Measure E} {ε : ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h₁ : ENNReal.ofReal ε • ν ≤ μ₁)
    (h₂ : ENNReal.ofReal ε • ν ≤ μ₂) :
    splitCouplingMeasure μ₁ μ₂ ν ε (diagonal E)ᶜ ≤ ENNReal.ofReal (1 - ε) := by
  have hdiag : ν.diagonalCoupling (diagonal E)ᶜ = 0 := by
    rw [Measure.diagonalCoupling_apply ν measurableSet_diagonal.compl]; simp
  rw [splitCouplingMeasure, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, hdiag, mul_zero, zero_add]
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · simp
  · have := isProbabilityMeasure_doeblinResidualMeasure hε0 hlt h₁
    have := isProbabilityMeasure_doeblinResidualMeasure hε0 hlt h₂
    exact (mul_le_mul_right prob_le_one _).trans_eq (mul_one _)

/-- Off-diagonal real-mass bound `(splitCouplingMeasure μ₁ μ₂ ν ε).real (diagonal E)ᶜ ≤ 1 - ε`. -/
theorem splitCouplingMeasure_real_compl_diagonal_le [MeasurableEq E] {μ₁ μ₂ ν : Measure E}
    {ε : ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h₁ : ENNReal.ofReal ε • ν ≤ μ₁)
    (h₂ : ENNReal.ofReal ε • ν ≤ μ₂) :
    (splitCouplingMeasure μ₁ μ₂ ν ε).real (diagonal E)ᶜ ≤ 1 - ε := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (splitCouplingMeasure_compl_diagonal_le hε0 hε1 h₁ h₂)
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ← measureReal_def] at hle

end DoeblinResidualAndSplitCoupling

namespace Kernel

section SplitCouplingKernel

private def smulKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (κ : Kernel X Y) : Kernel X Y where
  toFun x := c • κ x
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hB ↦
    measurable_const.mul (κ.measurable_coe hB)

private lemma smulKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (κ : Kernel X Y) (x : X) : smulKernel c κ x = c • κ x := rfl

private lemma copy_comp_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (x : X) : (Kernel.copy Y ∘ₖ κ) x = (κ x).diagonalCoupling := by
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, Measure.diagonalCoupling_apply (κ x) hs]
  simp_rw [Kernel.copy_apply, Measure.dirac_apply' _ hs]
  have hmeas : MeasurableSet {y : Y | (y, y) ∈ s} := (measurable_id'.prodMk measurable_id') hs
  have hind : (fun y : Y ↦ s.indicator (1 : Y × Y → ℝ≥0∞) (y, y)) =
      ({y : Y | (y, y) ∈ s}).indicator 1 := by
    ext y; by_cases hy : (y, y) ∈ s <;> simp [hy]
  rw [hind, lintegral_indicator_one hmeas]

private lemma kernel_pow_succ_left {E : Type*} [MeasurableSpace E] (κ : Kernel E E) (m : ℕ) :
    (κ ^ (m + 1) : Kernel E E) = κ ∘ₖ (κ ^ m) := by
  simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m

/-- **Doeblin residual transition kernel**: pointwise `doeblinResidualMeasure (κ x) (ν x) ε`. -/
def doeblinResidualKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ ν : Kernel X Y) (ε : ℝ) [IsFiniteKernel ν]
    (hdom : ∀ x, ENNReal.ofReal ε • ν x ≤ κ x) : Kernel X Y where
  toFun x := doeblinResidualMeasure (κ x) (ν x) ε
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have hfun : (fun x ↦ doeblinResidualMeasure (κ x) (ν x) ε B) =
        fun x ↦ (ENNReal.ofReal (1 - ε))⁻¹ * (κ x B - ENNReal.ofReal ε * ν x B) := by
      ext x; exact doeblinResidualMeasure_apply_of_le (hdom x) hB
    rw [hfun]
    exact measurable_const.mul
      ((κ.measurable_coe hB).sub (measurable_const.mul (ν.measurable_coe hB)))

@[simp, grind =]
theorem doeblinResidualKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ ν : Kernel X Y) (ε : ℝ) [IsFiniteKernel ν]
    (hdom : ∀ x, ENNReal.ofReal ε • ν x ≤ κ x) (x : X) :
    doeblinResidualKernel κ ν ε hdom x = doeblinResidualMeasure (κ x) (ν x) ε := by rfl

/-- When `κ, ν` are finite kernels and `ε < 1`, `doeblinResidualKernel` is a finite kernel. -/
theorem isFiniteKernel_doeblinResidualKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ ν : Kernel X Y) (ε : ℝ) [IsFiniteKernel κ] [IsFiniteKernel ν] (hε1 : ε < 1)
    (hdom : ∀ x, ENNReal.ofReal ε • ν x ≤ κ x) :
    IsFiniteKernel (doeblinResidualKernel κ ν ε hdom) := by
  have hlt : (ENNReal.ofReal (1 - ε))⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε1))
  obtain ⟨C, hC, hκC⟩ := IsFiniteKernel.exists_univ_le (κ := κ)
  refine ⟨⟨(ENNReal.ofReal (1 - ε))⁻¹ * C, ENNReal.mul_lt_top hlt hC, fun x ↦ ?_⟩⟩
  rw [doeblinResidualKernel_apply, doeblinResidualMeasure_apply_of_le (hdom x) .univ]
  exact mul_le_mul_right (tsub_le_self.trans (hκC x)) _

private lemma isCoupling_comp_of_forall {E : Type*} [MeasurableSpace E]
    {K : Kernel (E × E) (E × E)} {η : Kernel E E}
    (hK : ∀ p : E × E, IsCoupling (K p) (η p.1) (η p.2))
    {γ : Measure (E × E)} {μ₁ μ₂ : Measure E} (hγ : IsCoupling γ μ₁ μ₂) :
    IsCoupling (K ∘ₘ γ) (η ∘ₘ μ₁) (η ∘ₘ μ₂) := by
  refine ⟨?_, ?_⟩ <;> (ext A hA)
  · rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) K.aemeasurable,
      Measure.bind_apply hA η.aemeasurable]
    have hfun : (fun p : E × E ↦ K p (Prod.fst ⁻¹' A)) = fun p : E × E ↦ η p.1 A := by
      ext p; rw [← Measure.fst_apply hA, (hK p).fst_eq]
    rw [hfun, hγ.lintegral_comp_fst (η.measurable_coe hA).aemeasurable]
  · rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) K.aemeasurable,
      Measure.bind_apply hA η.aemeasurable]
    have hfun : (fun p : E × E ↦ K p (Prod.snd ⁻¹' A)) = fun p : E × E ↦ η p.2 A := by
      ext p; rw [← Measure.snd_apply hA, (hK p).snd_eq]
    rw [hfun, hγ.lintegral_comp_snd (η.measurable_coe hA).aemeasurable]

variable {E : Type*} [MeasurableSpace E] [MeasurableEq E]

/-- **Pairwise split-chain coupling kernel**: evolves identically via `(κ x).diagonalCoupling` on
the diagonal and via `splitCouplingMeasure (κ x) (κ y) (ν (x, y)) ε` off the diagonal. -/
def splitCouplingKernel (κ : Kernel E E) (ν : Kernel (E × E) E) (ε : ℝ) [IsFiniteKernel ν]
    (hdom : ∀ p : E × E, ENNReal.ofReal ε • ν p ≤ κ p.1 ∧ ENNReal.ofReal ε • ν p ≤ κ p.2) :
    Kernel (E × E) (E × E) := by
  classical
  exact Kernel.piecewise (measurableSet_diagonal (α := E))
    ((Kernel.copy E ∘ₖ κ).comap Prod.fst measurable_fst)
    (smulKernel (ENNReal.ofReal ε) (Kernel.copy E ∘ₖ ν) +
      smulKernel (ENNReal.ofReal (1 - ε))
        (doeblinResidualKernel (κ.comap Prod.fst measurable_fst) ν ε
            (fun p ↦ by rw [Kernel.comap_apply]; exact (hdom p).1) ×ₖ
          doeblinResidualKernel (κ.comap Prod.snd measurable_snd) ν ε
            (fun p ↦ by rw [Kernel.comap_apply]; exact (hdom p).2)))

@[simp, grind =]
theorem splitCouplingKernel_apply_diag (κ : Kernel E E) (ν : Kernel (E × E) E) (ε : ℝ)
    [IsFiniteKernel ν]
    (hdom : ∀ p : E × E, ENNReal.ofReal ε • ν p ≤ κ p.1 ∧ ENNReal.ofReal ε • ν p ≤ κ p.2)
    (x : E) : splitCouplingKernel κ ν ε hdom (x, x) = (κ x).diagonalCoupling := by
  classical
  rw [splitCouplingKernel, Kernel.piecewise_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd (mem_diagonal x) h), Kernel.comap_apply, copy_comp_apply]

/-- Off the diagonal (`x ≠ y`), `splitCouplingKernel` evaluates to `splitCouplingMeasure`. -/
theorem splitCouplingKernel_apply_of_ne (κ : Kernel E E) (ν : Kernel (E × E) E) (ε : ℝ)
    [IsFiniteKernel κ] [IsFiniteKernel ν]
    (hdom : ∀ p : E × E, ENNReal.ofReal ε • ν p ≤ κ p.1 ∧ ENNReal.ofReal ε • ν p ≤ κ p.2)
    {x y : E} (hne : x ≠ y) :
    splitCouplingKernel κ ν ε hdom (x, y) = splitCouplingMeasure (κ x) (κ y) (ν (x, y)) ε := by
  classical
  have hnot : (x, y) ∉ diagonal E := fun h ↦ hne h
  rw [splitCouplingKernel, Kernel.piecewise_apply, ite_eq_right (fun h ↦ absurd h hnot),
    _root_.add_apply, smulKernel_apply, smulKernel_apply, copy_comp_apply, splitCouplingMeasure]
  congr 1
  by_cases hlt : ε < 1
  · have := isFiniteKernel_doeblinResidualKernel (κ.comap Prod.fst measurable_fst) ν ε hlt
      (fun p ↦ by rw [Kernel.comap_apply]; exact (hdom p).1)
    have := isFiniteKernel_doeblinResidualKernel (κ.comap Prod.snd measurable_snd) ν ε hlt
      (fun p ↦ by rw [Kernel.comap_apply]; exact (hdom p).2)
    rw [Kernel.prod_apply, doeblinResidualKernel_apply, doeblinResidualKernel_apply,
      Kernel.comap_apply, Kernel.comap_apply]
  · simp [ENNReal.ofReal_of_nonpos (by linarith : 1 - ε ≤ 0)]

section MarkovSplitCoupling

variable (κ : Kernel E E) (ν : Kernel (E × E) E) {ε : ℝ} [IsMarkovKernel κ] [IsMarkovKernel ν]
  (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
  (hdom : ∀ p : E × E, ENNReal.ofReal ε • ν p ≤ κ p.1 ∧ ENNReal.ofReal ε • ν p ≤ κ p.2)

include hε0 hε1

/-- At every pair `p : E × E`, `splitCouplingKernel` couples `κ p.1` and `κ p.2`. -/
theorem isCoupling_splitCouplingKernel_apply (p : E × E) :
    IsCoupling (splitCouplingKernel κ ν ε hdom p) (κ p.1) (κ p.2) := by
  rcases p with ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy; rw [splitCouplingKernel_apply_diag]; exact (κ x).isCoupling_diagonalCoupling
  · rw [splitCouplingKernel_apply_of_ne κ ν ε hdom hxy]
    exact isCoupling_splitCouplingMeasure hε0 hε1 (hdom (x, y)).1 (hdom (x, y)).2

/-- `splitCouplingKernel` is a Markov kernel whenever `κ, ν` are Markov and `0 ≤ ε ≤ 1`. -/
theorem isMarkovKernel_splitCouplingKernel : IsMarkovKernel (splitCouplingKernel κ ν ε hdom) :=
  ⟨fun p ↦ (isCoupling_splitCouplingKernel_apply κ ν hε0 hε1 hdom p).isProbabilityMeasure⟩

/-- Pushing a coupling `γ` of `μ₁, μ₂` along `splitCouplingKernel` couples `κ ∘ₘ μ₁` and `κ ∘ₘ μ₂`.
-/
theorem isCoupling_splitCouplingKernel_comp {γ : Measure (E × E)} {μ₁ μ₂ : Measure E}
    (hγ : IsCoupling γ μ₁ μ₂) :
    IsCoupling (splitCouplingKernel κ ν ε hdom ∘ₘ γ) (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) :=
  isCoupling_comp_of_forall (isCoupling_splitCouplingKernel_apply κ ν hε0 hε1 hdom) hγ

/-- Iterating `splitCouplingKernel` `m` times preserves couplings of `(κ ^ m) ∘ₘ μ₁` and
`(κ ^ m) ∘ₘ μ₂`. -/
theorem isCoupling_splitCouplingKernel_pow_comp {γ : Measure (E × E)} {μ₁ μ₂ : Measure E}
    (hγ : IsCoupling γ μ₁ μ₂) (m : ℕ) :
    IsCoupling (((splitCouplingKernel κ ν ε hdom ^ m : Kernel (E × E) (E × E))) ∘ₘ γ)
      (((κ ^ m : Kernel E E)) ∘ₘ μ₁) (((κ ^ m : Kernel E E)) ∘ₘ μ₂) := by
  induction m with
  | zero => simpa only [pow_zero, Kernel.one_def, Measure.id_comp] using hγ
  | succ m ih =>
    rw [kernel_pow_succ_left, kernel_pow_succ_left, ← Measure.comp_assoc, ← Measure.comp_assoc,
      ← Measure.comp_assoc]
    exact isCoupling_splitCouplingKernel_comp κ ν hε0 hε1 hdom ih

/-- One-step off-diagonal contraction in `ℝ≥0∞` for `splitCouplingKernel`. -/
theorem splitCouplingKernel_comp_compl_diagonal_le (γ : Measure (E × E)) :
    (splitCouplingKernel κ ν ε hdom ∘ₘ γ) (diagonal E)ᶜ ≤
      ENNReal.ofReal (1 - ε) * γ (diagonal E)ᶜ := by
  rw [Measure.bind_apply measurableSet_diagonal.compl (splitCouplingKernel κ ν ε hdom).aemeasurable]
  calc
    ∫⁻ p, splitCouplingKernel κ ν ε hdom p (diagonal E)ᶜ ∂γ
      ≤ ∫⁻ p, (diagonal E)ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 - ε)) p ∂γ := by
        refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
        by_cases hxy : x = y
        · subst hxy
          rw [splitCouplingKernel_apply_diag,
            Measure.diagonalCoupling_apply (κ x) measurableSet_diagonal.compl]; simp
        · rw [indicator_of_mem (show (x, y) ∈ (diagonal E)ᶜ from fun h ↦ hxy h),
            splitCouplingKernel_apply_of_ne κ ν ε hdom hxy]
          exact splitCouplingMeasure_compl_diagonal_le hε0 hε1 (hdom (x, y)).1 (hdom (x, y)).2
    _ = ENNReal.ofReal (1 - ε) * γ (diagonal E)ᶜ := by
        rw [lintegral_indicator measurableSet_diagonal.compl, MeasureTheory.setLIntegral_const]

/-- One-step off-diagonal contraction in `ℝ` for `splitCouplingKernel`. -/
theorem splitCouplingKernel_comp_real_compl_diagonal_le (γ : Measure (E × E))
    [IsFiniteMeasure γ] :
    (splitCouplingKernel κ ν ε hdom ∘ₘ γ).real (diagonal E)ᶜ ≤
      (1 - ε) * γ.real (diagonal E)ᶜ := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ _))
    (splitCouplingKernel_comp_compl_diagonal_le κ ν hε0 hε1 hdom γ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ← measureReal_def,
    ← measureReal_def] at hle

/-- Multi-step geometric off-diagonal contraction in `ℝ≥0∞` for `splitCouplingKernel ^ m`. -/
theorem splitCouplingKernel_pow_comp_compl_diagonal_le (γ₀ : Measure (E × E)) (m : ℕ) :
    (((splitCouplingKernel κ ν ε hdom ^ m : Kernel (E × E) (E × E))) ∘ₘ γ₀) (diagonal E)ᶜ ≤
      ENNReal.ofReal (1 - ε) ^ m * γ₀ (diagonal E)ᶜ := by
  induction m with
  | zero => simp [Kernel.one_def]
  | succ m ih =>
    rw [kernel_pow_succ_left, ← Measure.comp_assoc, pow_succ', mul_assoc]
    exact (splitCouplingKernel_comp_compl_diagonal_le κ ν hε0 hε1 hdom _).trans
      (mul_le_mul_right ih _)

/-- Multi-step geometric off-diagonal contraction in `ℝ` for `splitCouplingKernel ^ m`. -/
theorem splitCouplingKernel_pow_comp_real_compl_diagonal_le (γ₀ : Measure (E × E))
    [IsFiniteMeasure γ₀] (m : ℕ) :
    (((splitCouplingKernel κ ν ε hdom ^ m : Kernel (E × E) (E × E))) ∘ₘ γ₀).real (diagonal E)ᶜ ≤
      (1 - ε) ^ m * γ₀.real (diagonal E)ᶜ := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top γ₀ _))
    (splitCouplingKernel_pow_comp_compl_diagonal_le κ ν hε0 hε1 hdom γ₀ m)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    ← measureReal_def, ← measureReal_def] at hle

end MarkovSplitCoupling

end SplitCouplingKernel

end Kernel

/-! ### Roberts–Rosenthal Pairwise Pseudo-Minorization and Multi-Step Mixing -/

section PseudoMinorizationDefs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Small-set pairwise pseudo-minorization** (Roberts–Rosenthal): `κ : Kernel X Y` satisfies
pairwise minorization on `C : Set X` with weight `ε` and pair-dependent probability measures
`ν x y` (`x, y ∈ C`). -/
def IsSmallSetPseudoMinorized (κ : Kernel X Y) (C : Set X) (ε : ℝ) (ν : X → X → Measure Y) :
    Prop :=
  0 ≤ ε ∧ (∀ x ∈ C, ∀ y ∈ C, IsProbabilityMeasure (ν x y)) ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ ⦃B : Set Y⦄, MeasurableSet B →
      ENNReal.ofReal ε * ν x y B ≤ κ x B ∧ ENNReal.ofReal ε * ν x y B ≤ κ y B

/-- Definitional unfolding of `IsSmallSetPseudoMinorized`. -/
theorem isSmallSetPseudoMinorized_def (κ : Kernel X Y) (C : Set X) (ε : ℝ)
    (ν : X → X → Measure Y) :
    IsSmallSetPseudoMinorized κ C ε ν =
      (0 ≤ ε ∧ (∀ x ∈ C, ∀ y ∈ C, IsProbabilityMeasure (ν x y)) ∧
        ∀ x ∈ C, ∀ y ∈ C, ∀ ⦃B : Set Y⦄, MeasurableSet B →
          ENNReal.ofReal ε * ν x y B ≤ κ x B ∧ ENNReal.ofReal ε * ν x y B ≤ κ y B) := by rfl

@[simp, grind =]
theorem isSmallSetPseudoMinorized_iff {κ : Kernel X Y} {C : Set X} {ε : ℝ}
    {ν : X → X → Measure Y} :
    IsSmallSetPseudoMinorized κ C ε ν ↔
      0 ≤ ε ∧ (∀ x ∈ C, ∀ y ∈ C, IsProbabilityMeasure (ν x y)) ∧
        ∀ x ∈ C, ∀ y ∈ C, ∀ ⦃B : Set Y⦄, MeasurableSet B →
          ENNReal.ofReal ε * ν x y B ≤ κ x B ∧ ENNReal.ofReal ε * ν x y B ≤ κ y B := by rfl

section SmallSetPseudoProjections

variable {κ : Kernel X Y} {C C' : Set X} {ε ε' : ℝ} {ν : X → X → Measure Y}

/-- Nonnegativity of the minorization weight `ε`. -/
theorem IsSmallSetPseudoMinorized.eps_nonneg (h : IsSmallSetPseudoMinorized κ C ε ν) : 0 ≤ ε := h.1

/-- Each pairwise reference measure `ν x y` (`x, y ∈ C`) is a probability measure. -/
theorem IsSmallSetPseudoMinorized.isProbabilityMeasure (h : IsSmallSetPseudoMinorized κ C ε ν)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : IsProbabilityMeasure (ν x y) := h.2.1 x hx y hy

/-- Eventwise minorization bound on `κ x B` for `x, y ∈ C`. -/
theorem IsSmallSetPseudoMinorized.le_apply_left (h : IsSmallSetPseudoMinorized κ C ε ν)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {B : Set Y} (hB : MeasurableSet B) :
    ENNReal.ofReal ε * ν x y B ≤ κ x B := (h.2.2 x hx y hy hB).1

/-- Eventwise minorization bound on `κ y B` for `x, y ∈ C`. -/
theorem IsSmallSetPseudoMinorized.le_apply_right (h : IsSmallSetPseudoMinorized κ C ε ν)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {B : Set Y} (hB : MeasurableSet B) :
    ENNReal.ofReal ε * ν x y B ≤ κ y B := (h.2.2 x hx y hy hB).2

/-- Measure-lattice lower bound `ENNReal.ofReal ε • ν x y ≤ κ x ⊓ κ y` for `x, y ∈ C`. -/
theorem IsSmallSetPseudoMinorized.smul_le_inf (h : IsSmallSetPseudoMinorized κ C ε ν)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : ENNReal.ofReal ε • ν x y ≤ κ x ⊓ κ y :=
  le_inf
    (Measure.le_iff.2 fun _ hB ↦ by simpa [_root_.smul_apply] using h.le_apply_left hx hy hB)
    (Measure.le_iff.2 fun _ hB ↦ by simpa [_root_.smul_apply] using h.le_apply_right hx hy hB)

/-- Small-set pseudo-minorization is antitone in `C`. -/
theorem IsSmallSetPseudoMinorized.mono_set (h : IsSmallSetPseudoMinorized κ C ε ν)
    (hC' : C' ⊆ C) : IsSmallSetPseudoMinorized κ C' ε ν :=
  ⟨h.eps_nonneg, fun _ hx _ hy ↦ h.isProbabilityMeasure (hC' hx) (hC' hy),
    fun _ hx _ hy _ hB ↦ ⟨h.le_apply_left (hC' hx) (hC' hy) hB,
      h.le_apply_right (hC' hx) (hC' hy) hB⟩⟩

/-- Small-set pseudo-minorization is downward-closed in `0 ≤ ε' ≤ ε`. -/
theorem IsSmallSetPseudoMinorized.mono_eps (h : IsSmallSetPseudoMinorized κ C ε ν)
    (hε'0 : 0 ≤ ε') (hε' : ε' ≤ ε) : IsSmallSetPseudoMinorized κ C ε' ν :=
  ⟨hε'0, fun _ hx _ hy ↦ h.isProbabilityMeasure hx hy, fun _ hx _ hy _ hB ↦
    ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal hε') _).trans (h.le_apply_left hx hy hB),
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hε') _).trans (h.le_apply_right hx hy hB)⟩⟩

end SmallSetPseudoProjections

/-- Every kernel satisfies small-set pseudo-minorization at `ε = 0`. -/
theorem isSmallSetPseudoMinorized_zero (κ : Kernel X Y) (C : Set X) (ν : X → X → Measure Y)
    (hν : ∀ x ∈ C, ∀ y ∈ C, IsProbabilityMeasure (ν x y)) : IsSmallSetPseudoMinorized κ C 0 ν :=
  ⟨le_rfl, hν, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Small-set Doeblin minorization implies small-set pairwise pseudo-minorization. -/
theorem IsSmallSetDoeblinMinorized.isSmallSetPseudoMinorized {κ : Kernel X Y} {C : Set X} {ε : ℝ}
    {ν : Measure Y} (h : IsSmallSetDoeblinMinorized κ C ε ν) :
    IsSmallSetPseudoMinorized κ C ε (fun _ _ ↦ ν) :=
  ⟨h.eps_nonneg, fun _ _ _ _ ↦ h.isProbabilityMeasure,
    fun _ hx _ hy _ hB ↦ ⟨h.le_apply hx hB, h.le_apply hy hB⟩⟩

/-- **Global pairwise pseudo-minorization** (Roberts–Rosenthal) on all pairs `x, y : X`. -/
def IsPseudoMinorized (κ : Kernel X Y) (ε : ℝ) (ν : X → X → Measure Y) : Prop :=
  0 ≤ ε ∧ (∀ x y : X, IsProbabilityMeasure (ν x y)) ∧
    ∀ (x y : X) ⦃B : Set Y⦄, MeasurableSet B →
      ENNReal.ofReal ε * ν x y B ≤ κ x B ∧ ENNReal.ofReal ε * ν x y B ≤ κ y B

/-- Definitional unfolding of `IsPseudoMinorized`. -/
theorem isPseudoMinorized_def (κ : Kernel X Y) (ε : ℝ) (ν : X → X → Measure Y) :
    IsPseudoMinorized κ ε ν =
      (0 ≤ ε ∧ (∀ x y : X, IsProbabilityMeasure (ν x y)) ∧
        ∀ (x y : X) ⦃B : Set Y⦄, MeasurableSet B →
          ENNReal.ofReal ε * ν x y B ≤ κ x B ∧ ENNReal.ofReal ε * ν x y B ≤ κ y B) := by rfl

@[simp, grind =]
theorem isPseudoMinorized_iff {κ : Kernel X Y} {ε : ℝ} {ν : X → X → Measure Y} :
    IsPseudoMinorized κ ε ν ↔
      0 ≤ ε ∧ (∀ x y : X, IsProbabilityMeasure (ν x y)) ∧
        ∀ (x y : X) ⦃B : Set Y⦄, MeasurableSet B →
          ENNReal.ofReal ε * ν x y B ≤ κ x B ∧ ENNReal.ofReal ε * ν x y B ≤ κ y B := by rfl

/-- Small-set pseudo-minorization on `Set.univ` is equivalent to global pseudo-minorization. -/
theorem isSmallSetPseudoMinorized_univ_iff {κ : Kernel X Y} {ε : ℝ} {ν : X → X → Measure Y} :
    IsSmallSetPseudoMinorized κ univ ε ν ↔ IsPseudoMinorized κ ε ν := by simp

section GlobalPseudoProjections

variable {κ : Kernel X Y} {ε ε' : ℝ} {ν : X → X → Measure Y}

/-- Global pseudo-minorization implies small-set pseudo-minorization on `Set.univ`. -/
theorem IsPseudoMinorized.isSmallSetPseudoMinorized_univ (h : IsPseudoMinorized κ ε ν) :
    IsSmallSetPseudoMinorized κ univ ε ν := isSmallSetPseudoMinorized_univ_iff.mpr h

/-- Global pseudo-minorization implies small-set pseudo-minorization on any subset `C`. -/
theorem IsPseudoMinorized.isSmallSetPseudoMinorized (h : IsPseudoMinorized κ ε ν) (C : Set X) :
    IsSmallSetPseudoMinorized κ C ε ν :=
  h.isSmallSetPseudoMinorized_univ.mono_set (subset_univ C)

/-- Nonnegativity of `ε` under global pseudo-minorization. -/
theorem IsPseudoMinorized.eps_nonneg (h : IsPseudoMinorized κ ε ν) : 0 ≤ ε := h.1

/-- Each `ν x y` is a probability measure under global pseudo-minorization. -/
theorem IsPseudoMinorized.isProbabilityMeasure (h : IsPseudoMinorized κ ε ν) (x y : X) :
    IsProbabilityMeasure (ν x y) := h.2.1 x y

/-- Eventwise minorization bound `ENNReal.ofReal ε * ν x y B ≤ κ x B`. -/
theorem IsPseudoMinorized.le_apply_left (h : IsPseudoMinorized κ ε ν) (x y : X) {B : Set Y}
    (hB : MeasurableSet B) : ENNReal.ofReal ε * ν x y B ≤ κ x B := (h.2.2 x y hB).1

/-- Eventwise minorization bound `ENNReal.ofReal ε * ν x y B ≤ κ y B`. -/
theorem IsPseudoMinorized.le_apply_right (h : IsPseudoMinorized κ ε ν) (x y : X) {B : Set Y}
    (hB : MeasurableSet B) : ENNReal.ofReal ε * ν x y B ≤ κ y B := (h.2.2 x y hB).2

/-- Measure-lattice lower bound `ENNReal.ofReal ε • ν x y ≤ κ x ⊓ κ y`. -/
theorem IsPseudoMinorized.smul_le_inf (h : IsPseudoMinorized κ ε ν) (x y : X) :
    ENNReal.ofReal ε • ν x y ≤ κ x ⊓ κ y :=
  h.isSmallSetPseudoMinorized_univ.smul_le_inf (mem_univ x) (mem_univ y)

/-- Measure-order lower bound `ENNReal.ofReal ε • ν x y ≤ κ x`. -/
theorem IsPseudoMinorized.smul_le_left (h : IsPseudoMinorized κ ε ν) (x y : X) :
    ENNReal.ofReal ε • ν x y ≤ κ x := (h.smul_le_inf x y).trans inf_le_left

/-- Measure-order lower bound `ENNReal.ofReal ε • ν x y ≤ κ y`. -/
theorem IsPseudoMinorized.smul_le_right (h : IsPseudoMinorized κ ε ν) (x y : X) :
    ENNReal.ofReal ε • ν x y ≤ κ y := (h.smul_le_inf x y).trans inf_le_right

/-- Global pseudo-minorization is downward-closed in `0 ≤ ε' ≤ ε`. -/
theorem IsPseudoMinorized.mono_eps (h : IsPseudoMinorized κ ε ν) (hε'0 : 0 ≤ ε') (hε' : ε' ≤ ε) :
    IsPseudoMinorized κ ε' ν :=
  isSmallSetPseudoMinorized_univ_iff.mp (h.isSmallSetPseudoMinorized_univ.mono_eps hε'0 hε')

end GlobalPseudoProjections

/-- Every kernel satisfies global pseudo-minorization at `ε = 0`. -/
theorem isPseudoMinorized_zero (κ : Kernel X Y) (ν : X → X → Measure Y)
    (hν : ∀ x y : X, IsProbabilityMeasure (ν x y)) : IsPseudoMinorized κ 0 ν :=
  ⟨le_rfl, hν, fun _ _ _ _ ↦ by simp⟩

/-- Global Doeblin minorization implies global pairwise pseudo-minorization. -/
theorem IsDoeblinMinorized.isPseudoMinorized {κ : Kernel X Y} {ε : ℝ} {ν : Measure Y}
    (h : IsDoeblinMinorized κ ε ν) : IsPseudoMinorized κ ε (fun _ _ ↦ ν) :=
  isSmallSetPseudoMinorized_univ_iff.mp h.isSmallSetDoeblinMinorized_univ.isSmallSetPseudoMinorized

end PseudoMinorizationDefs

section PseudoMinorizationContraction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {κ : Kernel X Y} [IsMarkovKernel κ] {C : Set X} {ε : ℝ} {ν : X → X → Measure Y}

/-- Small-set pseudo-minorization on a nonempty set `C` forces `ε ≤ 1`. -/
theorem IsSmallSetPseudoMinorized.eps_le_one (h : IsSmallSetPseudoMinorized κ C ε ν)
    (hC : C.Nonempty) : ε ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hC
  have : IsProbabilityMeasure (ν x₀ x₀) := h.isProbabilityMeasure hx₀ hx₀
  have hle := h.le_apply_left hx₀ hx₀ .univ
  rw [measure_univ, mul_one, measure_univ] at hle
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rwa [ENNReal.toReal_ofReal h.eps_nonneg, ENNReal.toReal_one] at htr

/-- Small-set pairwise pseudo-minorization row contraction in `ℝ≥0∞`. -/
theorem IsSmallSetPseudoMinorized.etvDist_le (h : IsSmallSetPseudoMinorized κ C ε ν)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : etvDist (κ x) (κ y) ≤ 2 * ENNReal.ofReal (1 - ε) := by
  have : IsProbabilityMeasure (ν x y) := h.isProbabilityMeasure hx hy
  have hinf : ENNReal.ofReal ε ≤ (κ x ⊓ κ y) univ := by
    simpa only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one] using
      Measure.measure_mono_left (h.smul_le_inf hx hy) univ
  rw [etvDist_eq_two_mul_univ_sub_inf_univ (by simp), measure_univ,
    ENNReal.ofReal_sub 1 h.eps_nonneg, ENNReal.ofReal_one]
  exact mul_le_mul_right (tsub_le_tsub_left hinf 1) 2

/-- Small-set pairwise pseudo-minorization row contraction in `ℝ`. -/
theorem IsSmallSetPseudoMinorized.tvDist_le (h : IsSmallSetPseudoMinorized κ C ε ν)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : tvDist (κ x) (κ y) ≤ 2 * (1 - ε) := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) (h.etvDist_le hx hy)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h.eps_le_one ⟨x, hx⟩)), ← tvDist] at hle

/-- On a nonempty domain `X`, global pseudo-minorization of a Markov kernel implies `ε ≤ 1`. -/
theorem IsPseudoMinorized.eps_le_one [Nonempty X] (h : IsPseudoMinorized κ ε ν) : ε ≤ 1 :=
  h.isSmallSetPseudoMinorized_univ.eps_le_one univ_nonempty

/-- Global pairwise pseudo-minorization row contraction in `ℝ≥0∞`. -/
theorem IsPseudoMinorized.etvDist_le (h : IsPseudoMinorized κ ε ν) (x y : X) :
    etvDist (κ x) (κ y) ≤ 2 * ENNReal.ofReal (1 - ε) :=
  h.isSmallSetPseudoMinorized_univ.etvDist_le (mem_univ x) (mem_univ y)

/-- Global pairwise pseudo-minorization row contraction in `ℝ`. -/
theorem IsPseudoMinorized.tvDist_le (h : IsPseudoMinorized κ ε ν) (x y : X) :
    tvDist (κ x) (κ y) ≤ 2 * (1 - ε) :=
  h.isSmallSetPseudoMinorized_univ.tvDist_le (mem_univ x) (mem_univ y)

/-- Global pairwise pseudo-minorization bounds `ennrealDobrushinCoeff κ ≤ ENNReal.ofReal (1 - ε)`.
-/
theorem IsPseudoMinorized.ennrealDobrushinCoeff_le (h : IsPseudoMinorized κ ε ν) :
    ennrealDobrushinCoeff κ ≤ ENNReal.ofReal (1 - ε) := by
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    two_mul_ennrealDobrushinCoeff]
  exact iSup_le fun x ↦ iSup_le fun y ↦ h.etvDist_le x y

/-- On a nonempty domain `X`, global pairwise pseudo-minorization bounds
`dobrushinCoeff κ ≤ 1 - ε` without any measurable-diagonal assumption. -/
theorem IsPseudoMinorized.dobrushinCoeff_le [Nonempty X] (h : IsPseudoMinorized κ ε ν) :
    dobrushinCoeff κ ≤ 1 - ε :=
  (dobrushinCoeff_le_iff (sub_nonneg.mpr h.eps_le_one)).mpr h.tvDist_le

end PseudoMinorizationContraction

section MultiStepMixingAndStationary

variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} [IsMarkovKernel κ]

/-- **Multi-step geometric contraction under `n₀`-step pairwise pseudo-minorization**: for any
`n₀ n : ℕ`, `tvDist ((κ ^ n) ∘ₘ μ₁) ((κ ^ n) ∘ₘ μ₂) ≤ (1 - ε) ^ (n / n₀) * tvDist μ₁ μ₂`. (For
`n₀ = 0`, `n / 0 = 0` and the bound reduces to Markov total-variation non-expansiveness.) -/
theorem IsPseudoMinorized.tvDist_pow_comp_le_mul_of_pow {n₀ : ℕ} {ε : ℝ} {ν : E → E → Measure E}
    (h : IsPseudoMinorized (κ ^ n₀) ε ν) {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₁) ((κ ^ n : Kernel E E) ∘ₘ μ₂) ≤
      (1 - ε) ^ (n / n₀) * tvDist μ₁ μ₂ := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ₁
  have hdecomp : (κ ^ n : Kernel E E) =
      (((κ ^ n₀ : Kernel E E) ^ (n / n₀)) ∘ₖ (κ ^ (n % n₀) : Kernel E E)) := by
    rw [← pow_mul, ← Kernel.pow_add, Nat.div_add_mod]
  rw [hdecomp, ← Measure.comp_assoc, ← Measure.comp_assoc]
  have h1 := ProbabilityTheory.tvDist_pow_comp_le (κ ^ n₀)
    (μ := (κ ^ (n % n₀) : Kernel E E) ∘ₘ μ₁) (μ' := (κ ^ (n % n₀) : Kernel E E) ∘ₘ μ₂)
    (by simp) (n / n₀)
  have h2 := pow_le_pow_left₀ (dobrushinCoeff_nonneg _) h.dobrushinCoeff_le (n / n₀)
  have h3 := ProbabilityTheory.tvDist_comp_le (κ ^ (n % n₀)) (μ := μ₁) (μ' := μ₂) (by simp)
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 tvDist_nonneg).trans
    (mul_le_mul_of_nonneg_left h3 (pow_nonneg (sub_nonneg.mpr h.eps_le_one) _)))

/-- Uniform multi-step total-variation mixing bound under `n₀`-step pairwise pseudo-minorization. -/
theorem IsPseudoMinorized.tvDist_pow_comp_le_of_pow {n₀ : ℕ} {ε : ℝ} {ν : E → E → Measure E}
    (h : IsPseudoMinorized (κ ^ n₀) ε ν) {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₁) ((κ ^ n : Kernel E E) ∘ₘ μ₂) ≤ 2 * (1 - ε) ^ (n / n₀) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ₁
  have htv2 : tvDist μ₁ μ₂ ≤ 2 := tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  exact (h.tvDist_pow_comp_le_mul_of_pow n).trans
    ((mul_le_mul_of_nonneg_left htv2 (pow_nonneg (sub_nonneg.mpr h.eps_le_one) _)).trans_eq
      (mul_comm _ _))

/-- Probability-scale multi-step total-variation mixing bound under `n₀`-step
pairwise pseudo-minorization. -/
theorem IsPseudoMinorized.tvDist_div_two_pow_comp_le_of_pow {n₀ : ℕ} {ε : ℝ}
    {ν : E → E → Measure E} (h : IsPseudoMinorized (κ ^ n₀) ε ν) {μ₁ μ₂ : Measure E}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₁) ((κ ^ n : Kernel E E) ∘ₘ μ₂) / 2 ≤
      (1 - ε) ^ (n / n₀) := by
  linarith [h.tvDist_pow_comp_le_of_pow (μ₁ := μ₁) (μ₂ := μ₂) n]

/-- Probability-scale geometric convergence toward an invariant probability measure `π` under
`n₀`-step pairwise pseudo-minorization. -/
theorem IsPseudoMinorized.tvDist_div_two_pow_comp_invariant_le_of_pow {n₀ : ℕ} {ε : ℝ}
    {ν : E → E → Measure E} (h : IsPseudoMinorized (κ ^ n₀) ε ν) {μ π : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ) π / 2 ≤ (1 - ε) ^ (n / n₀) := by
  simpa only [hπ.pow_comp n] using h.tvDist_div_two_pow_comp_le_of_pow (μ₁ := μ) (μ₂ := π) n

/-- Uniform multi-step total-variation mixing bound under `n₀`-step global Doeblin minorization. -/
theorem IsDoeblinMinorized.tvDist_pow_comp_le_of_pow {n₀ : ℕ} {ε : ℝ} {ν : Measure E}
    (h : IsDoeblinMinorized (κ ^ n₀) ε ν) {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₁) ((κ ^ n : Kernel E E) ∘ₘ μ₂) ≤ 2 * (1 - ε) ^ (n / n₀) :=
  h.isPseudoMinorized.tvDist_pow_comp_le_of_pow n

/-- Probability-scale geometric convergence toward an invariant probability measure `π` under
`n₀`-step global Doeblin minorization. -/
theorem IsDoeblinMinorized.tvDist_div_two_pow_comp_invariant_le_of_pow {n₀ : ℕ} {ε : ℝ}
    {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) {μ π : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ) π / 2 ≤ (1 - ε) ^ (n / n₀) :=
  h.isPseudoMinorized.tvDist_div_two_pow_comp_invariant_le_of_pow hπ n

private lemma tendsto_pow_div_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n₀ : ℕ} (hn₀ : 0 < n₀) :
    Tendsto (fun n : ℕ ↦ r ^ (n / n₀)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b * n₀, fun _ hn ↦ (Nat.le_div_iff_mul_le hn₀).mpr hn⟩)

private lemma tendsto_sum_range {g : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hg : ∀ i, Tendsto (fun n ↦ g n i) atTop (𝓝 (a i))) (N : ℕ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range N, g n i) atTop (𝓝 (∑ i ∈ Finset.range N, a i)) := by
  induction N with
  | zero => simp
  | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (hg N)

private lemma exists_tvDist_limit_measure {μ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μ n)]
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hcauchy : ∀ n m, n ≤ m → tvDist (μ n) (μ m) / 2 ≤ b n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ ∀ n, tvDist (μ n) π / 2 ≤ b n := by
  classical
  have hconv : ∀ (A : Set E), MeasurableSet A →
      ∃ l : ℝ, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 l) := fun A hA ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbt) (δ / 2) (half_pos hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have h1 := (abs_measureReal_sub_le_tvDist_div_two (μ := μ m) (ν := μ n) (by simp) hA).trans
      (hcauchy m n hmn)
    have h2 := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 m)] at h2
    rw [Real.dist_eq]; linarith
  let L : ∀ (A : Set E), MeasurableSet A → ℝ := fun A hA ↦ (hconv A hA).choose
  have hL : ∀ A hA, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A hA)) :=
    fun A hA ↦ (hconv A hA).choose_spec
  have hL0 : ∀ A hA, 0 ≤ L A hA := fun A hA ↦
    ge_of_tendsto (hL A hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hLunif : ∀ n A hA, |(μ n).real A - L A hA| ≤ b n := fun n A hA ↦
    le_of_tendsto (tendsto_const_nhds.sub (hL A hA)).abs
      (eventually_atTop.mpr ⟨n, fun m hnm ↦
        (abs_measureReal_sub_le_tvDist_div_two (μ := μ n) (ν := μ m) (by simp) hA).trans
          (hcauchy n m hnm)⟩)
  have hL_empty : L ∅ .empty = 0 := tendsto_nhds_unique (hL ∅ .empty) (by simp)
  have hL_univ : L univ .univ = 1 := tendsto_nhds_unique (hL univ .univ) (by simp [Measure.real])
  let π : Measure E := Measure.ofMeasurable (fun A hA ↦ ENNReal.ofReal (L A hA))
    (by simp [hL_empty]) (by
      intro f hf hdisj
      have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
      let T : ℕ → Set E := fun N ↦ ⋃ i : ℕ, f (i + N)
      have hTm : ∀ N, MeasurableSet (T N) := fun N ↦ MeasurableSet.iUnion fun i ↦ hf (i + N)
      have hpartial : ∀ N,
          L (⋃ i, f i) hU = (∑ i ∈ Finset.range N, L (f i) (hf i)) + L (T N) (hTm N) := fun N ↦ by
        let S : Set E := ⋃ i ∈ Finset.range N, f i
        have hST_u : S ∪ T N = ⋃ i, f i := by
          ext x; simp only [S, T, mem_union, mem_iUnion, Finset.mem_range]
          refine ⟨by rintro (⟨i, _, hi⟩ | ⟨i, hi⟩); exacts [⟨i, hi⟩, ⟨i + N, hi⟩], ?_⟩
          rintro ⟨i, hi⟩
          by_cases hlt : i < N
          · exact Or.inl ⟨i, hlt, hi⟩
          · exact Or.inr ⟨i - N, by rwa [Nat.sub_add_cancel (not_lt.mp hlt)]⟩
        have hST_d : Disjoint S (T N) := Set.disjoint_left.mpr fun x hxS hxT ↦ by
          simp only [S, T, mem_iUnion, Finset.mem_range] at hxS hxT
          obtain ⟨i, _, hxi⟩ := hxS; obtain ⟨j, hxj⟩ := hxT
          exact (hdisj (by omega : i ≠ j + N)).le_bot ⟨hxi, hxj⟩
        have heq_n : ∀ n, (μ n).real (⋃ i, f i) =
            (∑ i ∈ Finset.range N, (μ n).real (f i)) + (μ n).real (T N) := fun n ↦ by
          have : IsProbabilityMeasure (μ n) := inferInstance
          rw [← hST_u, measureReal_union (h₁ := measure_ne_top (μ n) S)
            (h₂ := measure_ne_top (μ n) (T N)) hST_d (hTm N),
            measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)]
        exact tendsto_nhds_unique (hL (⋃ i, f i) hU)
          (by simpa only [← heq_n] using
            (tendsto_sum_range (fun i ↦ hL (f i) (hf i)) N).add (hL (T N) (hTm N)))
      have htail : Tendsto (fun N ↦ L (T N) (hTm N)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hbt) (δ / 2) (half_pos hδ)
        have hbn : b n < δ / 2 := by
          have h := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 n)] at h
        have hT_anti : Antitone T := fun a b hab x hx ↦ by
          simp only [T, mem_iUnion] at hx ⊢; obtain ⟨i, hi⟩ := hx
          exact ⟨i + (b - a), by rwa [Nat.add_assoc, Nat.sub_add_cancel hab]⟩
        have hT_inter : (⋂ N : ℕ, T N) = ∅ := by
          ext x; simp only [T, mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall]
          by_cases hx : ∃ i, x ∈ f i
          · obtain ⟨i, hxi⟩ := hx
            exact ⟨i + 1, fun ⟨j, hxj⟩ ↦ (hdisj (by omega : i ≠ j + (i + 1))).le_bot ⟨hxi, hxj⟩⟩
          · push Not at hx; exact ⟨0, fun ⟨j, hxj⟩ ↦ hx j (by simpa using hxj)⟩
        have hμ_t : Tendsto (fun N ↦ (μ n).real (T N)) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun N ↦ μ n (T N)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, hT_inter, measure_empty] using
              tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
                ⟨0, measure_ne_top (μ n) _⟩
          simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht1
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμ_t) (δ / 2) (half_pos hδ)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL0 (T N) (hTm N))]
        have h1 := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
        have h2 := hLunif n (T N) (hTm N); rw [abs_sub_comm] at h2
        linarith [(abs_sub_le_iff.mp h2).1]
      have hhasSum : HasSum (fun i ↦ L (f i) (hf i)) (L (⋃ i, f i) hU) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL0 (f i) (hf i))]
        have hsub : (fun N ↦ ∑ i ∈ Finset.range N, L (f i) (hf i)) =
            fun N ↦ L (⋃ i, f i) hU - L (T N) (hTm N) := by ext N; linarith [hpartial N]
        rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub htail
      rw [← hhasSum.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL0 (f i) (hf i)) hhasSum.summable])
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.ofMeasurable_apply univ .univ, hL_univ, ENNReal.ofReal_one]⟩
  refine ⟨π, hπ_prob, fun n ↦
    (tvDist_div_two_le_iff (μ := μ n) (ν := π) (by simp) (hb0 n)).mpr fun A hA ↦ ?_⟩
  have hπA : π.real A = L A hA := by
    rw [measureReal_def, Measure.ofMeasurable_apply A hA, ENNReal.toReal_ofReal (hL0 A hA)]
  rw [hπA]; exact hLunif n A hA

/-- **Banach–Cauchy existence and uniqueness of stationary probability measures**: on any nonempty
measurable space `E`, if `κ ^ n₀` (`0 < n₀`) satisfies global pairwise pseudo-minorization with
`0 < ε`, then `κ` admits a unique invariant probability measure. -/
theorem IsPseudoMinorized.existsUnique_invariant_pow [Nonempty E] {n₀ : ℕ} {ε : ℝ}
    {ν : E → E → Measure E} (h : IsPseudoMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π := by
  have hr0 : 0 ≤ 1 - ε := sub_nonneg.mpr h.eps_le_one
  have hr_t : Tendsto (fun n : ℕ ↦ (1 - ε) ^ (n / n₀)) atTop (𝓝 0) :=
    tendsto_pow_div_zero hr0 (sub_lt_self 1 hε) hn₀
  obtain ⟨x₀⟩ := ‹Nonempty E›
  let μ : ℕ → Measure E := fun n ↦ (κ ^ n : Kernel E E) ∘ₘ Measure.dirac x₀
  have hμ_cauchy : ∀ n m, n ≤ m → tvDist (μ n) (μ m) / 2 ≤ (1 - ε) ^ (n / n₀) := fun n m hnm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hcomp : μ (n + k) = (κ ^ n : Kernel E E) ∘ₘ μ k := by
      simp only [μ, Kernel.pow_add, ← Measure.comp_assoc]
    rw [hcomp]; exact h.tvDist_div_two_pow_comp_le_of_pow (μ₁ := Measure.dirac x₀) (μ₂ := μ k) n
  obtain ⟨π, hπ_prob, hμ_to_π⟩ := exists_tvDist_limit_measure (μ := μ)
    (fun n ↦ pow_nonneg hr0 _) hr_t hμ_cauchy
  have hπ_inv : κ.Invariant π := by
    rw [Kernel.Invariant]
    have hzero : tvDist (κ ∘ₘ π) π ≤ 0 := by
      have ht : Tendsto (fun n : ℕ ↦ 2 * (1 - ε) ^ (n / n₀) + 2 * (1 - ε) ^ ((n + 1) / n₀))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero, add_zero] using
          (hr_t.const_mul 2).add ((hr_t.comp (tendsto_add_atTop_nat 1)).const_mul 2)
      refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
      have hstep : κ ∘ₘ μ n = μ (n + 1) := by
        have hκ1 : (κ ^ (n + 1) : Kernel E E) = κ ∘ₖ (κ ^ n) := by
          simpa only [Nat.add_comm n 1, pow_one] using Kernel.pow_add κ 1 n
        simp only [μ, hκ1, ← Measure.comp_assoc]
      have h1 := tvDist_triangle (κ ∘ₘ π) (κ ∘ₘ μ n) π
      have h2 : tvDist (κ ∘ₘ π) (κ ∘ₘ μ n) ≤ tvDist π (μ n) :=
        ProbabilityTheory.tvDist_comp_le κ (by simp)
      rw [hstep] at h1 h2; rw [tvDist_comm π (μ n)] at h2
      linarith [hμ_to_π n, hμ_to_π (n + 1)]
    exact tvDist_eq_zero_iff.mp (le_antisymm hzero tvDist_nonneg)
  refine ⟨π, ⟨hπ_prob, hπ_inv⟩, ?_⟩
  rintro π' ⟨_, hπ'_inv⟩
  have hstep := h.tvDist_pow_comp_le_mul_of_pow (μ₁ := π') (μ₂ := π) n₀
  rw [hπ'_inv.pow_comp n₀, hπ_inv.pow_comp n₀, Nat.div_self hn₀, pow_one] at hstep
  exact tvDist_eq_zero_iff.mp
    (le_antisymm (by nlinarith [tvDist_nonneg (μ := π') (ν := π)]) tvDist_nonneg)

/-- Banach–Cauchy existence and uniqueness of stationary probability measures under `n₀`-step
global Doeblin minorization. -/
theorem IsDoeblinMinorized.existsUnique_invariant_pow [Nonempty E] {n₀ : ℕ} {ε : ℝ} {ν : Measure E}
    (h : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π :=
  h.isPseudoMinorized.existsUnique_invariant_pow hn₀ hε

end MultiStepMixingAndStationary

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

variable {X : Type*} [MeasurableSpace X]

/-- Positive global pairwise pseudo-minorization witness via `resetMixtureKernel ε ν`. -/
theorem isPseudoMinorized_resetMixtureKernel {ε : ℝ} (hε0 : 0 ≤ ε) (ν : Measure X)
    [IsProbabilityMeasure ν] : IsPseudoMinorized (resetMixtureKernel ε ν) ε (fun _ _ ↦ ν) :=
  (isDoeblinMinorized_resetMixtureKernel hε0 ν).isPseudoMinorized

/-- Positive small-set pairwise pseudo-minorization witness via `resetMixtureKernel ε ν`. -/
theorem isSmallSetPseudoMinorized_resetMixtureKernel {ε : ℝ} (hε0 : 0 ≤ ε) (C : Set X)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    IsSmallSetPseudoMinorized (resetMixtureKernel ε ν) C ε (fun _ _ ↦ ν) :=
  (isSmallSetDoeblinMinorized_resetMixtureKernel hε0 C ν).isSmallSetPseudoMinorized

section MeasurableSingletons

variable [MeasurableSingletonClass X]

/-- `Kernel.id` fails small-set pairwise pseudo-minorization on every nontrivial `C` (`0 < ε`). -/
theorem not_isSmallSetPseudoMinorized_id {C : Set X} (hC : C.Nontrivial) {ε : ℝ} (hε : 0 < ε)
    (ν : X → X → Measure X) : ¬ IsSmallSetPseudoMinorized (Kernel.id : Kernel X X) C ε ν := by
  intro h; obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hC
  have : IsProbabilityMeasure (ν x₀ x₁) := h.isProbabilityMeasure hx₀ hx₁
  have h1 := h.le_apply_right hx₀ hx₁ (measurableSet_singleton x₀)
  rw [Kernel.id_apply, Measure.dirac_apply' x₁ (measurableSet_singleton x₀),
    indicator_of_notMem (mem_singleton_iff.not.mpr hne.symm)] at h1
  have h2 := h.le_apply_left hx₀ hx₁ (measurableSet_singleton x₀).compl
  rw [Kernel.id_apply, Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl,
    indicator_of_notMem (by simp)] at h2
  have hsum : ENNReal.ofReal ε ≤ 0 := by
    calc ENNReal.ofReal ε = ENNReal.ofReal ε * (ν x₀ x₁ {x₀} + ν x₀ x₁ {x₀}ᶜ) := by
          rw [measure_add_measure_compl (measurableSet_singleton x₀), measure_univ, mul_one]
      _ = ENNReal.ofReal ε * ν x₀ x₁ {x₀} + ENNReal.ofReal ε * ν x₀ x₁ {x₀}ᶜ := mul_add _ _ _
      _ ≤ 0 + 0 := add_le_add h1 h2
      _ = 0 := add_zero 0
  exact (ENNReal.ofReal_pos.mpr hε).not_ge hsum

/-- On any nontrivial space with measurable singletons, `Kernel.id` fails global
pairwise pseudo-minorization (`0 < ε`). -/
theorem not_isPseudoMinorized_id [Nontrivial X] {ε : ℝ} (hε : 0 < ε) (ν : X → X → Measure X) :
    ¬ IsPseudoMinorized (Kernel.id : Kernel X X) ε ν := fun h ↦
  not_isSmallSetPseudoMinorized_id nontrivial_univ hε ν h.isSmallSetPseudoMinorized_univ

end MeasurableSingletons

/-- Positive small-set pseudo-minorization witness on any nontrivial measurable space. -/
theorem exists_isSmallSetPseudoMinorized [Nontrivial X] :
    ∃ (κ : Kernel X X) (C : Set X) (ε : ℝ) (ν : X → X → Measure X),
      IsMarkovKernel κ ∧ C.Nontrivial ∧ 0 < ε ∧ ε < 1 ∧ IsSmallSetPseudoMinorized κ C ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨resetMixtureKernel (1 / 2) (Measure.dirac x₀), univ, 1 / 2, fun _ _ ↦ Measure.dirac x₀,
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _, nontrivial_univ,
    by norm_num, by norm_num,
    isSmallSetPseudoMinorized_resetMixtureKernel (by norm_num) univ (Measure.dirac x₀)⟩

/-- Negative small-set pseudo-minorization witness on any nontrivial space with measurable
singletons. -/
theorem exists_not_isSmallSetPseudoMinorized [Nontrivial X] [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (ε : ℝ) (ν : X → X → Measure X),
      IsMarkovKernel κ ∧ C.Nontrivial ∧ 0 < ε ∧ ε ≤ 1 ∧ (∀ x y, IsProbabilityMeasure (ν x y)) ∧
        ¬ IsSmallSetPseudoMinorized κ C ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨Kernel.id, univ, 1 / 2, fun _ _ ↦ Measure.dirac x₀, inferInstance, nontrivial_univ,
    by norm_num, by norm_num, fun _ _ ↦ inferInstance,
    not_isSmallSetPseudoMinorized_id nontrivial_univ (by norm_num) _⟩

/-- Positive global pseudo-minorization witness on any nontrivial measurable space. -/
theorem exists_isPseudoMinorized [Nontrivial X] :
    ∃ (κ : Kernel X X) (ε : ℝ) (ν : X → X → Measure X),
      IsMarkovKernel κ ∧ 0 < ε ∧ ε < 1 ∧ IsPseudoMinorized κ ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨resetMixtureKernel (1 / 2) (Measure.dirac x₀), 1 / 2, fun _ _ ↦ Measure.dirac x₀,
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _, by norm_num, by norm_num,
    isPseudoMinorized_resetMixtureKernel (by norm_num) (Measure.dirac x₀)⟩

/-- Negative global pseudo-minorization witness on any nontrivial space with measurable singletons.
-/
theorem exists_not_isPseudoMinorized [Nontrivial X] [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (ε : ℝ) (ν : X → X → Measure X),
      IsMarkovKernel κ ∧ 0 < ε ∧ ε ≤ 1 ∧ (∀ x y, IsProbabilityMeasure (ν x y)) ∧
        ¬ IsPseudoMinorized κ ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨Kernel.id, 1 / 2, fun _ _ ↦ Measure.dirac x₀, inferInstance, by norm_num, by norm_num,
    fun _ _ ↦ inferInstance, not_isPseudoMinorized_id (by norm_num) _⟩

/-- Concrete positive global pseudo-minorization witness on `Bool`. -/
theorem isPseudoMinorized_resetMixtureKernel_bool {ε : ℝ} (hε0 : 0 ≤ ε) (ν : Measure Bool)
    [IsProbabilityMeasure ν] : IsPseudoMinorized (resetMixtureKernel ε ν) ε (fun _ _ ↦ ν) :=
  isPseudoMinorized_resetMixtureKernel hε0 ν

/-- Concrete negative global pseudo-minorization witness on `Bool`. -/
theorem not_isPseudoMinorized_id_bool {ε : ℝ} (hε : 0 < ε) (ν : Bool → Bool → Measure Bool) :
    ¬ IsPseudoMinorized (Kernel.id : Kernel Bool Bool) ε ν := not_isPseudoMinorized_id hε ν

end Witnesses

end ProbabilityTheory

/-! ### Finite-State Matrix Minorization Formulas -/

namespace Matrix

section RealMatrixFormulas

variable {S : Type*}

/-- **Column infimum** of a real square matrix `P : Matrix S S ℝ` at column `j`: `⨅ i, P i j`. -/
def colInf (P : Matrix S S ℝ) (j : S) : ℝ := ⨅ i, P i j

/-- Definitional unfolding of `Matrix.colInf`. -/
theorem colInf_def (P : Matrix S S ℝ) (j : S) : P.colInf j = ⨅ i, P i j := by rfl

/-- On a finite state space, `P.colInf j ≤ P i j`. -/
theorem colInf_le [Finite S] (P : Matrix S S ℝ) (i j : S) : P.colInf j ≤ P i j :=
  ciInf_le (Set.finite_range (fun i ↦ P i j)).bddBelow i

/-- On a nonempty state space, any column lower bound `c ≤ P i j` yields `c ≤ P.colInf j`. -/
theorem le_colInf [Nonempty S] {P : Matrix S S ℝ} {j : S} {c : ℝ} (h : ∀ i, c ≤ P i j) :
    c ≤ P.colInf j := le_ciInf h

/-- Entrywise nonnegativity implies `0 ≤ P.colInf j` on nonempty `S`. -/
theorem colInf_nonneg [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (j : S) :
    0 ≤ P.colInf j := le_colInf fun i ↦ hP i j

variable [Fintype S]

/-- **Doeblin column-infimum sum** `∑ j, P.colInf j`. -/
def doeblinColSum (P : Matrix S S ℝ) : ℝ := ∑ j, P.colInf j

/-- Definitional unfolding of `Matrix.doeblinColSum`. -/
theorem doeblinColSum_def (P : Matrix S S ℝ) : P.doeblinColSum = ∑ j, P.colInf j := by rfl

/-- Entrywise nonnegativity implies `0 ≤ P.doeblinColSum` on nonempty finite `S`. -/
theorem doeblinColSum_nonneg [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ P.doeblinColSum := Finset.sum_nonneg fun j _ ↦ colInf_nonneg hP j

/-- Entrywise nonnegativity and a strictly positive column imply `0 < P.doeblinColSum`. -/
theorem doeblinColSum_pos_of_exists_pos_col [Nonempty S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∃ j₀, ∀ i, 0 < P i j₀) : 0 < P.doeblinColSum := by
  obtain ⟨j₀, hj₀⟩ := hcol
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ P i j₀) Finset.univ_nonempty
  exact ((hj₀ i₀).trans_le (le_colInf fun i ↦ hi₀ i (Finset.mem_univ i))).trans_le
    (Finset.single_le_sum (fun j _ ↦ colInf_nonneg hP j) (Finset.mem_univ j₀))

/-- **Normalized Doeblin column-infimum distribution** `(P.doeblinColSum)⁻¹ * P.colInf j`. -/
def doeblinColDist (P : Matrix S S ℝ) (j : S) : ℝ := (P.doeblinColSum)⁻¹ * P.colInf j

/-- Definitional unfolding of `Matrix.doeblinColDist`. -/
theorem doeblinColDist_def (P : Matrix S S ℝ) (j : S) :
    P.doeblinColDist j = (P.doeblinColSum)⁻¹ * P.colInf j := by rfl

/-- Entrywise nonnegativity implies `0 ≤ P.doeblinColDist j` on nonempty finite `S`. -/
theorem doeblinColDist_nonneg [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (j : S) :
    0 ≤ P.doeblinColDist j :=
  mul_nonneg (inv_nonneg.mpr (doeblinColSum_nonneg hP)) (colInf_nonneg hP j)

/-- Whenever `0 < P.doeblinColSum`, `∑ j, P.doeblinColDist j = 1`. -/
theorem sum_doeblinColDist {P : Matrix S S ℝ} (hpos : 0 < P.doeblinColSum) :
    ∑ j, P.doeblinColDist j = 1 := by
  simp only [doeblinColDist, ← Finset.mul_sum, ← doeblinColSum_def]; exact inv_mul_cancel₀ hpos.ne'

/-- **Pairwise row overlap** `∑ z, min (P i z) (P j z)` of rows `i` and `j`. -/
def rowOverlap (P : Matrix S S ℝ) (i j : S) : ℝ := ∑ z, min (P i z) (P j z)

/-- Definitional unfolding of `Matrix.rowOverlap`. -/
theorem rowOverlap_def (P : Matrix S S ℝ) (i j : S) :
    P.rowOverlap i j = ∑ z, min (P i z) (P j z) := by rfl

/-- Symmetry of pairwise row overlap. -/
theorem rowOverlap_comm (P : Matrix S S ℝ) (i j : S) : P.rowOverlap i j = P.rowOverlap j i :=
  Finset.sum_congr rfl fun _ _ ↦ min_comm _ _

/-- Entrywise nonnegativity implies `0 ≤ P.rowOverlap i j`. -/
theorem rowOverlap_nonneg {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (i j : S) :
    0 ≤ P.rowOverlap i j := Finset.sum_nonneg fun z _ ↦ le_min (hP i z) (hP j z)

/-- **Pairwise pseudo-minorization constant** `⨅ i, ⨅ j, P.rowOverlap i j`. -/
def pseudoMinorizationConst (P : Matrix S S ℝ) : ℝ := ⨅ i, ⨅ j, P.rowOverlap i j

/-- Definitional unfolding of `Matrix.pseudoMinorizationConst`. -/
theorem pseudoMinorizationConst_def (P : Matrix S S ℝ) :
    P.pseudoMinorizationConst = ⨅ i, ⨅ j, P.rowOverlap i j := by rfl

/-- `P.pseudoMinorizationConst ≤ P.rowOverlap i j` for all `i, j`. -/
theorem pseudoMinorizationConst_le (P : Matrix S S ℝ) (i j : S) :
    P.pseudoMinorizationConst ≤ P.rowOverlap i j :=
  (ciInf_le (Set.finite_range (fun a ↦ ⨅ b, P.rowOverlap a b)).bddBelow i).trans
    (ciInf_le (Set.finite_range (fun b ↦ P.rowOverlap i b)).bddBelow j)

/-- Any uniform lower bound `c ≤ P.rowOverlap i j` implies `c ≤ P.pseudoMinorizationConst`. -/
theorem le_pseudoMinorizationConst [Nonempty S] {P : Matrix S S ℝ} {c : ℝ}
    (h : ∀ i j, c ≤ P.rowOverlap i j) : c ≤ P.pseudoMinorizationConst :=
  le_ciInf fun i ↦ le_ciInf fun j ↦ h i j

/-- Entrywise nonnegativity implies `0 ≤ P.pseudoMinorizationConst` on nonempty finite `S`. -/
theorem pseudoMinorizationConst_nonneg [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ P.pseudoMinorizationConst := le_pseudoMinorizationConst fun i j ↦ rowOverlap_nonneg hP i j

/-- Strictly positive pairwise row overlaps imply `0 < P.pseudoMinorizationConst`. -/
theorem pseudoMinorizationConst_pos_of_pos_overlap [Nonempty S] {P : Matrix S S ℝ}
    (hpos : ∀ i j, 0 < P.rowOverlap i j) : 0 < P.pseudoMinorizationConst := by
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (S × S))
    (fun q ↦ P.rowOverlap q.1 q.2) Finset.univ_nonempty
  exact (hpos p.1 p.2).trans_le
    (le_pseudoMinorizationConst fun i j ↦ hp (i, j) (Finset.mem_univ (i, j)))

/-- **Normalized pairwise pseudo-minorization distribution**
`(P.rowOverlap i j)⁻¹ * min (P i z) (P j z)`. -/
def pseudoMinorizationDist (P : Matrix S S ℝ) (i j z : S) : ℝ :=
  (P.rowOverlap i j)⁻¹ * min (P i z) (P j z)

/-- Definitional unfolding of `Matrix.pseudoMinorizationDist`. -/
theorem pseudoMinorizationDist_def (P : Matrix S S ℝ) (i j z : S) :
    P.pseudoMinorizationDist i j z = (P.rowOverlap i j)⁻¹ * min (P i z) (P j z) := by rfl

/-- Entrywise nonnegativity implies `0 ≤ P.pseudoMinorizationDist i j z`. -/
theorem pseudoMinorizationDist_nonneg {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (i j z : S) :
    0 ≤ P.pseudoMinorizationDist i j z :=
  mul_nonneg (inv_nonneg.mpr (rowOverlap_nonneg hP i j)) (le_min (hP i z) (hP j z))

/-- Whenever `0 < P.rowOverlap i j`, `∑ z, P.pseudoMinorizationDist i j z = 1`. -/
theorem sum_pseudoMinorizationDist {P : Matrix S S ℝ} {i j : S} (hpos : 0 < P.rowOverlap i j) :
    ∑ z, P.pseudoMinorizationDist i j z = 1 := by
  simp only [pseudoMinorizationDist, ← Finset.mul_sum, ← rowOverlap_def]
  exact inv_mul_cancel₀ hpos.ne'

end RealMatrixFormulas

namespace rowStochastic

section Helpers

variable {S : Type*} [Fintype S]

private lemma isProbabilityMeasure_sum_dirac [MeasurableSpace S] {q : S → ℝ} (hq : ∀ z, 0 ≤ q z)
    (hsum : ∑ z, q z = 1) :
    IsProbabilityMeasure (Measure.sum fun z : S ↦ ENNReal.ofReal (q z) • Measure.dirac z) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ .univ, tsum_fintype]
  simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hq z), hsum, ENNReal.ofReal_one]

private lemma real_pow_apply [DecidableEq S] (M : rowStochastic ℝ≥0 S) (n₀ : ℕ) (i j : S) :
    ((M.val.map NNReal.toRealHom ^ n₀) : Matrix S S ℝ) i j = (((M ^ n₀).val i j : ℝ≥0) : ℝ) := by
  rw [← Matrix.map_pow, SubmonoidClass.coe_pow]; rfl

end Helpers

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma sum_dirac_le_apply {q : S → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (M : rowStochastic ℝ≥0 S) (n₀ : ℕ) (i : S)
    (hpt : ∀ z, ε * q z ≤ ((M.val.map NNReal.toRealHom ^ n₀) : Matrix S S ℝ) i z)
    {B : Set S} (hB : MeasurableSet B) :
    ENNReal.ofReal ε * (Measure.sum fun z : S ↦ ENNReal.ofReal (q z) • Measure.dirac z) B ≤
      (toKernel M ^ n₀) i B := by
  classical
  rw [Measure.sum_apply _ hB, tsum_fintype, Finset.mul_sum]
  have hker : (toKernel M ^ n₀) i B =
      ∑ z : S, if z ∈ B then (toKernel M ^ n₀) i {z} else 0 := by
    have hdisj : (B.toFinset : Set S) = B := Set.coe_toFinset B
    rw [← hdisj, ← MeasureTheory.sum_measure_singleton (μ := (toKernel M ^ n₀) i) (s := B.toFinset),
      ← Finset.univ_inter B.toFinset, ← Finset.sum_ite_mem]
    simp only [Finset.mem_coe, Finset.univ_inter]
  rw [hker]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' z hB, indicator_apply,
    Pi.one_apply]
  split_ifs with hz
  · have hkerz : ENNReal.ofReal (((M.val.map NNReal.toRealHom ^ n₀) : Matrix S S ℝ) i z) =
        (toKernel M ^ n₀) i {z} := by
      rw [real_pow_apply, ← toKernel_pow, toKernel_apply_singleton, ENNReal.ofReal_coe_nnreal]
    rw [mul_one, ← ENNReal.ofReal_mul hε0, ← hkerz]
    exact ENNReal.ofReal_le_ofReal (hpt z)
  · simp

/-- **Finite-state Doeblin column-infimum bridge**: when `M.val.map NNReal.toRealHom ^ n₀` has
strictly positive column-infimum sum `ε`, `toKernel M ^ n₀` satisfies global Doeblin minorization
with parameter `ε` and the normalized column-infimum law. -/
theorem isDoeblinMinorized_toKernel_pow_doeblinColSum [Nonempty S] (M : rowStochastic ℝ≥0 S)
    (n₀ : ℕ) (hpos : 0 < (M.val.map NNReal.toRealHom ^ n₀).doeblinColSum) :
    ProbabilityTheory.IsDoeblinMinorized (toKernel M ^ n₀)
      (M.val.map NNReal.toRealHom ^ n₀).doeblinColSum
      (Measure.sum fun z : S ↦
        ENNReal.ofReal ((M.val.map NNReal.toRealHom ^ n₀).doeblinColDist z) • Measure.dirac z) := by
  have hP : ∀ i j, 0 ≤ ((M.val.map NNReal.toRealHom ^ n₀) : Matrix S S ℝ) i j := fun i j ↦ by
    rw [real_pow_apply]; exact NNReal.coe_nonneg _
  refine ProbabilityTheory.isDoeblinMinorized_iff.mpr
    ⟨hpos.le, isProbabilityMeasure_sum_dirac (doeblinColDist_nonneg hP) (sum_doeblinColDist hpos),
      fun i B hB ↦ sum_dirac_le_apply hpos.le M n₀ i (fun z ↦ ?_) hB⟩
  rw [doeblinColDist, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  exact colInf_le _ i z

/-- **Finite-state pairwise pseudo-minorization bridge**: when `M.val.map NNReal.toRealHom ^ n₀`
has strictly positive pairwise row-overlap infimum `ε`, `toKernel M ^ n₀` satisfies global
pairwise pseudo-minorization with parameter `ε` and the normalized pairwise overlap laws. -/
theorem isPseudoMinorized_toKernel_pow_pseudoMinorizationConst
    (M : rowStochastic ℝ≥0 S) (n₀ : ℕ)
    (hpos : 0 < (M.val.map NNReal.toRealHom ^ n₀).pseudoMinorizationConst) :
    ProbabilityTheory.IsPseudoMinorized (toKernel M ^ n₀)
      (M.val.map NNReal.toRealHom ^ n₀).pseudoMinorizationConst
      (fun i j ↦ Measure.sum fun z : S ↦
        ENNReal.ofReal ((M.val.map NNReal.toRealHom ^ n₀).pseudoMinorizationDist i j z) •
          Measure.dirac z) := by
  have hP : ∀ i j, 0 ≤ ((M.val.map NNReal.toRealHom ^ n₀) : Matrix S S ℝ) i j := fun i j ↦ by
    rw [real_pow_apply]; exact NNReal.coe_nonneg _
  have hov : ∀ i j, 0 < (M.val.map NNReal.toRealHom ^ n₀).rowOverlap i j := fun i j ↦
    hpos.trans_le (pseudoMinorizationConst_le _ i j)
  have hmin : ∀ i j z, (M.val.map NNReal.toRealHom ^ n₀).pseudoMinorizationConst *
      (M.val.map NNReal.toRealHom ^ n₀).pseudoMinorizationDist i j z ≤
        min ((M.val.map NNReal.toRealHom ^ n₀) i z) ((M.val.map NNReal.toRealHom ^ n₀) j z) := by
    intro i j z
    have hle : (M.val.map NNReal.toRealHom ^ n₀).pseudoMinorizationConst *
        ((M.val.map NNReal.toRealHom ^ n₀).rowOverlap i j)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hov i j)]; exact pseudoMinorizationConst_le _ i j
    rw [pseudoMinorizationDist, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hle (le_min (hP i z) (hP j z))).trans_eq (one_mul _)
  refine ⟨hpos.le, fun i j ↦ isProbabilityMeasure_sum_dirac (pseudoMinorizationDist_nonneg hP i j)
      (sum_pseudoMinorizationDist (hov i j)), fun i j B hB ↦
    ⟨sum_dirac_le_apply hpos.le M n₀ i (fun z ↦ (hmin i j z).trans (min_le_left _ _)) hB,
     sum_dirac_le_apply hpos.le M n₀ j (fun z ↦ (hmin i j z).trans (min_le_right _ _)) hB⟩⟩

end rowStochastic

end Matrix
