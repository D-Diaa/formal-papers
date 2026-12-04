module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import PaperLib.Analysis.Fourier.RieszProduct
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Wiener's Atom Theorem and Unit-Interval Periodic Fourier Zeros

Harmonic analysis of complex Borel measures on the half-open unit interval `Set.Ico (0 : ℝ) 1` and
periodic zero rigidity for probability measures supported in `[0, 1]`:

1. Fourier–Stieltjes coefficients
   $\widehat{\mu}(n) = \int_{[0, 1)} e^{-2\pi i n x}\,\mathrm{d}\mu(x)$
   (`MeasureTheory.fourierComplexMeasureIco`) for `μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)`, with
   linearity, evaluation at `n = 0` and on Dirac masses, total-variation bounds, positive-measure
   embedding via `SignedMeasure.toComplexMeasure`, and conjugate-phase symmetry.
2. Wiener's atom theorem (`MeasureTheory.tendsto_cesaro_norm_fourierComplexMeasureIco_sq`): for any
   complex Borel measure `μ` on `[0, 1)`, the squared singleton masses `‖μ {x}‖ ^ 2` are summable
   and the Cesàro averages `(2N + 1)⁻¹ ∑_{n=-N}^N ‖fourierComplexMeasureIco μ n‖ ^ 2` converge to
   `∑' x, ‖μ {x}‖ ^ 2` as `N → ∞`, together with the `+2πi n x` sign variant and the atomless
   characterization (`MeasureTheory.forall_complexMeasureIco_singleton_eq_zero_iff_tendsto_cesaro`).
3. Uniqueness of complex Borel measures on `[0, 1)` from their Fourier–Stieltjes coefficients
   (`MeasureTheory.ComplexMeasure.ext_of_fourierComplexMeasureIco`) and classification of periodic
   Fourier zeros of probability measures on `EuclideanSpace ℝ (Fin 1)` supported in `[0, 1]`
   (`MeasureTheory.eq_half_dirac_zero_add_dirac_one_of_periodicZero`).
4. Concrete atomic and atomless examples (Dirac masses on `[0, 1)` with Cesàro limit `‖v‖ ^ 2`,
   Lebesgue measure on `[0, 1)` with Cesàro limit `0`, and the two-point boundary measure
   `2⁻¹ • (δ₀ + δ₁)` realizing the unique periodic zero `1 / 2`).

## Main declarations

* `fourierComplexMeasureIco`, `fourierComplexMeasureIco_def`, `fourierComplexMeasureIco_zero`,
  `fourierComplexMeasureIco_add`, `fourierComplexMeasureIco_sub`, `fourierComplexMeasureIco_smul`,
  `fourierComplexMeasureIco_dirac`, `enorm_fourierComplexMeasureIco_le`,
  `norm_fourierComplexMeasureIco_le`, `fourierComplexMeasureIco_ofMeasure`,
  `integral_posExp_eq_fourierComplexMeasureIco_neg`
* `summable_norm_complexMeasureIco_singleton_sq`, `tsum_norm_complexMeasureIco_singleton_sq_le`,
  `tendsto_cesaro_norm_fourierComplexMeasureIco_sq`,
  `tendsto_cesaro_norm_fourierComplexMeasureIco_neg_sq`,
  `tendsto_cesaro_norm_posExp_complexMeasureIco_sq`,
  `forall_complexMeasureIco_singleton_eq_zero_iff_tendsto_cesaro`,
  `tendsto_cesaro_norm_fourierComplexMeasureIco_dirac_sq`
* `ComplexMeasure.ext_of_fourierComplexMeasureIco`,
  `eq_half_dirac_zero_add_dirac_one_of_periodicZero`,
  `setOf_periodicZero_subset_singleton_half`
* `isProbabilityMeasure_comap_volume_Ico`, `isFiniteMeasure_comap_volume_Ico`,
  `tendsto_cesaro_fourierComplexMeasureIco_dirac_one_third`,
  `fourierComplexMeasureIco_volumeIco_zero`,
  `tendsto_cesaro_fourierComplexMeasureIco_volumeIco`,
  `fourierMeasure_half_dirac_zero_add_dirac_one_periodicZero`,
  `setOf_periodicZero_half_dirac_zero_add_dirac_one`
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace MeasureTheory

/-! ### Section 1: Fourier–Stieltjes coefficients on `[0, 1)` -/

private def expCharIco (n : ℤ) (x : Ico (0 : ℝ) 1) : ℂ :=
  Complex.exp (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I)

private lemma continuous_expCharIco (n : ℤ) : Continuous (expCharIco n) := by
  unfold expCharIco; fun_prop

private lemma norm_expCharIco (n : ℤ) (x : Ico (0 : ℝ) 1) : ‖expCharIco n x‖ = 1 := by
  simpa [expCharIco] using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ)))

private lemma enorm_expCharIco (n : ℤ) (x : Ico (0 : ℝ) 1) : ‖expCharIco n x‖ₑ = 1 := by
  rw [← ofReal_norm, norm_expCharIco, ENNReal.ofReal_one]

private lemma expCharIco_zero (x : Ico (0 : ℝ) 1) : expCharIco 0 x = 1 := by simp [expCharIco]

private lemma expCharIco_neg (n : ℤ) (x : Ico (0 : ℝ) 1) :
    expCharIco (-n) x = star (expCharIco n x) := by
  rw [expCharIco, expCharIco, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma integrable_expCharIco_measure (μ : Measure (Ico (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (n : ℤ) : Integrable (expCharIco n) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_expCharIco n).measurable.aestronglyMeasurable
    (ae_of_all μ fun _ ↦ by simp [norm_expCharIco])

private lemma integrable_expCharIco (μ : ComplexMeasure (Ico (0 : ℝ) 1)) (n : ℤ) :
    μ.Integrable (expCharIco n) :=
  integrable_expCharIco_measure μ.variation n

/-- The `n`-th Fourier–Stieltjes coefficient of a complex Borel measure `μ` on `[0, 1)`:
`fourierComplexMeasureIco μ n = ∫_{[0, 1)} exp (-2πi n x) dμ(x)`. -/
@[expose] def fourierComplexMeasureIco (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) : ℂ :=
  ∫ᵛ x, Complex.exp (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I)
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

theorem fourierComplexMeasureIco_def (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco μ n =
      ∫ᵛ x, Complex.exp (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

private lemma fourierComplexMeasureIco_eq_integral_expCharIco
    (μ : ComplexMeasure (Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco μ n = ∫ᵛ x, expCharIco n x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

@[simp, grind =] theorem fourierComplexMeasureIco_zero_measure (n : ℤ) :
    fourierComplexMeasureIco (0 : ComplexMeasure (Set.Ico (0 : ℝ) 1)) n = 0 := by
  simp [fourierComplexMeasureIco_def]

/-- Addition of complex Borel measures on `[0, 1)` adds their Fourier–Stieltjes coefficients. -/
theorem fourierComplexMeasureIco_add (μ ν : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco (μ + ν) n =
      fourierComplexMeasureIco μ n + fourierComplexMeasureIco ν n :=
  VectorMeasure.integral_add_vectorMeasure (integrable_expCharIco μ n) (integrable_expCharIco ν n)

@[simp, grind =] theorem fourierComplexMeasureIco_neg (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1))
    (n : ℤ) : fourierComplexMeasureIco (-μ) n = -fourierComplexMeasureIco μ n :=
  VectorMeasure.integral_neg_vectorMeasure

/-- Subtraction of complex Borel measures on `[0, 1)` subtracts their Fourier–Stieltjes
coefficients. -/
theorem fourierComplexMeasureIco_sub (μ ν : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco (μ - ν) n =
      fourierComplexMeasureIco μ n - fourierComplexMeasureIco ν n :=
  VectorMeasure.integral_sub_vectorMeasure (integrable_expCharIco μ n) (integrable_expCharIco ν n)

@[simp, grind =] theorem fourierComplexMeasureIco_smul (c : ℂ)
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco (c • μ) n = c * fourierComplexMeasureIco μ n :=
  VectorMeasure.integral_smul_vectorMeasure_mul μ c (expCharIco n)

@[simp, grind =] theorem fourierComplexMeasureIco_real_smul (r : ℝ)
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco (r • μ) n = (r : ℂ) * fourierComplexMeasureIco μ n := by
  rw [fourierComplexMeasureIco_def, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul,
    fourierComplexMeasureIco_def]

@[simp, grind =] theorem fourierComplexMeasureIco_dirac (x : Set.Ico (0 : ℝ) 1) (v : ℂ) (n : ℤ) :
    fourierComplexMeasureIco (VectorMeasure.dirac x v) n =
      Complex.exp (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I) * v := by
  rw [fourierComplexMeasureIco_def, VectorMeasure.integral_dirac]; rfl

/-- At frequency `n = 0`, the Fourier–Stieltjes coefficient equals `μ Set.univ`. -/
@[simp, grind =]
theorem fourierComplexMeasureIco_zero (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    fourierComplexMeasureIco μ 0 = μ Set.univ := by
  rw [fourierComplexMeasureIco_eq_integral_expCharIco,
    show expCharIco 0 = fun _ ↦ (1 : ℂ) from funext expCharIco_zero, VectorMeasure.integral_const]
  simp

/-- Extended-norm bound on Fourier–Stieltjes coefficients by the total variation `μ.variation`. -/
theorem enorm_fourierComplexMeasureIco_le (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    ‖fourierComplexMeasureIco μ n‖ₑ ≤ μ.variation Set.univ := by
  have hvar : (μ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation = μ.variation :=
    VectorMeasure.variation_transpose_eq μ (ContinuousLinearMap.mul ℝ ℂ) fun _ _ ↦ by simp
  calc ‖fourierComplexMeasureIco μ n‖ₑ
      ≤ ∫⁻ x, ‖expCharIco n x‖ₑ ∂(μ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation :=
        MeasureTheory.VectorMeasure.eNorm_integral_le_lintegral_eNorm_transpose
    _ = ∫⁻ _ : Ico (0 : ℝ) 1, 1 ∂μ.variation := by rw [hvar]; simp_rw [enorm_expCharIco]
    _ = μ.variation Set.univ := by simp

/-- Norm bound on Fourier–Stieltjes coefficients by `μ.variation.real Set.univ`. -/
theorem norm_fourierComplexMeasureIco_le (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    ‖fourierComplexMeasureIco μ n‖ ≤ μ.variation.real Set.univ := by
  rw [← toReal_eNorm, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top μ.variation Set.univ)
    (enorm_fourierComplexMeasureIco_le μ n)

private lemma toSignedMeasure_toComplexMeasure_zero_eq_withDensityᵥ_one {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toComplexMeasure 0 = μ.withDensityᵥ (fun _ ↦ (1 : ℂ)) := by
  ext s hs
  rw [SignedMeasure.toComplexMeasure_apply, zero_apply,
    Measure.toSignedMeasure_apply_measurable hs, withDensityᵥ_one_apply hs]; rfl

/-- Bridge from `fourierComplexMeasureIco` on the embedded complex measure
`μ.toSignedMeasure.toComplexMeasure 0` of a finite positive Borel measure `μ` to its Bochner
Fourier integral. -/
theorem fourierComplexMeasureIco_ofMeasure (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (n : ℤ) :
    fourierComplexMeasureIco (μ.toSignedMeasure.toComplexMeasure 0) n =
      ∫ x : Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I) ∂μ := by
  rw [fourierComplexMeasureIco_def, toSignedMeasure_toComplexMeasure_zero_eq_withDensityᵥ_one,
    VectorMeasure.integral_mul_withDensityᵥ_one]

/-- Integrating the conjugate exponential character `exp (+2πi n x)` against `μ` evaluates
`fourierComplexMeasureIco μ (-n)`. -/
theorem integral_posExp_eq_fourierComplexMeasureIco_neg
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    (∫ᵛ x : Set.Ico (0 : ℝ) 1,
      Complex.exp ((2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = fourierComplexMeasureIco μ (-n) := by
  rw [fourierComplexMeasureIco_def]; congr 2 with x; congr 1; push_cast; ring

/-! ### Jordan four-part decomposition for complex measures -/

private def jordanPart {X : Type*} [MeasurableSpace X] (μ : ComplexMeasure X) : Fin 4 → Measure X
  | 0 => (ComplexMeasure.re μ).toJordanDecomposition.posPart
  | 1 => (ComplexMeasure.re μ).toJordanDecomposition.negPart
  | 2 => (ComplexMeasure.im μ).toJordanDecomposition.posPart
  | 3 => (ComplexMeasure.im μ).toJordanDecomposition.negPart

private instance instIsFiniteMeasureJordanPart {X : Type*} [MeasurableSpace X]
    (μ : ComplexMeasure X) (a : Fin 4) : IsFiniteMeasure (jordanPart μ a) := by
  fin_cases a <;> dsimp [jordanPart] <;> infer_instance

private def jordanWeight : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

private lemma complexMeasure_eq_sum_jordanPart {X : Type*} [MeasurableSpace X]
    (μ : ComplexMeasure X) :
    μ = ∑ a : Fin 4, jordanWeight a • ((jordanPart μ a).toSignedMeasure.toComplexMeasure 0) := by
  ext s hs
  have hre := SignedMeasure.apply_eq_posPart_real_sub_negPart_real (ComplexMeasure.re μ) hs
  have him := SignedMeasure.apply_eq_posPart_real_sub_negPart_real (ComplexMeasure.im μ) hs
  rw [Fin.sum_univ_four]
  simp only [add_apply, smul_apply, SignedMeasure.toComplexMeasure_apply, zero_apply, jordanWeight,
    jordanPart, Measure.toSignedMeasure_apply_measurable hs, smul_eq_mul, one_mul, neg_one_mul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    change (ComplexMeasure.re μ) s = _; linarith
  · simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    change (ComplexMeasure.im μ) s = _; linarith

private lemma complexMeasure_singleton_eq_sum_jordanPart {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : ComplexMeasure X) (x : X) :
    μ {x} = ∑ a : Fin 4, jordanWeight a * ((jordanPart μ a).real {x} : ℂ) := by
  conv_lhs => rw [complexMeasure_eq_sum_jordanPart μ]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [add_apply, smul_apply, SignedMeasure.toComplexMeasure_apply, zero_apply,
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x), smul_eq_mul]; rfl

private lemma fourierComplexMeasureIco_eq_sum_jordanPart
    (μ : ComplexMeasure (Ico (0 : ℝ) 1)) (n : ℤ) :
    fourierComplexMeasureIco μ n =
      ∑ a : Fin 4, jordanWeight a * ∫ x, expCharIco n x ∂(jordanPart μ a) := by
  conv_lhs => rw [complexMeasure_eq_sum_jordanPart μ]
  rw [Fin.sum_univ_four, Fin.sum_univ_four, fourierComplexMeasureIco_add,
    fourierComplexMeasureIco_add, fourierComplexMeasureIco_add]
  simp only [fourierComplexMeasureIco_smul, fourierComplexMeasureIco_ofMeasure]; rfl

/-! ### Section 2: Wiener's Atom Theorem -/

private lemma sum_singleton_measureReal_le {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsFiniteMeasure ν] (s : Finset X) :
    ∑ x ∈ s, ν.real {x} ≤ ν.real univ := by
  have hdisj : PairwiseDisjoint (s : Set X) (fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν {x}),
    ← measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
  exact ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _))

private lemma summable_singleton_measureReal {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsFiniteMeasure ν] :
    Summable (fun x : X ↦ ν.real {x}) :=
  summable_of_sum_le (fun _ ↦ measureReal_nonneg) (sum_singleton_measureReal_le ν)

private lemma tsum_singleton_ennreal_ne_top {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsFiniteMeasure ν] :
    (∑' x : X, ν {x}) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ (measure_lt_top ν univ))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hdisj : PairwiseDisjoint (s : Set X) (fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne
  rw [← measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
  exact measure_mono (subset_univ _)

private lemma summable_singleton_measureReal_mul {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    Summable (fun x : X ↦ ν₁.real {x} * ν₂.real {x}) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ ↦ mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) measureReal_nonneg)
    ((summable_singleton_measureReal ν₂).mul_left (ν₁.real univ))

private lemma summable_norm_complexMeasureIco_singleton (μ : ComplexMeasure (Ico (0 : ℝ) 1)) :
    Summable (fun x : Ico (0 : ℝ) 1 ↦ ‖μ {x}‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ VectorMeasure.norm_measure_le_variation)
    (summable_singleton_measureReal μ.variation)

private lemma norm_complexMeasureIco_singleton_sq_le (μ : ComplexMeasure (Ico (0 : ℝ) 1))
    (x : Ico (0 : ℝ) 1) : ‖μ {x}‖ ^ 2 ≤ μ.variation.real univ * ‖μ {x}‖ := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (le_trans VectorMeasure.norm_measure_le_variation (measureReal_mono (subset_univ _)))
    (norm_nonneg _)

/-- For any complex Borel measure `μ` on `[0, 1)`, the family `x ↦ ‖μ {x}‖ ^ 2` of squared
singleton masses is summable. -/
theorem summable_norm_complexMeasureIco_singleton_sq
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    Summable (fun x : Set.Ico (0 : ℝ) 1 ↦ ‖μ {x}‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_complexMeasureIco_singleton_sq_le μ)
    ((summable_norm_complexMeasureIco_singleton μ).mul_left (μ.variation.real univ))

/-- The sum of squared singleton masses of `μ` on `[0, 1)` is bounded by the square of its total
variation. -/
theorem tsum_norm_complexMeasureIco_singleton_sq_le
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    (∑' x : Set.Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2) ≤ (μ.variation.real Set.univ) ^ 2 := by
  have hlin := summable_norm_complexMeasureIco_singleton μ
  have htsum_lin : (∑' x : Ico (0 : ℝ) 1, ‖μ {x}‖) ≤ μ.variation.real univ :=
    (hlin.tsum_le_tsum (fun _ ↦ VectorMeasure.norm_measure_le_variation)
      (summable_singleton_measureReal μ.variation)).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ measureReal_nonneg)
        (sum_singleton_measureReal_le μ.variation))
  calc (∑' x : Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2)
      ≤ ∑' x : Ico (0 : ℝ) 1, μ.variation.real univ * ‖μ {x}‖ :=
        (summable_norm_complexMeasureIco_singleton_sq μ).tsum_le_tsum
          (norm_complexMeasureIco_singleton_sq_le μ) (hlin.mul_left _)
    _ = μ.variation.real univ * ∑' x : Ico (0 : ℝ) 1, ‖μ {x}‖ := tsum_mul_left
    _ ≤ μ.variation.real univ * μ.variation.real univ :=
        mul_le_mul_of_nonneg_left htsum_lin measureReal_nonneg
    _ = (μ.variation.real univ) ^ 2 := (sq _).symm

private lemma prod_measureReal_diagonal (ν₁ ν₂ : Measure (Ico (0 : ℝ) 1))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    (ν₁.prod ν₂).real (diagonal (Ico (0 : ℝ) 1)) =
      ∑' x : Ico (0 : ℝ) 1, ν₁.real {x} * ν₂.real {x} := by
  have hdiag : (ν₁.prod ν₂) (diagonal (Ico (0 : ℝ) 1)) =
      ∑' x : Ico (0 : ℝ) 1, ν₁ {x} * ν₂ {x} := by
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    have hpre : (fun x : Ico (0 : ℝ) 1 ↦ ν₂ (Prod.mk x ⁻¹' diagonal _)) = fun x ↦ ν₂ {x} := by
      ext x; congr 1; ext y; simp [mem_diagonal_iff, eq_comm]
    rw [hpre]
    let A : Set (Ico (0 : ℝ) 1) := Function.support (fun x : Ico (0 : ℝ) 1 ↦ ν₂ {x})
    have hA : A.Countable := Summable.countable_support_ennreal (tsum_singleton_ennreal_ne_top ν₂)
    rw [← lintegral_add_compl (fun x ↦ ν₂ {x}) hA.measurableSet,
      setLIntegral_congr_fun hA.measurableSet.compl
        (fun x hx ↦ by simpa [A, Function.mem_support] using hx)]
    simp only [lintegral_zero, add_zero, lintegral_countable _ hA]
    rw [show (fun a : A ↦ ν₂ {a.1} * ν₁ {a.1}) = fun a : A ↦ ν₁ {a.1} * ν₂ {a.1} from
      funext fun _ ↦ mul_comm _ _, tsum_subtype A (fun x ↦ ν₁ {x} * ν₂ {x})]
    congr 1 with x
    by_cases hx : x ∈ A
    · simp [hx]
    · have hx0 : ν₂ {x} = 0 := by simpa [A, Function.mem_support] using hx
      simp [hx, hx0]
  have hofReal : ENNReal.ofReal (∑' x : Ico (0 : ℝ) 1, ν₁.real {x} * ν₂.real {x}) =
      (ν₁.prod ν₂) (diagonal (Ico (0 : ℝ) 1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      (summable_singleton_measureReal_mul ν₁ ν₂), hdiag]
    congr 1 with x
    rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν₁ {x}), ENNReal.ofReal_toReal (measure_ne_top ν₂ {x})]
  rw [Measure.real, ← hofReal,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)]

private def wienerKernel (N : ℕ) (p : Ico (0 : ℝ) 1 × Ico (0 : ℝ) 1) : ℂ :=
  ((2 * (N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), expCharIco n p.1 * star (expCharIco n p.2)

private lemma continuous_finsetSum_complex {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_wienerKernel (N : ℕ) : Continuous (wienerKernel N) :=
  continuous_const.mul <| continuous_finsetSum_complex _ _ fun n _ ↦
    ((continuous_expCharIco n).comp continuous_fst).mul
      (continuous_star.comp ((continuous_expCharIco n).comp continuous_snd))

private lemma image_shiftIdx_eq_Icc (N : ℕ) :
    (Finset.range (2 * N + 1)).image (fun k : ℕ ↦ (k : ℤ) - (N : ℤ)) =
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨k, _, _⟩ ↦ by omega, fun hm ↦ ⟨(m + (N : ℤ)).toNat, by omega, by omega⟩⟩

private lemma card_Icc_neg_int (N : ℕ) : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [← image_shiftIdx_eq_Icc N,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

private lemma norm_wienerKernel_le_one (N : ℕ) (p : Ico (0 : ℝ) 1 × Ico (0 : ℝ) 1) :
    ‖wienerKernel N p‖ ≤ 1 := by
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [wienerKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc (2 * (N : ℝ) + 1)⁻¹ *
        ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), expCharIco n p.1 * star (expCharIco n p.2)‖
      ≤ (2 * (N : ℝ) + 1)⁻¹ *
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖expCharIco n p.1 * star (expCharIco n p.2)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ = (2 * (N : ℝ) + 1)⁻¹ * ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) := by
        simp [norm_expCharIco]
    _ = 1 := by rw [card_Icc_neg_int]; push_cast; exact inv_mul_cancel₀ hpos.ne'

private lemma wienerKernel_diag (N : ℕ) (x : Ico (0 : ℝ) 1) : wienerKernel N (x, x) = 1 := by
  have hpos : ((2 * (N : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hterm : ∀ n : ℤ, expCharIco n x * star (expCharIco n x) = 1 := fun n ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_expCharIco]; simp
  simp only [wienerKernel, hterm, Finset.sum_const, card_Icc_neg_int, nsmul_eq_mul, mul_one]
  rw [show (((2 * N + 1 : ℕ) : ℂ)) = ((2 * (N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
  exact inv_mul_cancel₀ hpos

private lemma exp_neg_two_pi_I_ne_one_of_mem_Ioo {t : ℝ} (ht_ne : t ≠ 0)
    (ht_gt : -1 < t) (ht_lt : t < 1) :
    Complex.exp (-(2 * Real.pi * t : ℝ) * Complex.I) ≠ 1 := by
  intro h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : (-(t : ℂ)) * (2 * Real.pi * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination (norm := (push_cast; ring)) hm
  have htm : -t = (m : ℝ) := by simpa using congrArg Complex.re (mul_right_cancel₀ h2pi hmul)
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
  have hm_lt : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero] at htm; exact ht_ne (by linarith)

private lemma tendsto_wienerKernel_of_ne {p : Ico (0 : ℝ) 1 × Ico (0 : ℝ) 1} (hne : p.1 ≠ p.2) :
    Tendsto (fun N : ℕ ↦ wienerKernel N p) atTop (𝓝 0) := by
  let t : ℝ := p.1.1 - p.2.1
  have ht_ne : t ≠ 0 := sub_ne_zero.mpr fun hv ↦ hne (Subtype.ext hv)
  let z : ℂ := Complex.exp (-(2 * Real.pi * t : ℝ) * Complex.I)
  have hz_ne : z ≠ 1 :=
    exp_neg_two_pi_I_ne_one_of_mem_Ioo ht_ne (by linarith [p.1.2.1, p.2.2.2])
      (by linarith [p.1.2.2, p.2.2.1])
  have hz_norm : ‖z‖ = 1 := by simpa [z] using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * t))
  have hz_sub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  have hbound : ∀ N : ℕ, ‖wienerKernel N p‖ ≤ (2 / ‖z - 1‖) * (2 * (N : ℝ) + 1)⁻¹ := fun N ↦ by
    have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hsum : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), expCharIco n p.1 * star (expCharIco n p.2)) =
        Complex.exp ((2 * Real.pi * (N : ℝ) * t : ℝ) * Complex.I) *
          ((z ^ (2 * N + 1) - 1) / (z - 1)) := by
      rw [← image_shiftIdx_eq_Icc N, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
        ← geom_sum_eq hz_ne (2 * N + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [expCharIco, ← expCharIco_neg, expCharIco, ← Complex.exp_add]
      dsimp only [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; simp only [t]; push_cast; ring
    rw [wienerKernel, hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, mul_comm]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hz_sub_pos.le)
      (inv_nonneg.mpr hpos.le)
    calc ‖z ^ (2 * N + 1) - 1‖ ≤ ‖z ^ (2 * N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
  have htend_inv : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  exact squeeze_zero_norm hbound (by simpa using htend_inv.const_mul (2 / ‖z - 1‖))

private lemma tendsto_wienerKernel (p : Ico (0 : ℝ) 1 × Ico (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ wienerKernel N p) atTop
      (𝓝 ((diagonal (Ico (0 : ℝ) 1)).indicator (fun _ ↦ (1 : ℂ)) p)) := by
  by_cases hp : p.1 = p.2
  · have heq : (fun N : ℕ ↦ wienerKernel N p) = fun _ ↦ (1 : ℂ) := by
      ext N; cases p with | mk x y => dsimp at hp; subst hp; exact wienerKernel_diag N x
    rw [indicator_of_mem (hp : p ∈ diagonal _), heq]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem (hp : p ∉ diagonal _)]
    exact tendsto_wienerKernel_of_ne hp

private lemma tendsto_cesaro_pair_measure (ν₁ ν₂ : Measure (Ico (0 : ℝ) 1))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    Tendsto
      (fun N : ℕ ↦ ((2 * (N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (∫ x, expCharIco n x ∂ν₁) * star (∫ y, expCharIco n y ∂ν₂))
      atTop (𝓝 (((∑' x : Ico (0 : ℝ) 1, ν₁.real {x} * ν₂.real {x} : ℝ) : ℂ))) := by
  have hfub : ∀ N : ℕ, ((2 * (N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (∫ x, expCharIco n x ∂ν₁) * star (∫ y, expCharIco n y ∂ν₂)) =
      ∫ p, wienerKernel N p ∂(ν₁.prod ν₂) := fun N ↦ by
    have hprod : ∀ n : ℤ,
        (∫ x, expCharIco n x ∂ν₁) * star (∫ y, expCharIco n y ∂ν₂) =
          ∫ p, expCharIco n p.1 * star (expCharIco n p.2) ∂(ν₁.prod ν₂) := fun n ↦ by
      rw [Complex.star_def, ← integral_conj]
      simpa only [Complex.star_def] using
        (integral_prod_mul (μ := ν₁) (ν := ν₂) (expCharIco n)
          (fun y ↦ star (expCharIco n y))).symm
    have hint : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Integrable (fun p : Ico (0 : ℝ) 1 × Ico (0 : ℝ) 1 ↦
          expCharIco n p.1 * star (expCharIco n p.2)) (ν₁.prod ν₂) := fun n _ ↦
      (integrable_const (1 : ℝ)).mono'
        (((continuous_expCharIco n).comp continuous_fst).mul
          (continuous_star.comp ((continuous_expCharIco n).comp
            continuous_snd))).measurable.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [norm_expCharIco])
    simp_rw [hprod]; rw [← integral_finsetSum _ hint, ← integral_const_mul]; rfl
  have hint_diag : ∫ p, (diagonal (Ico (0 : ℝ) 1)).indicator (fun _ ↦ (1 : ℂ)) p
      ∂(ν₁.prod ν₂) = (((∑' x : Ico (0 : ℝ) 1, ν₁.real {x} * ν₂.real {x} : ℝ) : ℂ)) := by
    rw [integral_indicator_const _ isClosed_diagonal.measurableSet, Complex.real_smul, mul_one,
      prod_measureReal_diagonal]
  simp_rw [hfub, ← hint_diag]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (continuous_wienerKernel N).measurable.aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun N ↦ ae_of_all _ (norm_wienerKernel_le_one N))
    (ae_of_all _ tendsto_wienerKernel)

private lemma tendsto_finsetSum_atTop {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℂ) (L : ι → ℂ)
    (hFL : ∀ i ∈ s, Tendsto (F i) atTop (𝓝 (L i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, F i N) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hFL i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hFL j (Finset.mem_insert_of_mem hj))

private lemma ofReal_norm_sq_sum_mul (w z : Fin 4 → ℂ) :
    ((‖∑ a : Fin 4, w a * z a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : Fin 4, ∑ b : Fin 4, (w a * star (w b)) * (z a * star (z b)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [star_mul']; ring

private lemma mul_sum_sum_fin4 (c : ℂ) (s : Finset ℤ) (w : Fin 4 → Fin 4 → ℂ)
    (f : Fin 4 → Fin 4 → ℤ → ℂ) :
    c * (∑ n ∈ s, ∑ a : Fin 4, ∑ b : Fin 4, w a b * f a b n) =
      ∑ a : Fin 4, ∑ b : Fin 4, w a b * (c * ∑ n ∈ s, f a b n) := by
  simp only [Fin.sum_univ_four, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- **Wiener's Atom Theorem.** For any complex Borel measure `μ` on `Set.Ico (0 : ℝ) 1`, the
Cesàro averages of `‖fourierComplexMeasureIco μ n‖ ^ 2` over `[-N, N]` converge as `N → ∞` to the
sum of squared singleton masses `∑' x, ‖μ {x}‖ ^ 2`. -/
theorem tendsto_cesaro_norm_fourierComplexMeasureIco_sq
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    Tendsto
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierComplexMeasureIco μ n‖ ^ 2)
      atTop (𝓝 (∑' x : Set.Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2)) := by
  have hcomplex : Tendsto
      (fun N : ℕ ↦ (((2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierComplexMeasureIco μ n‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 (((∑' x : Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2 : ℝ) : ℂ))) := by
    have hexp : (fun N : ℕ ↦ (((2 * (N : ℝ) + 1)⁻¹ *
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierComplexMeasureIco μ n‖ ^ 2 : ℝ) : ℂ)) =
        fun N : ℕ ↦ ∑ a : Fin 4, ∑ b : Fin 4,
          (jordanWeight a * star (jordanWeight b)) *
            (((2 * (N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
              ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (∫ x, expCharIco n x ∂(jordanPart μ a)) *
                  star (∫ y, expCharIco n y ∂(jordanPart μ b))) := by
      ext N; rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
      simp_rw [fourierComplexMeasureIco_eq_sum_jordanPart μ, ofReal_norm_sq_sum_mul]
      exact mul_sum_sum_fin4 _ _ _ _
    have hlim_eq : (∑ a : Fin 4, ∑ b : Fin 4,
          (jordanWeight a * star (jordanWeight b)) *
            (((∑' x : Ico (0 : ℝ) 1,
              (jordanPart μ a).real {x} * (jordanPart μ b).real {x} : ℝ) : ℂ))) =
        (((∑' x : Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2 : ℝ) : ℂ)) := by
      have hsum_ab : ∀ a b : Fin 4, Summable (fun x : Ico (0 : ℝ) 1 ↦
          (jordanWeight a * star (jordanWeight b)) *
            (((jordanPart μ a).real {x} * (jordanPart μ b).real {x} : ℝ) : ℂ)) := fun a b ↦
        (Complex.ofRealCLM.summable
          (summable_singleton_measureReal_mul (jordanPart μ a) (jordanPart μ b))).mul_left _
      have hpull : ∀ a b : Fin 4,
          (jordanWeight a * star (jordanWeight b)) *
            (((∑' x : Ico (0 : ℝ) 1,
              (jordanPart μ a).real {x} * (jordanPart μ b).real {x} : ℝ) : ℂ)) =
          ∑' x : Ico (0 : ℝ) 1,
            (jordanWeight a * star (jordanWeight b)) *
              (((jordanPart μ a).real {x} * (jordanPart μ b).real {x} : ℝ) : ℂ) :=
        fun _ _ ↦ by rw [Complex.ofReal_tsum, ← tsum_mul_left]
      simp_rw [hpull]
      have hsum_b : ∀ a : Fin 4, Summable (fun x : Ico (0 : ℝ) 1 ↦ ∑ b : Fin 4,
          (jordanWeight a * star (jordanWeight b)) *
            (((jordanPart μ a).real {x} * (jordanPart μ b).real {x} : ℝ) : ℂ)) :=
        fun a ↦ summable_sum fun b _ ↦ hsum_ab a b
      simp_rw [← Summable.tsum_finsetSum (fun b _ ↦ hsum_ab _ b)]
      rw [← Summable.tsum_finsetSum (fun a _ ↦ hsum_b a), Complex.ofReal_tsum]
      congr 1 with x
      rw [complexMeasure_singleton_eq_sum_jordanPart μ x, ofReal_norm_sq_sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
    rw [hexp, ← hlim_eq]
    refine tendsto_finsetSum_atTop Finset.univ _ _ fun a _ ↦ ?_
    refine tendsto_finsetSum_atTop Finset.univ _ _ fun b _ ↦ ?_
    exact (tendsto_cesaro_pair_measure (jordanPart μ a) (jordanPart μ b)).const_mul _
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
  rw [Complex.ofReal_re] at hre
  exact hre.congr fun _ ↦ Complex.ofReal_re _

private lemma sum_Icc_neg_comp (N : ℕ) (g : ℤ → ℝ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (-n)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n := by
  have himg : (Finset.Icc (-(N : ℤ)) (N : ℤ)).image Neg.neg = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    ext m; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨k, _, _⟩ ↦ by omega, fun hm ↦ ⟨-m, by omega, neg_neg m⟩⟩
  conv_rhs => rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]

/-- Frequency-reflected variant of Wiener's atom theorem (`n ↦ -n`). -/
theorem tendsto_cesaro_norm_fourierComplexMeasureIco_neg_sq
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    Tendsto
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierComplexMeasureIco μ (-n)‖ ^ 2)
      atTop (𝓝 (∑' x : Set.Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2)) := by
  simpa only [sum_Icc_neg_comp _ (fun n ↦ ‖fourierComplexMeasureIco μ n‖ ^ 2)] using
    tendsto_cesaro_norm_fourierComplexMeasureIco_sq μ

/-- Conjugate-sign (`+2πi n x`) formulation of Wiener's atom theorem on `Set.Ico (0 : ℝ) 1`. -/
theorem tendsto_cesaro_norm_posExp_complexMeasureIco_sq
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    Tendsto
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖∫ᵛ x : Set.Ico (0 : ℝ) 1,
            Complex.exp ((2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I)
              ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ^ 2)
      atTop (𝓝 (∑' x : Set.Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2)) := by
  simpa only [integral_posExp_eq_fourierComplexMeasureIco_neg] using
    tendsto_cesaro_norm_fourierComplexMeasureIco_neg_sq μ

/-- A complex Borel measure `μ` on `[0, 1)` is atomless (`∀ x, μ {x} = 0`) if and only if the
Cesàro averages of `‖fourierComplexMeasureIco μ n‖ ^ 2` converge to `0`. -/
theorem forall_complexMeasureIco_singleton_eq_zero_iff_tendsto_cesaro
    (μ : ComplexMeasure (Set.Ico (0 : ℝ) 1)) :
    (∀ x : Set.Ico (0 : ℝ) 1, μ {x} = 0) ↔
      Tendsto
        (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierComplexMeasureIco μ n‖ ^ 2)
        atTop (𝓝 0) := by
  have hlim := tendsto_cesaro_norm_fourierComplexMeasureIco_sq μ
  have hsum := summable_norm_complexMeasureIco_singleton_sq μ
  constructor
  · intro h0
    have htsum : (∑' x : Ico (0 : ℝ) 1, ‖μ {x}‖ ^ 2) = 0 := by simp [h0]
    rwa [htsum] at hlim
  · intro ht0 x
    have htsum : (∑' y : Ico (0 : ℝ) 1, ‖μ {y}‖ ^ 2) = 0 := tendsto_nhds_unique hlim ht0
    have hx_le : ‖μ {x}‖ ^ 2 ≤ ∑' y : Ico (0 : ℝ) 1, ‖μ {y}‖ ^ 2 := by
      simpa using hsum.sum_le_tsum ({x} : Finset (Ico (0 : ℝ) 1)) (fun _ _ ↦ sq_nonneg _)
    rw [htsum] at hx_le
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx_le (sq_nonneg _)))

/-- For any Dirac complex measure `VectorMeasure.dirac x v` on `[0, 1)`, the Cesàro averages of
`‖fourierComplexMeasureIco (VectorMeasure.dirac x v) n‖ ^ 2` converge to `‖v‖ ^ 2`. -/
theorem tendsto_cesaro_norm_fourierComplexMeasureIco_dirac_sq
    (x : Set.Ico (0 : ℝ) 1) (v : ℂ) :
    Tendsto
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖fourierComplexMeasureIco (VectorMeasure.dirac x v) n‖ ^ 2)
      atTop (𝓝 (‖v‖ ^ 2)) := by
  have hconst :
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖fourierComplexMeasureIco (VectorMeasure.dirac x v) n‖ ^ 2) =
      fun _ ↦ ‖v‖ ^ 2 := by
    ext N
    have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hnorm : ∀ n : ℤ,
        ‖fourierComplexMeasureIco (VectorMeasure.dirac x v) n‖ = ‖v‖ := fun n ↦ by
      have hexp :
          ‖Complex.exp (-(2 * Real.pi * (n : ℝ) * (x.1 : ℝ) : ℝ) * Complex.I)‖ = 1 :=
        norm_expCharIco n x
      rw [fourierComplexMeasureIco_dirac, norm_mul, hexp, one_mul]
    simp_rw [hnorm]
    rw [Finset.sum_const, card_Icc_neg_int, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hpos.ne', one_mul]
  rw [hconst]
  exact tendsto_const_nhds

/-! ### Section 3: Fourier–Stieltjes Uniqueness and Unit-Interval Periodic Zeros -/

private def measurableEquivIco01AddCircle : Ico (0 : ℝ) 1 ≃ᵐ AddCircle (1 : ℝ) where
  toFun x := (x.1 : AddCircle (1 : ℝ))
  invFun t := ⟨(AddCircle.equivIco (1 : ℝ) 0 t).1, (AddCircle.equivIco (1 : ℝ) 0 t).2.1,
    by linarith [(AddCircle.equivIco (1 : ℝ) 0 t).2.2]⟩
  left_inv x := Subtype.ext <|
    congrArg (Subtype.val : Ico (0 : ℝ) (0 + 1) → ℝ)
      (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) ⟨x.2.1, by linarith [x.2.2]⟩)
  right_inv t := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply t
  measurable_toFun := AddCircle.measurable_mk'.comp measurable_subtype_coe
  measurable_invFun :=
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).subtype_mk

private lemma fourier_neg_measurableEquivIco01AddCircle (n : ℤ) (x : Ico (0 : ℝ) 1) :
    fourier (-n) (measurableEquivIco01AddCircle x) = expCharIco n x := by
  change fourier (-n) (x.1 : AddCircle (1 : ℝ)) = expCharIco n x
  rw [fourier_coe_apply, expCharIco]; congr 1; push_cast; ring

private lemma signedMeasure_toComplexMeasure_zero_decomp (σ : SignedMeasure (Ico (0 : ℝ) 1)) :
    σ.toComplexMeasure 0 =
      σ.toJordanDecomposition.posPart.toSignedMeasure.toComplexMeasure 0 -
        σ.toJordanDecomposition.negPart.toSignedMeasure.toComplexMeasure 0 := by
  ext s hs
  have hsub := SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ hs
  rw [sub_apply, SignedMeasure.toComplexMeasure_apply, SignedMeasure.toComplexMeasure_apply,
    SignedMeasure.toComplexMeasure_apply, zero_apply,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs]
  apply Complex.ext <;> simp [hsub]

private lemma signedMeasure_eq_zero_of_fourierComplexMeasureIco_eq_zero
    {σ : SignedMeasure (Ico (0 : ℝ) 1)}
    (h : ∀ n : ℤ, fourierComplexMeasureIco (σ.toComplexMeasure 0) n = 0) : σ = 0 := by
  set j := σ.toJordanDecomposition
  have hint_eq : ∀ n : ℤ, ∫ x, expCharIco n x ∂j.posPart = ∫ x, expCharIco n x ∂j.negPart := by
    intro n; have hn := h n
    rwa [signedMeasure_toComplexMeasure_zero_decomp σ, fourierComplexMeasureIco_sub,
      fourierComplexMeasureIco_ofMeasure, fourierComplexMeasureIco_ofMeasure, sub_eq_zero] at hn
  let e := measurableEquivIco01AddCircle
  have hmap : j.posPart.map e = j.negPart.map e := by
    refine Measure.ext_of_fourierCoeff_eq fun q ↦ ?_
    rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
    dsimp only [e]; simp_rw [fourier_neg_measurableEquivIco01AddCircle]; exact hint_eq q
  have hpos_neg : j.posPart = j.negPart := by
    calc j.posPart = (j.posPart.map e).map e.symm := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      _ = (j.negPart.map e).map e.symm := by rw [hmap]
      _ = j.negPart := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  calc σ = j.toSignedMeasure := σ.toSignedMeasure_toJordanDecomposition.symm
    _ = 0 := by simp [JordanDecomposition.toSignedMeasure, hpos_neg]

private lemma star_fourierComplexMeasureIco_signed (σ : SignedMeasure (Ico (0 : ℝ) 1)) (n : ℤ) :
    star (fourierComplexMeasureIco (σ.toComplexMeasure 0) (-n)) =
      fourierComplexMeasureIco (σ.toComplexMeasure 0) n := by
  set j := σ.toJordanDecomposition
  rw [signedMeasure_toComplexMeasure_zero_decomp σ, fourierComplexMeasureIco_sub,
    fourierComplexMeasureIco_sub, fourierComplexMeasureIco_ofMeasure,
    fourierComplexMeasureIco_ofMeasure, fourierComplexMeasureIco_ofMeasure,
    fourierComplexMeasureIco_ofMeasure, star_sub]
  have hconj : ∀ ν : Measure (Ico (0 : ℝ) 1),
      star (∫ x, expCharIco (-n) x ∂ν) = ∫ x, expCharIco n x ∂ν := fun ν ↦ by
    simp_rw [expCharIco_neg, Complex.star_def, ← integral_conj, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  exact congrArg₂ Sub.sub (hconj j.posPart) (hconj j.negPart)

private lemma complexMeasure_eq_zero_of_fourierComplexMeasureIco_eq_zero
    {η : ComplexMeasure (Ico (0 : ℝ) 1)}
    (h : ∀ n : ℤ, fourierComplexMeasureIco η n = 0) : η = 0 := by
  let σ₁ := (ComplexMeasure.re η).toComplexMeasure 0
  let σ₂ := (ComplexMeasure.im η).toComplexMeasure 0
  have hsplit : η = σ₁ + Complex.I • σ₂ := by
    ext s hs
    change η s = ((ComplexMeasure.re η).toComplexMeasure 0 +
      Complex.I • (ComplexMeasure.im η).toComplexMeasure 0) s
    rw [add_apply, smul_apply, SignedMeasure.toComplexMeasure_apply,
      SignedMeasure.toComplexMeasure_apply, zero_apply, smul_eq_mul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul]
      change (ComplexMeasure.re η) s = _; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul]
      change (ComplexMeasure.im η) s = _; ring
  have h1 : ∀ n : ℤ, fourierComplexMeasureIco σ₁ n + Complex.I * fourierComplexMeasureIco σ₂ n =
      0 := fun n ↦ by
    have hn := h n; rwa [hsplit, fourierComplexMeasureIco_add, fourierComplexMeasureIco_smul] at hn
  have h2 : ∀ n : ℤ, fourierComplexMeasureIco σ₁ n - Complex.I * fourierComplexMeasureIco σ₂ n =
      0 := fun n ↦ by
    have hn := congrArg star (h1 (-n))
    rw [star_zero, star_add, star_mul, star_fourierComplexMeasureIco_signed,
      star_fourierComplexMeasureIco_signed, Complex.star_def, Complex.conj_I] at hn
    dsimp only [σ₁, σ₂]; linear_combination hn
  have hre0 : ComplexMeasure.re η = 0 :=
    signedMeasure_eq_zero_of_fourierComplexMeasureIco_eq_zero fun n ↦
      (mul_eq_zero.mp (by linear_combination h1 n + h2 n :
        (2 : ℂ) * fourierComplexMeasureIco σ₁ n = 0)).resolve_left two_ne_zero
  have him0 : ComplexMeasure.im η = 0 :=
    signedMeasure_eq_zero_of_fourierComplexMeasureIco_eq_zero fun n ↦
      (mul_eq_zero.mp (by linear_combination h1 n - h2 n :
        (2 * Complex.I : ℂ) * fourierComplexMeasureIco σ₂ n = 0)).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [hsplit]; ext s hs; rw [add_apply, smul_apply, zero_apply]
  simp only [σ₁, σ₂, hre0, him0, SignedMeasure.toComplexMeasure_apply, zero_apply, smul_eq_mul]
  apply Complex.ext <;> simp

/-- **Fourier–Stieltjes Uniqueness on `[0, 1)`.** Two complex Borel measures on `Set.Ico (0 : ℝ) 1`
with equal Fourier–Stieltjes coefficients at all integer frequencies are equal. -/
theorem ComplexMeasure.ext_of_fourierComplexMeasureIco {μ ν : ComplexMeasure (Set.Ico (0 : ℝ) 1)}
    (h : ∀ n : ℤ, fourierComplexMeasureIco μ n = fourierComplexMeasureIco ν n) : μ = ν :=
  sub_eq_zero.mp <| complexMeasure_eq_zero_of_fourierComplexMeasureIco_eq_zero fun n ↦ by
    rw [fourierComplexMeasureIco_sub, h n, sub_self]

private lemma single_zero_eq_zero : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma inner_single_zero (a b : ℝ) :
    inner ℝ (EuclideanSpace.single (0 : Fin 1) a) (EuclideanSpace.single (0 : Fin 1) b) =
      a * b := by
  rw [EuclideanSpace.inner_single_left]; simp

private def homeoFin1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; rw [Fin.eq_zero i]; simp
  right_inv t := by simp
  continuous_toFun := PiLp.continuous_apply 2 _ 0
  continuous_invFun := by
    rw [show (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
      fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
        ext t i; rw [Fin.eq_zero i]; simp]
    exact continuous_id.smul continuous_const

private def inclIco (t : Ico (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 t.1

private lemma measurableEmbedding_inclIco : MeasurableEmbedding inclIco :=
  homeoFin1.symm.isClosedEmbedding.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe measurableSet_Ico)

private instance instIsFiniteMeasureComapInclIco (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsFiniteMeasure μ] : IsFiniteMeasure (Measure.comap inclIco μ) :=
  ⟨by rw [measurableEmbedding_inclIco.comap_apply]
      exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top μ _)⟩

private def phaseIco (ξ : ℝ) (t : Ico (0 : ℝ) 1) : ℂ :=
  Complex.exp (-(2 * Real.pi * ξ * (t.1 : ℝ) : ℝ) * Complex.I)

private lemma integrable_phaseIco (ν : Measure (Ico (0 : ℝ) 1)) [IsFiniteMeasure ν] (ξ : ℝ) :
    Integrable (phaseIco ξ) ν :=
  (integrable_const (1 : ℝ)).mono'
    (by unfold phaseIco; fun_prop : Continuous (phaseIco ξ)).measurable.aestronglyMeasurable
    (ae_of_all ν fun t ↦ by
      simpa [phaseIco] using (Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * ξ * t.1))).le)

private def foldedIcoMeasure (μ : Measure (EuclideanSpace ℝ (Fin 1))) (ξ : ℝ) :
    ComplexMeasure (Ico (0 : ℝ) 1) :=
  (Measure.comap inclIco μ).withDensityᵥ (phaseIco ξ) +
    VectorMeasure.dirac ⟨0, by norm_num⟩
      (Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) *
        (μ.real {EuclideanSpace.single 0 1} : ℂ))

private lemma setOf_mem_Icc_eq_union :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} =
      {x | x 0 ∈ Ico (0 : ℝ) 1} ∪ {EuclideanSpace.single 0 1} := by
  ext x; simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_Ico, mem_singleton_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le h1 with hlt | heq
    · exact Or.inl ⟨h0, hlt⟩
    · right; ext i; rw [Fin.eq_zero i]; simp [heq]
  · rintro (⟨h0, hlt⟩ | rfl); exacts [⟨h0, hlt.le⟩, by simp]

private lemma fourierComplexMeasureIco_foldedIcoMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ {x | x 0 ∈ Icc (0 : ℝ) 1}) (ξ : ℝ) (k : ℤ) :
    fourierComplexMeasureIco (foldedIcoMeasure μ ξ) k =
      fourierMeasure μ (EuclideanSpace.single 0 (ξ + (k : ℝ))) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let S_Icc : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let S_Ico : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (0 : ℝ) 1}
  let ξk : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ξ + (k : ℝ))
  have hS_Icc_meas : MeasurableSet S_Icc :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hrange_incl : range inclIco = S_Ico := by
    ext x; simp only [inclIco, mem_range, S_Ico, mem_ofPred_eq]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ by simp, fun hx ↦ ⟨⟨x 0, hx⟩, by ext i; rw [Fin.eq_zero i]; simp⟩⟩
  have hcompl_zero : μ S_Iccᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
  have hdisj : Disjoint S_Ico {e₁} := disjoint_singleton_right.mpr fun h ↦ by simp [S_Ico, e₁] at h
  rw [foldedIcoMeasure, fourierComplexMeasureIco_add,
    fourierComplexMeasureIco_eq_integral_expCharIco,
    VectorMeasure.integral_mul_withDensityᵥ (integrable_phaseIco _ ξ),
    fourierComplexMeasureIco_dirac]
  have hker : ∀ t : Ico (0 : ℝ) 1, expCharIco k t * phaseIco ξ t = expChar ξk (inclIco t) :=
    fun t ↦ by
      dsimp only [phaseIco, ξk, inclIco]
      rw [expCharIco, expChar_def, inner_single_zero, ← Complex.exp_add]; congr 1; push_cast; ring
  have he1 : Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) = expChar ξk e₁ := by
    have hexp_k : Complex.exp (-(2 * Real.pi * (k : ℝ) : ℝ) * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨-k, by push_cast; ring⟩
    dsimp only [ξk, e₁]
    rw [expChar_def, inner_single_zero,
      show -(2 * (Real.pi : ℂ) * Complex.I) * (((ξ + (k : ℝ)) * 1 : ℝ) : ℂ) =
        (-(2 * Real.pi * ξ : ℝ) * Complex.I) + (-(2 * Real.pi * (k : ℝ) : ℝ) * Complex.I) by
          push_cast; ring, Complex.exp_add, hexp_k, mul_one]
  simp_rw [hker]
  have hint_map : ∫ t, expChar ξk (inclIco t) ∂(Measure.comap inclIco μ) =
      ∫ x in S_Ico, expChar ξk x ∂μ := by
    rw [← measurableEmbedding_inclIco.integral_map, measurableEmbedding_inclIco.map_comap,
      hrange_incl]
  have hdirac_term : Complex.exp (-(2 * Real.pi * (k : ℝ) * (0 : ℝ) : ℝ) * Complex.I) *
      (Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) * (μ.real {e₁} : ℂ)) =
      ∫ x in {e₁}, expChar ξk x ∂μ := by
    rw [he1]
    simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      Measure.restrict_singleton, integral_smul_measure, integral_dirac, Complex.real_smul,
      Measure.real, mul_comm]
  change (∫ t, expChar ξk (inclIco t) ∂(Measure.comap inclIco μ)) +
    Complex.exp (-(2 * Real.pi * (k : ℝ) * (0 : ℝ) : ℝ) * Complex.I) *
      (Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) * (μ.real {e₁} : ℂ)) = fourierMeasure μ ξk
  rw [hint_map, hdirac_term,
    ← setIntegral_union hdisj (measurableSet_singleton e₁)
      (integrable_expChar ξk).integrableOn (integrable_expChar ξk).integrableOn,
    ← setOf_mem_Icc_eq_union]
  have htot := integral_add_compl hS_Icc_meas (integrable_expChar (μ := μ) ξk)
  have hcompl_int : ∫ x in S_Iccᶜ, expChar ξk x ∂μ = 0 := by
    rw [Measure.restrict_eq_zero.mpr hcompl_zero, integral_zero_measure]
  rw [hcompl_int, add_zero] at htot; rw [htot, ← fourierMeasure_def]

/-- **Unit-Interval Periodic Fourier Zeros.** If a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin 1)` is supported in `[0, 1]` and admits `ξ ∈ Set.Ico (0 : ℝ) 1` such that
`fourierMeasure μ (EuclideanSpace.single 0 (ξ + k)) = 0` for every `k : ℤ`, then `ξ = 1 / 2` and
`μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1)`. -/
theorem eq_half_dirac_zero_add_dirac_one_of_periodicZero
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    (hsupp : Measure.support μ ⊆ {x | x 0 ∈ Set.Icc (0 : ℝ) 1})
    {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) 1)
    (hzero : ∀ k : ℤ, fourierMeasure μ (EuclideanSpace.single 0 (ξ + (k : ℝ))) = 0) :
    ξ = 1 / 2 ∧
      μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1) := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hz := hzero 0
    rw [h0, Int.cast_zero, add_zero, single_zero_eq_zero, fourierMeasure_zero_eq_one] at hz
    exact one_ne_zero hz
  have hξ_pos : 0 < ξ := lt_of_le_of_ne hξ.1 hξ_ne.symm
  have hξ_lt : ξ < 1 := hξ.2
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let zeroIco : Ico (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let w₁ : ℂ := Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I)
  have hσ_zero : foldedIcoMeasure μ ξ = 0 :=
    ComplexMeasure.ext_of_fourierComplexMeasureIco fun k ↦ by
      rw [fourierComplexMeasureIco_foldedIcoMeasure hsupp ξ k, hzero k,
        fourierComplexMeasureIco_zero_measure]
  let E_open : Set (Ico (0 : ℝ) 1) := {t | 0 < t.1}
  have hE_meas : MeasurableSet E_open :=
    (measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_subtype_coe
  have hdens_open : ((Measure.comap inclIco μ).restrict E_open).withDensityᵥ (phaseIco ξ) = 0 := by
    ext A hA
    rw [zero_apply, withDensityᵥ_apply (integrable_phaseIco _ ξ).restrict hA,
      Measure.restrict_restrict hA,
      ← withDensityᵥ_apply (integrable_phaseIco _ ξ) (hA.inter hE_meas)]
    have hnot : zeroIco ∉ A ∩ E_open := fun h ↦ lt_irrefl (0 : ℝ) h.2
    have heval := congrArg (fun η : ComplexMeasure (Ico (0 : ℝ) 1) ↦ η (A ∩ E_open)) hσ_zero
    simpa only [foldedIcoMeasure, zeroIco, add_apply, zero_apply,
      VectorMeasure.dirac_apply_of_notMem hnot, add_zero] using heval
  have hae_phase : ∀ᵐ t ∂((Measure.comap inclIco μ).restrict E_open), phaseIco ξ t = 0 :=
    (integrable_phaseIco _ ξ).restrict.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
      (hdens_open.trans withDensityᵥ_zero.symm)
  have hμ_open : μ (inclIco '' E_open) = 0 := by
    rw [← measurableEmbedding_inclIco.comap_apply]
    have h0 := ae_iff.mp hae_phase
    have huniv : {t : Ico (0 : ℝ) 1 | ¬ phaseIco ξ t = 0} = univ :=
      eq_univ_of_forall fun _ ↦ Complex.exp_ne_zero _
    rwa [huniv, Measure.restrict_apply_univ] at h0
  let S_Icc : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let S_Ico : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (0 : ℝ) 1}
  have hS_Icc_meas : MeasurableSet S_Icc :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hcompl_zero : μ S_Iccᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
  have hdisj : Disjoint S_Ico {e₁} := disjoint_singleton_right.mpr fun h ↦ by simp [S_Ico, e₁] at h
  have hS_Ico_decomp : S_Ico = ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∪ inclIco '' E_open := by
    ext x; simp only [S_Ico, E_open, inclIco, mem_union, mem_ofPred_eq, mem_Ico,
      mem_singleton_iff, mem_image]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le h0 with heq | hgt
      · left; ext i; rw [Fin.eq_zero i]; simp [← heq]
      · right; exact ⟨⟨x 0, h0, h1⟩, hgt, by ext i; rw [Fin.eq_zero i]; simp⟩
    · rintro (rfl | ⟨t, ht, rfl⟩); exacts [by simp, by simpa using ⟨ht.le, t.2.2⟩]
  have hμ_eq_pair : μ = μ {0} • Measure.dirac 0 + μ {e₁} • Measure.dirac e₁ := by
    ext B hB
    have hB_compl : μ (B \ S_Icc) = 0 := by
      rw [sdiff_eq]; exact measure_mono_null inter_subset_right hcompl_zero
    have hB_open : μ (B ∩ inclIco '' E_open) = 0 := measure_mono_null inter_subset_right hμ_open
    calc μ B = μ (B ∩ S_Icc) + μ (B \ S_Icc) := (measure_inter_add_sdiff B hS_Icc_meas).symm
      _ = μ (B ∩ S_Ico) + μ (B ∩ {e₁}) := by
          rw [hB_compl, add_zero]; dsimp only [S_Icc]
          rw [setOf_mem_Icc_eq_union, inter_union_distrib_left,
            measure_union (hdisj.mono inter_subset_right inter_subset_right)
              (hB.inter (measurableSet_singleton e₁))]
      _ = μ (B ∩ {0}) + μ (B ∩ {e₁}) := by
          have hsub : B ∩ S_Ico ⊆ (B ∩ {0}) ∪ (B ∩ inclIco '' E_open) := by
            rw [hS_Ico_decomp, inter_union_distrib_left]
          have hle1 : μ (B ∩ S_Ico) ≤ μ (B ∩ {0}) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hB_open, add_zero]))
          have hle2 : μ (B ∩ {0}) ≤ μ (B ∩ S_Ico) :=
            measure_mono (inter_subset_inter_right B
              (by rw [hS_Ico_decomp]; exact subset_union_left))
          rw [le_antisymm hle1 hle2]
      _ = ((μ {0} • Measure.dirac 0 + μ {e₁} • Measure.dirac e₁ :
            Measure (EuclideanSpace ℝ (Fin 1)))) B := by
          rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hB,
            Measure.dirac_apply' _ hB, smul_eq_mul, smul_eq_mul]
          by_cases h0B : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B <;>
            by_cases heB : e₁ ∈ B <;> simp [h0B, heB]
  have hpq_sum : μ.real {0} + μ.real {e₁} = 1 := by
    have huniv : μ univ = μ {0} + μ {e₁} := by conv_lhs => rw [hμ_eq_pair]; simp
    have h1 : (μ {0} + μ {e₁}).toReal = 1 := by rw [← huniv, measure_univ, ENNReal.toReal_one]
    rwa [ENNReal.toReal_add (measure_ne_top μ {0}) (measure_ne_top μ {e₁})] at h1
  have hσ_zeroIco : (μ.real {0} : ℂ) + w₁ * (μ.real {e₁} : ℂ) = 0 := by
    have heval := congrArg (fun η : ComplexMeasure (Ico (0 : ℝ) 1) ↦ η {zeroIco}) hσ_zero
    rw [zero_apply] at heval
    simp only [foldedIcoMeasure, zeroIco, add_apply,
      withDensityᵥ_apply (integrable_phaseIco _ ξ) (measurableSet_singleton _),
      VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (mem_singleton _),
      Measure.restrict_singleton, integral_smul_measure, integral_dirac, Complex.real_smul,
      phaseIco, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      at heval
    have hν0 : (Measure.comap inclIco μ).real {zeroIco} = μ.real {0} := by
      simp only [Measure.real, measurableEmbedding_inclIco.comap_apply, image_singleton, inclIco,
        zeroIco, single_zero_eq_zero]
    rwa [← Measure.real, hν0] at heval
  have hp_eq_q : μ.real {0} = μ.real {e₁} := by
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hσ_zeroIco)
    have hw₁_norm : ‖w₁‖ = 1 := by
      simpa [w₁] using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * ξ))
    simpa only [norm_neg, norm_mul, hw₁_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg] using hnorm
  have hp_half : μ.real {0} = 1 / 2 := by linarith
  have hq_half : μ.real {e₁} = 1 / 2 := by linarith
  have hw₁_eq_neg_one : w₁ = -1 := by
    rw [hp_half, hq_half] at hσ_zeroIco; push_cast at hσ_zeroIco; linear_combination 2 * hσ_zeroIco
  have hξ_half : ξ = 1 / 2 := by
    by_contra hne
    have hexp_one : Complex.exp (-(2 * Real.pi * (ξ - 1 / 2) : ℝ) * Complex.I) = 1 := by
      rw [show -(2 * Real.pi * (ξ - 1 / 2) : ℝ) * Complex.I =
          (-(2 * Real.pi * ξ : ℝ) * Complex.I) + ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, show Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) = w₁ from rfl,
        hw₁_eq_neg_one, Complex.exp_pi_mul_I]; ring
    exact exp_neg_two_pi_I_ne_one_of_mem_Ioo (sub_ne_zero.mpr hne)
      (by linarith) (by linarith) hexp_one
  have hhalf_ennreal : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  refine ⟨hξ_half, ?_⟩
  rw [hμ_eq_pair, ← ENNReal.ofReal_toReal (measure_ne_top μ {0}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ {e₁}), ← Measure.real, ← Measure.real,
    hp_half, hq_half, hhalf_ennreal]

/-- For any Borel probability measure `μ` on `EuclideanSpace ℝ (Fin 1)` supported in `[0, 1]`, its
set of integer-periodic Fourier zeros in `Set.Ico (0 : ℝ) 1` is contained in `{1 / 2}`. -/
theorem setOf_periodicZero_subset_singleton_half
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    (hsupp : Measure.support μ ⊆ {x | x 0 ∈ Set.Icc (0 : ℝ) 1}) :
    {ξ ∈ Set.Ico (0 : ℝ) 1 |
      ∀ k : ℤ, fourierMeasure μ (EuclideanSpace.single 0 (ξ + (k : ℝ))) = 0} ⊆ {1 / 2} :=
  fun _ ⟨hξ, hz⟩ ↦ mem_singleton_iff.mpr
    (eq_half_dirac_zero_add_dirac_one_of_periodicZero hsupp hξ hz).1

/-! ### Section 4: Concrete Benchmark Witnesses -/

/-- Positive atomic benchmark witness: for the unit Dirac complex measure at `1 / 3 ∈ [0, 1)`,
the Cesàro average of squared Fourier–Stieltjes moduli converges to `1`. -/
theorem tendsto_cesaro_fourierComplexMeasureIco_dirac_one_third :
    Tendsto
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖fourierComplexMeasureIco
            (VectorMeasure.dirac (⟨1 / 3, by norm_num⟩ : Set.Ico (0 : ℝ) 1) 1) n‖ ^ 2)
      atTop (𝓝 1) := by
  let x₀ : Ico (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  have htsum : (∑' x : Ico (0 : ℝ) 1, ‖(VectorMeasure.dirac x₀ (1 : ℂ)) {x}‖ ^ 2) = 1 := by
    rw [tsum_eq_single x₀]
    · simp [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton x₀)]
    · intro x hx
      simp [VectorMeasure.dirac_apply_of_notMem
        (fun h : x₀ ∈ ({x} : Set _) ↦ hx (mem_singleton_iff.mp h).symm)]
  simpa only [x₀, htsum] using
    tendsto_cesaro_norm_fourierComplexMeasureIco_sq (VectorMeasure.dirac x₀ (1 : ℂ))

/-- Lebesgue measure restricted to the subtype `Set.Ico (0 : ℝ) 1` via `Measure.comap Subtype.val`
is a probability measure. -/
theorem isProbabilityMeasure_comap_volume_Ico :
    IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) volume) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply, image_univ,
    Subtype.range_coe, Real.volume_Ico]
  norm_num

/-- Lebesgue measure restricted to the subtype `Set.Ico (0 : ℝ) 1` via `Measure.comap Subtype.val`
is a finite measure. -/
theorem isFiniteMeasure_comap_volume_Ico :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) volume) :=
  ⟨by rw [isProbabilityMeasure_comap_volume_Ico.measure_univ]; exact ENNReal.one_lt_top⟩

/-- Lebesgue measure on `Set.Ico (0 : ℝ) 1`, embedded as a complex Borel measure, has total mass
`fourierComplexMeasureIco _ 0 = 1` (confirming it is nonzero). -/
theorem fourierComplexMeasureIco_volumeIco_zero :
    fourierComplexMeasureIco
      ((@Measure.toSignedMeasure _ _ (Measure.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) volume)
        isFiniteMeasure_comap_volume_Ico).toComplexMeasure 0) 0 = 1 := by
  have : IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) volume) :=
    isProbabilityMeasure_comap_volume_Ico
  rw [fourierComplexMeasureIco_zero, SignedMeasure.toComplexMeasure_apply,
    zero_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  apply Complex.ext <;> simp [Measure.real, measure_univ]

/-- Negative atomless benchmark witness: for Lebesgue measure on `Set.Ico (0 : ℝ) 1`, the Cesàro
average of squared Fourier–Stieltjes moduli converges to `0`. -/
theorem tendsto_cesaro_fourierComplexMeasureIco_volumeIco :
    Tendsto
      (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖fourierComplexMeasureIco
            ((@Measure.toSignedMeasure _ _
              (Measure.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) volume)
              isFiniteMeasure_comap_volume_Ico).toComplexMeasure 0) n‖ ^ 2)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) volume) :=
    isProbabilityMeasure_comap_volume_Ico
  refine (forall_complexMeasureIco_singleton_eq_zero_iff_tendsto_cesaro _).mp fun x ↦ ?_
  rw [SignedMeasure.toComplexMeasure_apply, zero_apply,
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x)]
  have hnull : (Measure.comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ) volume) {x} = 0 := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply, image_singleton,
      Real.volume_singleton]
  simp [Measure.real, hnull]; rfl

/-- Non-vacuity witness for `eq_half_dirac_zero_add_dirac_one_of_periodicZero`: the balanced
two-point boundary measure `2⁻¹ • δ₀ + 2⁻¹ • δ₁` is a probability measure supported in `[0, 1]`
whose Fourier transform vanishes at `1 / 2 + k` for every `k : ℤ`. -/
theorem fourierMeasure_half_dirac_zero_add_dirac_one_periodicZero :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1)
    IsProbabilityMeasure μ₀ ∧
      Measure.support μ₀ ⊆ {x | x 0 ∈ Set.Icc (0 : ℝ) 1} ∧
      ∀ k : ℤ, fourierMeasure μ₀ (EuclideanSpace.single 0 (1 / 2 + (k : ℝ))) = 0 := by
  intro μ₀
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← one_div]
    exact ENNReal.add_halves 1
  have hsupp : Measure.support μ₀ ⊆ {x | x 0 ∈ Icc (0 : ℝ) 1} := by
    refine Measure.support_subset_of_isClosed
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)) ?_
    rw [mem_ae_iff]; simp [μ₀]
  refine ⟨hprob, hsupp, fun k ↦ ?_⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  have : IsFiniteMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  dsimp only [μ₀]
  rw [fourierMeasure_add, fourierMeasure_smul, fourierMeasure_smul, fourierMeasure_dirac,
    fourierMeasure_dirac, expChar_zero_right, mul_one]
  have hexp_k : Complex.exp (-(2 * Real.pi * (k : ℝ) : ℝ) * Complex.I) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-k, by push_cast; ring⟩
  have hexp_e1 : expChar (EuclideanSpace.single (0 : Fin 1) (1 / 2 + (k : ℝ)))
      (EuclideanSpace.single (0 : Fin 1) 1) = -1 := by
    rw [expChar_def, inner_single_zero,
      show -(2 * (Real.pi : ℂ) * Complex.I) * (((1 / 2 + (k : ℝ)) * 1 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) + (-(2 * Real.pi * (k : ℝ) : ℝ) * Complex.I) by
          push_cast; ring, Complex.exp_add, hexp_k, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp_e1]; ring

/-- Sharpness of `setOf_periodicZero_subset_singleton_half`: for the balanced two-point boundary
measure `2⁻¹ • δ₀ + 2⁻¹ • δ₁`, the periodic zero set in `Set.Ico (0 : ℝ) 1` equals `{1 / 2}`
exactly. -/
theorem setOf_periodicZero_half_dirac_zero_add_dirac_one :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1)
    {ξ ∈ Set.Ico (0 : ℝ) 1 |
      ∀ k : ℤ, fourierMeasure μ₀ (EuclideanSpace.single 0 (ξ + (k : ℝ))) = 0} = {1 / 2} := by
  intro μ₀
  obtain ⟨_, hsupp, hzero⟩ := fourierMeasure_half_dirac_zero_add_dirac_one_periodicZero
  refine Subset.antisymm (setOf_periodicZero_subset_singleton_half hsupp) ?_
  rw [singleton_subset_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, hzero⟩

end MeasureTheory
