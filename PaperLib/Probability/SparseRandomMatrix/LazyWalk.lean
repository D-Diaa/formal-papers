module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.AntiConcentration.EsseenSmallBall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Lazy Random Walks, LCD Small-Ball Smoothing, and Matrix-Vector Lower Tails

Probability measures, random-variable and random-matrix predicates, and anti-concentration /
lower-tail estimates for $\mu$-lazy discrete distributions ($\mu \in [0, 1]$), taking values in
$\{-1, 0, 1\}$ with probabilities $\mu/2$, $1 - \mu$, and $\mu/2$:

1. **Measures (`lazyIntMeasure`, `lazyMeasure`)**: the discrete probability measures on `ℤ` and `ℝ`,
   singleton evaluation, almost-everywhere support in `{-1, 0, 1}`, integration, raw moments, and
   characteristic functions.
2. **Predicates (`IsLazyRV`, `IsLazyMatrix`)**: $\mu$-lazy random variables and independent
   $m \times n$ $\mu$-lazy matrices on a probability space, moments through order $4$,
   characteristic functions, row-wise and row-level mutual independence, and matrix transposition.
3. **Maximal atom probability (`lazyMaxAtomProb`)**: supremum of point-mass probabilities for
   integer-weighted sums of independent $\mu$-lazy random variables.
4. **Anti-concentration and lower-tail inequalities**: cosine-torus exponential decay
   `abs_one_sub_add_mul_cos_le_exp`, Rudelson–Vershynin LCD small-ball concentration
   `levyConc_sum_lazyRV_le`, and the fourth-moment Laplace matrix-vector lower tail
   `IsLazyMatrix.measureReal_norm_mulVec_le`.
5. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` positive and negative witnesses
   on `Fin 2` and `Fin 2 × Fin 2`.

## Main declarations

* `ProbabilityTheory.lazyIntMeasure`, `ProbabilityTheory.lazyIntMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_lazyIntMeasure`,
  `ProbabilityTheory.lazyIntMeasure_singleton`, `ProbabilityTheory.integral_lazyIntMeasure`,
  `ProbabilityTheory.lazyIntMeasure_ae_mem`.
* `ProbabilityTheory.lazyMeasure`, `ProbabilityTheory.lazyMeasure_def`,
  `ProbabilityTheory.lazyMeasure_eq_map_intCast`,
  `ProbabilityTheory.isProbabilityMeasure_lazyMeasure`, `ProbabilityTheory.lazyMeasure_singleton`,
  `ProbabilityTheory.integral_lazyMeasure`, `ProbabilityTheory.integral_pow_lazyMeasure`,
  `ProbabilityTheory.charFun_lazyMeasure`.
* `ProbabilityTheory.IsLazyRV`, `ProbabilityTheory.isLazyRV_def`,
  `ProbabilityTheory.isLazyRV_iff`, `ProbabilityTheory.IsLazyRV.isProbabilityMeasure`,
  `ProbabilityTheory.IsLazyRV.measurable`, `ProbabilityTheory.IsLazyRV.hasLaw`,
  `ProbabilityTheory.IsLazyRV.ae_mem`, `ProbabilityTheory.IsLazyRV.abs_le_one_ae`,
  `ProbabilityTheory.IsLazyRV.integral_eq_zero`, `ProbabilityTheory.IsLazyRV.integral_sq_eq`,
  `ProbabilityTheory.IsLazyRV.integral_pow_three_eq_zero`,
  `ProbabilityTheory.IsLazyRV.integral_pow_four_eq`, `ProbabilityTheory.IsLazyRV.charFun_eq`.
* `ProbabilityTheory.IsLazyMatrix`, `ProbabilityTheory.isLazyMatrix_def`,
  `ProbabilityTheory.isLazyMatrix_iff`, `ProbabilityTheory.IsLazyMatrix.entry_isLazyRV`,
  `ProbabilityTheory.IsLazyMatrix.iIndepFun_row_entries`,
  `ProbabilityTheory.IsLazyMatrix.iIndepFun_rows`, `ProbabilityTheory.IsLazyMatrix.transpose`.
* `ProbabilityTheory.lazyMaxAtomProb`, `ProbabilityTheory.lazyMaxAtomProb_def`,
  `ProbabilityTheory.lazyMaxAtomProb_nonneg`, `ProbabilityTheory.lazyMaxAtomProb_le_one`,
  `ProbabilityTheory.measureReal_sum_lazyRV_eq_le_lazyMaxAtomProb`.
* `ProbabilityTheory.abs_one_sub_add_mul_cos_le_exp`,
  `ProbabilityTheory.levyConc_sum_lazyRV_le`,
  `ProbabilityTheory.IsLazyMatrix.measureReal_norm_mulVec_le`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. The `μ`-lazy probability measures on `ℤ` and `ℝ` -/

section LazyMeasures

private lemma clamp01_nonneg (μ : ℝ) : 0 ≤ max 0 (min 1 μ) := le_max_left 0 _

private lemma clamp01_le_one (μ : ℝ) : max 0 (min 1 μ) ≤ 1 :=
  max_le zero_le_one (min_le_left 1 μ)

private lemma clamp01_eq_self {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    max 0 (min 1 μ) = μ := by
  rw [min_eq_right hμ1, max_eq_right hμ0]

/-- The `μ`-lazy probability measure on `ℤ` (clamping `μ` to `[0, 1]`): mass `1 - p` at `0` and
mass `p / 2` at each of `1` and `-1`, where `p = max 0 (min 1 μ)`. -/
def lazyIntMeasure (μ : ℝ) : Measure ℤ :=
  (ENNReal.ofReal (1 - max 0 (min 1 μ))) • Measure.dirac 0 +
    (ENNReal.ofReal (max 0 (min 1 μ) / 2)) • Measure.dirac 1 +
    (ENNReal.ofReal (max 0 (min 1 μ) / 2)) • Measure.dirac (-1)

/-- Definitional expansion of `ProbabilityTheory.lazyIntMeasure`. -/
theorem lazyIntMeasure_def (μ : ℝ) :
    lazyIntMeasure μ =
      (ENNReal.ofReal (1 - max 0 (min 1 μ))) • Measure.dirac 0 +
        (ENNReal.ofReal (max 0 (min 1 μ) / 2)) • Measure.dirac 1 +
        (ENNReal.ofReal (max 0 (min 1 μ) / 2)) • Measure.dirac (-1) := by rfl

/-- `lazyIntMeasure μ` is a probability measure for every `μ : ℝ`. -/
instance isProbabilityMeasure_lazyIntMeasure (μ : ℝ) :
    IsProbabilityMeasure (lazyIntMeasure μ) := by
  refine ⟨?_⟩
  have hp0 : 0 ≤ max 0 (min 1 μ) := clamp01_nonneg μ
  have hp1 : max 0 (min 1 μ) ≤ 1 := clamp01_le_one μ
  rw [lazyIntMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) (div_nonneg hp0 zero_le_two),
    ← ENNReal.ofReal_add (by positivity) (div_nonneg hp0 zero_le_two),
    show 1 - max 0 (min 1 μ) + max 0 (min 1 μ) / 2 + max 0 (min 1 μ) / 2 = 1 by ring,
    ENNReal.ofReal_one]

/-- Singleton evaluation of `lazyIntMeasure μ`. -/
@[simp, grind =]
theorem lazyIntMeasure_singleton (μ : ℝ) (k : ℤ) :
    lazyIntMeasure μ {k} =
      if k = 0 then ENNReal.ofReal (1 - max 0 (min 1 μ))
      else if k = 1 ∨ k = -1 then ENNReal.ofReal (max 0 (min 1 μ) / 2)
      else 0 := by
  rw [lazyIntMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton k),
    Measure.dirac_apply' _ (measurableSet_singleton k),
    Measure.dirac_apply' _ (measurableSet_singleton k)]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · rcases eq_or_ne k (-1) with rfl | hkn1
      · simp
      · have h0 : (0 : ℤ) ∉ ({k} : Set ℤ) := by simp [Ne.symm hk0]
        have h1 : (1 : ℤ) ∉ ({k} : Set ℤ) := by simp [Ne.symm hk1]
        have hn1 : (-1 : ℤ) ∉ ({k} : Set ℤ) := by simp [Ne.symm hkn1]
        simp [hk0, hk1, hkn1, h0, h1, hn1]

private lemma integrable_dirac_smul_of_nonneg {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (f : α → E) (a : α) (c : ℝ) :
    Integrable f ((ENNReal.ofReal c) • Measure.dirac a) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_dirac_smul {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : α → E) (a : α) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, f x ∂((ENNReal.ofReal c) • Measure.dirac a) = c • f a := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc]

/-- Every function `ℤ → E` is integrable with respect to `lazyIntMeasure μ`. -/
@[simp]
theorem integrable_lazyIntMeasure {E : Type*} [NormedAddCommGroup E] (μ : ℝ) (f : ℤ → E) :
    Integrable f (lazyIntMeasure μ) := by
  rw [lazyIntMeasure_def]
  exact ((integrable_dirac_smul_of_nonneg f 0 _).add_measure
    (integrable_dirac_smul_of_nonneg f 1 _)).add_measure
    (integrable_dirac_smul_of_nonneg f (-1) _)

/-- Integration against `lazyIntMeasure μ`. -/
theorem integral_lazyIntMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : ℝ) (f : ℤ → E) :
    ∫ k, f k ∂(lazyIntMeasure μ) =
      (1 - max 0 (min 1 μ)) • f 0 +
        (max 0 (min 1 μ) / 2) • f 1 +
        (max 0 (min 1 μ) / 2) • f (-1) := by
  have hp0 : 0 ≤ max 0 (min 1 μ) := clamp01_nonneg μ
  have hp1 : max 0 (min 1 μ) ≤ 1 := clamp01_le_one μ
  rw [lazyIntMeasure_def, integral_add_measure, integral_add_measure]
  · rw [integral_dirac_smul f 0 (sub_nonneg.mpr hp1),
      integral_dirac_smul f 1 (div_nonneg hp0 zero_le_two),
      integral_dirac_smul f (-1) (div_nonneg hp0 zero_le_two)]
  · exact integrable_dirac_smul_of_nonneg f 0 _
  · exact integrable_dirac_smul_of_nonneg f 1 _
  · exact (integrable_dirac_smul_of_nonneg f 0 _).add_measure
      (integrable_dirac_smul_of_nonneg f 1 _)
  · exact integrable_dirac_smul_of_nonneg f (-1) _

/-- `lazyIntMeasure μ` is almost surely supported on `{-1, 0, 1}`. -/
theorem lazyIntMeasure_ae_mem (μ : ℝ) :
    ∀ᵐ k ∂(lazyIntMeasure μ), k ∈ ({(-1 : ℤ), 0, 1} : Set ℤ) := by
  rw [ae_iff, lazyIntMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
  have hc : MeasurableSet ({k : ℤ | ¬k ∈ ({(-1 : ℤ), 0, 1} : Set ℤ)}) := .of_discrete
  rw [Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc]
  simp

/-- The `μ`-lazy probability measure on `ℝ` (clamping `μ` to `[0, 1]`): the pushforward of
`lazyIntMeasure μ` along `Int.cast : ℤ → ℝ`. -/
def lazyMeasure (μ : ℝ) : Measure ℝ :=
  (lazyIntMeasure μ).map (Int.cast : ℤ → ℝ)

/-- Definitional expansion of `ProbabilityTheory.lazyMeasure`. -/
theorem lazyMeasure_def (μ : ℝ) :
    lazyMeasure μ = (lazyIntMeasure μ).map (Int.cast : ℤ → ℝ) := by rfl

/-- `lazyMeasure μ` is the pushforward of `lazyIntMeasure μ` under `Int.cast`. -/
theorem lazyMeasure_eq_map_intCast (μ : ℝ) :
    lazyMeasure μ = (lazyIntMeasure μ).map Int.cast := by rfl

/-- Explicit Dirac-sum decomposition of `lazyMeasure μ`. -/
theorem lazyMeasure_eq_add_dirac (μ : ℝ) :
    lazyMeasure μ =
      (ENNReal.ofReal (1 - max 0 (min 1 μ))) • Measure.dirac (0 : ℝ) +
        (ENNReal.ofReal (max 0 (min 1 μ) / 2)) • Measure.dirac (1 : ℝ) +
        (ENNReal.ofReal (max 0 (min 1 μ) / 2)) • Measure.dirac (-1 : ℝ) := by
  have hm : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  rw [lazyMeasure_def, lazyIntMeasure_def, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm]
  simp

/-- `lazyMeasure μ` is a probability measure for every `μ : ℝ`. -/
instance isProbabilityMeasure_lazyMeasure (μ : ℝ) : IsProbabilityMeasure (lazyMeasure μ) := by
  rw [lazyMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Singleton evaluation of `lazyMeasure μ`. -/
@[simp, grind =]
theorem lazyMeasure_singleton (μ x : ℝ) :
    lazyMeasure μ {x} =
      if x = 0 then ENNReal.ofReal (1 - max 0 (min 1 μ))
      else if x = 1 ∨ x = -1 then ENNReal.ofReal (max 0 (min 1 μ) / 2)
      else 0 := by
  rw [lazyMeasure_eq_add_dirac, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rcases eq_or_ne x 1 with rfl | hx1
    · simp [show (0 : ℝ) ≠ 1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num]
    · rcases eq_or_ne x (-1) with rfl | hxn1
      · simp [show (0 : ℝ) ≠ -1 by norm_num, show (1 : ℝ) ≠ -1 by norm_num]
      · have h0 : (0 : ℝ) ∉ ({x} : Set ℝ) := by simp [Ne.symm hx0]
        have h1 : (1 : ℝ) ∉ ({x} : Set ℝ) := by simp [Ne.symm hx1]
        have hn1 : (-1 : ℝ) ∉ ({x} : Set ℝ) := by simp [Ne.symm hxn1]
        simp [hx0, hx1, hxn1, h0, h1, hn1]

/-- Every function `ℝ → E` is integrable with respect to `lazyMeasure μ`. -/
@[simp]
theorem integrable_lazyMeasure {E : Type*} [NormedAddCommGroup E] (μ : ℝ) (f : ℝ → E) :
    Integrable f (lazyMeasure μ) := by
  rw [lazyMeasure_eq_add_dirac]
  exact ((integrable_dirac_smul_of_nonneg f 0 _).add_measure
    (integrable_dirac_smul_of_nonneg f 1 _)).add_measure
    (integrable_dirac_smul_of_nonneg f (-1) _)

/-- Integration against `lazyMeasure μ`. -/
theorem integral_lazyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(lazyMeasure μ) =
      (1 - max 0 (min 1 μ)) • f 0 +
        (max 0 (min 1 μ) / 2) • f 1 +
        (max 0 (min 1 μ) / 2) • f (-1) := by
  have hp0 : 0 ≤ max 0 (min 1 μ) := clamp01_nonneg μ
  have hp1 : max 0 (min 1 μ) ≤ 1 := clamp01_le_one μ
  rw [lazyMeasure_eq_add_dirac, integral_add_measure, integral_add_measure]
  · rw [integral_dirac_smul f 0 (sub_nonneg.mpr hp1),
      integral_dirac_smul f 1 (div_nonneg hp0 zero_le_two),
      integral_dirac_smul f (-1) (div_nonneg hp0 zero_le_two)]
  · exact integrable_dirac_smul_of_nonneg f 0 _
  · exact integrable_dirac_smul_of_nonneg f 1 _
  · exact (integrable_dirac_smul_of_nonneg f 0 _).add_measure
      (integrable_dirac_smul_of_nonneg f 1 _)
  · exact integrable_dirac_smul_of_nonneg f (-1) _

/-- `lazyMeasure μ` is almost surely supported on `{-1, 0, 1}`. -/
theorem lazyMeasure_ae_mem (μ : ℝ) :
    ∀ᵐ x ∂(lazyMeasure μ), x ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  rw [ae_iff, lazyMeasure_eq_add_dirac, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
  have hc : MeasurableSet ({x : ℝ | ¬x ∈ ({(-1 : ℝ), 0, 1} : Set ℝ)}) :=
    ((measurableSet_singleton _).union
      ((measurableSet_singleton _).union (measurableSet_singleton _))).compl
  rw [Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc]
  simp

/-- The `k`-th raw moment of `lazyMeasure μ`. -/
theorem integral_pow_lazyMeasure (μ : ℝ) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(lazyMeasure μ) =
      if k = 0 then 1 else if Even k then max 0 (min 1 μ) else 0 := by
  rw [integral_lazyMeasure]
  cases k with
  | zero => simp; ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_pow (Nat.succ_ne_zero m), smul_eq_mul, mul_zero,
      one_pow, mul_one, zero_add, neg_one_pow_eq_ite]
    split_ifs <;> ring

/-- The characteristic function of `lazyMeasure μ`. -/
@[simp, grind =]
theorem charFun_lazyMeasure (μ t : ℝ) :
    charFun (lazyMeasure μ) t =
      ((1 - max 0 (min 1 μ) + max 0 (min 1 μ) * Real.cos t : ℝ) : ℂ) := by
  rw [charFun_apply_real, integral_lazyMeasure]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.real_smul,
    Complex.ofReal_one, mul_one, Complex.ofReal_neg, mul_neg]
  have hcos : Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) =
      2 * (Real.cos t : ℂ) := by
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  calc ((1 - max 0 (min 1 μ) : ℝ) : ℂ) +
        ((max 0 (min 1 μ) / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) +
        ((max 0 (min 1 μ) / 2 : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)
      = ((1 - max 0 (min 1 μ) : ℝ) : ℂ) + ((max 0 (min 1 μ) / 2 : ℝ) : ℂ) *
          (Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) := by ring
    _ = ((1 - max 0 (min 1 μ) + max 0 (min 1 μ) * Real.cos t : ℝ) : ℂ) := by
        rw [hcos]; push_cast; ring

/-- Simplified characteristic function of `lazyMeasure μ` when `μ ∈ [0, 1]`. -/
theorem charFun_lazyMeasure_of_mem_Icc {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    charFun (lazyMeasure μ) t = ((1 - μ + μ * Real.cos t : ℝ) : ℂ) := by
  rw [charFun_lazyMeasure, clamp01_eq_self hμ0 hμ1]

end LazyMeasures

/-! ### 2. `μ`-lazy random variables and independent `μ`-lazy matrices -/

section LazyPredicates

/-- A real random variable `ξ : Ω → ℝ` is `μ`-lazy under `P` if `P` is a probability measure,
`μ ∈ [0, 1]`, `ξ` is measurable, and `ξ` has law `lazyMeasure μ` under `P`. -/
def IsLazyRV {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℝ) (P : Measure Ω) (μ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧ Measurable ξ ∧ HasLaw ξ (lazyMeasure μ) P

/-- Definitional expansion of `ProbabilityTheory.IsLazyRV`. -/
theorem isLazyRV_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℝ) (P : Measure Ω) (μ : ℝ) :
    IsLazyRV ξ P μ = (IsProbabilityMeasure P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧ Measurable ξ ∧
      HasLaw ξ (lazyMeasure μ) P) := by rfl

/-- Characterization of `ProbabilityTheory.IsLazyRV`. -/
@[simp, grind =]
theorem isLazyRV_iff {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℝ) (P : Measure Ω) (μ : ℝ) :
    IsLazyRV ξ P μ ↔ IsProbabilityMeasure P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧ Measurable ξ ∧
      HasLaw ξ (lazyMeasure μ) P := Iff.rfl

section LazyRVAPI

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℝ} {P : Measure Ω} {μ : ℝ}

/-- The underlying measure `P` of a `μ`-lazy random variable is a probability measure. -/
theorem IsLazyRV.isProbabilityMeasure (h : IsLazyRV ξ P μ) : IsProbabilityMeasure P := h.1

/-- Lower parameter bound `0 ≤ μ` for `IsLazyRV`. -/
theorem IsLazyRV.nonneg (h : IsLazyRV ξ P μ) : 0 ≤ μ := h.2.1

/-- Upper parameter bound `μ ≤ 1` for `IsLazyRV`. -/
theorem IsLazyRV.le_one (h : IsLazyRV ξ P μ) : μ ≤ 1 := h.2.2.1

/-- Measurability of a `μ`-lazy random variable. -/
theorem IsLazyRV.measurable (h : IsLazyRV ξ P μ) : Measurable ξ := h.2.2.2.1

/-- The law `HasLaw ξ (lazyMeasure μ) P` of a `μ`-lazy random variable. -/
theorem IsLazyRV.hasLaw (h : IsLazyRV ξ P μ) : HasLaw ξ (lazyMeasure μ) P := h.2.2.2.2

/-- A `μ`-lazy random variable takes values in `{-1, 0, 1}` almost surely. -/
theorem IsLazyRV.ae_mem (h : IsLazyRV ξ P μ) :
    ∀ᵐ ω ∂P, ξ ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  refine ae_of_ae_map h.hasLaw.aemeasurable ?_
  rw [h.hasLaw.map_eq]
  exact lazyMeasure_ae_mem μ

/-- A `μ`-lazy random variable satisfies `|ξ| ≤ 1` almost surely. -/
theorem IsLazyRV.abs_le_one_ae (h : IsLazyRV ξ P μ) : ∀ᵐ ω ∂P, |ξ ω| ≤ 1 := by
  filter_upwards [h.ae_mem] with ω hω
  rcases hω with hval | hval | hval <;> rw [hval] <;> norm_num

/-- Every natural power of a `μ`-lazy random variable is integrable. -/
theorem IsLazyRV.integrable_pow (h : IsLazyRV ξ P μ) (k : ℕ) :
    Integrable (fun ω ↦ ξ ω ^ k) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine Integrable.of_bound ((h.measurable.pow_const k).aestronglyMeasurable) 1 ?_
  filter_upwards [h.abs_le_one_ae] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hω

private theorem IsLazyRV.integral_pow_eq (h : IsLazyRV ξ P μ) (k : ℕ) :
    ∫ ω, ξ ω ^ k ∂P = if k = 0 then 1 else if Even k then μ else 0 := by
  have hcomp : ∫ ω, ξ ω ^ k ∂P = ∫ x : ℝ, x ^ k ∂(lazyMeasure μ) :=
    h.hasLaw.integral_comp (f := fun x : ℝ ↦ x ^ k) (continuous_pow k).aestronglyMeasurable
  rw [hcomp, integral_pow_lazyMeasure, clamp01_eq_self h.nonneg h.le_one]

/-- A `μ`-lazy random variable has mean zero. -/
theorem IsLazyRV.integral_eq_zero (h : IsLazyRV ξ P μ) : ∫ ω, ξ ω ∂P = 0 := by
  simpa using h.integral_pow_eq 1

/-- A `μ`-lazy random variable has second moment `μ`. -/
theorem IsLazyRV.integral_sq_eq (h : IsLazyRV ξ P μ) : ∫ ω, ξ ω ^ 2 ∂P = μ := by
  simpa using h.integral_pow_eq 2

/-- A `μ`-lazy random variable has third moment zero. -/
theorem IsLazyRV.integral_pow_three_eq_zero (h : IsLazyRV ξ P μ) : ∫ ω, ξ ω ^ 3 ∂P = 0 := by
  rw [h.integral_pow_eq 3]
  simp [show ¬Even (3 : ℕ) by decide]

/-- A `μ`-lazy random variable has fourth moment `μ`. -/
theorem IsLazyRV.integral_pow_four_eq (h : IsLazyRV ξ P μ) : ∫ ω, ξ ω ^ 4 ∂P = μ := by
  rw [h.integral_pow_eq 4]
  simp [show Even (4 : ℕ) by decide]

/-- Characteristic function expectation `∫ exp(i t ξ) dP = 1 - μ + μ cos t` of a `μ`-lazy
random variable. -/
theorem IsLazyRV.charFun_eq (h : IsLazyRV ξ P μ) (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (ξ ω : ℂ)) ∂P =
      ((1 - μ + μ * Real.cos t : ℝ) : ℂ) := by
  have hcomp : (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (ξ ω : ℂ)) ∂P) =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(lazyMeasure μ) := by
    have heq : (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ ω : ℂ))) =
        (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ∘ ξ := by
      ext ω; simp only [Function.comp_apply]; ring_nf
    rw [heq]
    exact h.hasLaw.integral_comp (by fun_prop : Continuous
      fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
  rw [hcomp, ← charFun_apply_real, charFun_lazyMeasure_of_mem_Icc h.nonneg h.le_one]

/-- Law-level characteristic function `charFun (P.map ξ) t = 1 - μ + μ cos t`. -/
theorem IsLazyRV.charFun_map_eq (h : IsLazyRV ξ P μ) (t : ℝ) :
    charFun (P.map ξ) t = ((1 - μ + μ * Real.cos t : ℝ) : ℂ) := by
  rw [h.hasLaw.map_eq, charFun_lazyMeasure_of_mem_Icc h.nonneg h.le_one]

end LazyRVAPI

/-- An `m × n` random matrix `M : Ω → Matrix (Fin m) (Fin n) ℝ` is an independent `μ`-lazy
matrix under `P` if `P` is a probability measure, `μ ∈ [0, 1]`, all entries are measurable, the
`m n` entries are mutually independent, and each entry has law `lazyMeasure μ`. -/
def IsLazyMatrix {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) (μ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧ (∀ i j, Measurable fun ω ↦ M ω i j) ∧
    iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ M ω p.1 p.2) P ∧
    ∀ i j, HasLaw (fun ω ↦ M ω i j) (lazyMeasure μ) P

/-- Definitional expansion of `ProbabilityTheory.IsLazyMatrix`. -/
theorem isLazyMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) (μ : ℝ) :
    IsLazyMatrix M P μ = (IsProbabilityMeasure P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
      (∀ i j, Measurable fun ω ↦ M ω i j) ∧
      iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ M ω p.1 p.2) P ∧
      ∀ i j, HasLaw (fun ω ↦ M ω i j) (lazyMeasure μ) P) := by rfl

/-- Characterization of `ProbabilityTheory.IsLazyMatrix`. -/
@[simp, grind =]
theorem isLazyMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) (μ : ℝ) :
    IsLazyMatrix M P μ ↔ IsProbabilityMeasure P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
      (∀ i j, Measurable fun ω ↦ M ω i j) ∧
      iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ M ω p.1 p.2) P ∧
      ∀ i j, HasLaw (fun ω ↦ M ω i j) (lazyMeasure μ) P := Iff.rfl

section LazyMatrixAPI

variable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
  {M : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω} {μ : ℝ}

/-- The underlying measure `P` of an independent `μ`-lazy matrix is a probability measure. -/
theorem IsLazyMatrix.isProbabilityMeasure (hM : IsLazyMatrix M P μ) :
    IsProbabilityMeasure P := hM.1

/-- Lower parameter bound `0 ≤ μ` for `IsLazyMatrix`. -/
theorem IsLazyMatrix.nonneg (hM : IsLazyMatrix M P μ) : 0 ≤ μ := hM.2.1

/-- Upper parameter bound `μ ≤ 1` for `IsLazyMatrix`. -/
theorem IsLazyMatrix.le_one (hM : IsLazyMatrix M P μ) : μ ≤ 1 := hM.2.2.1

/-- Entrywise measurability for `IsLazyMatrix`. -/
theorem IsLazyMatrix.measurable_entry (hM : IsLazyMatrix M P μ) (i : Fin m) (j : Fin n) :
    Measurable fun ω ↦ M ω i j := hM.2.2.2.1 i j

/-- Entrywise mutual independence for `IsLazyMatrix`. -/
theorem IsLazyMatrix.iIndepFun (hM : IsLazyMatrix M P μ) :
    ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ M ω p.1 p.2) P := hM.2.2.2.2.1

/-- Entrywise marginal law `HasLaw` for `IsLazyMatrix`. -/
theorem IsLazyMatrix.hasLaw (hM : IsLazyMatrix M P μ) (i : Fin m) (j : Fin n) :
    HasLaw (fun ω ↦ M ω i j) (lazyMeasure μ) P := hM.2.2.2.2.2 i j

/-- Every entry `(i, j)` of an independent `μ`-lazy matrix is a `μ`-lazy random variable. -/
theorem IsLazyMatrix.entry_isLazyRV (hM : IsLazyMatrix M P μ) (i : Fin m) (j : Fin n) :
    IsLazyRV (fun ω ↦ M ω i j) P μ :=
  ⟨hM.isProbabilityMeasure, hM.nonneg, hM.le_one, hM.measurable_entry i j, hM.hasLaw i j⟩

/-- The entries within row `i` of an independent `μ`-lazy matrix are mutually independent. -/
theorem IsLazyMatrix.iIndepFun_row_entries (hM : IsLazyMatrix M P μ) (i : Fin m) :
    ProbabilityTheory.iIndepFun (fun j : Fin n ↦ fun ω ↦ M ω i j) P :=
  hM.iIndepFun.precomp (g := fun j : Fin n ↦ (i, j)) fun _ _ h ↦ congrArg Prod.snd h

/-- The rows of an independent `μ`-lazy matrix are mutually independent random vectors in
`Fin n → ℝ`. -/
theorem IsLazyMatrix.iIndepFun_rows (hM : IsLazyMatrix M P μ) :
    ProbabilityTheory.iIndepFun (fun i : Fin m ↦ fun ω (j : Fin n) ↦ M ω i j) P := by
  classical
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  rw [iIndepFun_iff_iIndep]
  let C : Set (Set (Fin n → ℝ)) :=
    Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ { s : Set ℝ | MeasurableSet s }
  have hC_gen : MeasurableSpace.generateFrom C = MeasurableSpace.pi := generateFrom_pi
  have hC_pi : IsPiSystem C := isPiSystem_pi
  let row : Fin m → Ω → (Fin n → ℝ) := fun i ω j ↦ M ω i j
  let pSys : Fin m → Set (Set Ω) := fun i ↦ (row i ⁻¹' ·) '' C
  have hπ_gen (i : Fin m) :
      MeasurableSpace.comap (row i) MeasurableSpace.pi =
        MeasurableSpace.generateFrom (pSys i) := by
    rw [← hC_gen, MeasurableSpace.comap_generateFrom]
  have hπ_pi (i : Fin m) : IsPiSystem (pSys i) := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ ⟨ω, hω⟩
    exact ⟨t₁ ∩ t₂, hC_pi t₁ ht₁ t₂ ht₂ ⟨row i ω, hω⟩, rfl⟩
  have h_le (i : Fin m) :
      MeasurableSpace.comap (row i) MeasurableSpace.pi ≤ ‹MeasurableSpace Ω› :=
    (measurable_pi_iff.mpr fun j ↦ hM.measurable_entry i j).comap_le
  have h_indep : iIndepSets pSys P := by
    rw [iIndepSets_iff]
    intro S f hf
    choose t htC htf using fun i (hi : i ∈ S) ↦ hf i hi
    choose B hB_mem hBt using fun i (hi : i ∈ S) ↦ htC i hi
    let B' : Fin m → Fin n → Set ℝ := fun i j ↦ if hi : i ∈ S then B i hi j else Set.univ
    have hB'_meas (i : Fin m) (j : Fin n) : MeasurableSet (B' i j) := by
      dsimp only [B']
      split_ifs with hi
      · exact hB_mem i hi j (Set.mem_univ j)
      · exact MeasurableSet.univ
    have hf_eq (i : Fin m) (hi : i ∈ S) :
        f i = ⋂ j ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ M ω i j) ⁻¹' B' i j := by
      rw [← htf i hi, ← hBt i hi]
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Finset.mem_univ, true_implies,
        Set.mem_iInter, B', dite_eq_left hi]
      rfl
    have hInter_eq : (⋂ i ∈ S, f i) =
        ⋂ p ∈ (S ×ˢ (Finset.univ : Finset (Fin n))),
          (fun ω ↦ M ω p.1 p.2) ⁻¹' B' p.1 p.2 := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
      refine ⟨fun h i j hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have hfi := h i hi; rw [hf_eq i hi] at hfi
        exact Set.mem_iInter₂.mp hfi j (Finset.mem_univ j)
      · rw [hf_eq i hi]
        exact Set.mem_iInter₂.mpr fun j _ ↦ h i j hi
    rw [hInter_eq, hM.iIndepFun.measure_inter_preimage_eq_mul (S ×ˢ Finset.univ)
        (fun p _ ↦ hB'_meas p.1 p.2),
      Finset.prod_product' (s := S) (t := (Finset.univ : Finset (Fin n)))
        (f := fun i j ↦ P ((fun ω ↦ M ω i j) ⁻¹' B' i j))]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hf_eq i hi, (hM.iIndepFun_row_entries i).measure_inter_preimage_eq_mul Finset.univ
      fun j _ ↦ hB'_meas i j]
  exact iIndepSets.iIndep h_le pSys hπ_pi hπ_gen h_indep

/-- The transpose of an independent `μ`-lazy matrix is an independent `μ`-lazy matrix. -/
theorem IsLazyMatrix.transpose (hM : IsLazyMatrix M P μ) :
    IsLazyMatrix (fun ω ↦ (M ω)ᵀ) P μ :=
  ⟨hM.isProbabilityMeasure, hM.nonneg, hM.le_one,
    fun j i ↦ hM.measurable_entry i j,
    hM.iIndepFun.precomp Prod.swap_injective,
    fun j i ↦ hM.hasLaw i j⟩

end LazyMatrixAPI

section CanonicalLazyModels

/-- The identity random variable on `(ℝ, lazyMeasure μ)` is `μ`-lazy when `μ ∈ [0, 1]`. -/
theorem isLazyRV_id {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    IsLazyRV id (lazyMeasure μ) μ :=
  ⟨inferInstance, hμ0, hμ1, measurable_id, HasLaw.id⟩

/-- Each coordinate evaluation on `(Fin n → ℝ, Measure.pi (fun _ ↦ lazyMeasure μ))` is `μ`-lazy
when `μ ∈ [0, 1]`. -/
theorem isLazyRV_eval_pi (n : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (i : Fin n) :
    IsLazyRV (fun ω : Fin n → ℝ ↦ ω i) (Measure.pi fun _ : Fin n ↦ lazyMeasure μ) μ :=
  ⟨inferInstance, hμ0, hμ1, measurable_pi_apply i,
    (measurePreserving_eval (fun _ : Fin n ↦ lazyMeasure μ) i).hasLaw⟩

/-- The canonical matrix `(fun ω ↦ Matrix.of fun i j ↦ ω (i, j))` on the product space
`((Fin m × Fin n → ℝ), Measure.pi (fun _ ↦ lazyMeasure μ))` is an independent `μ`-lazy matrix
when `μ ∈ [0, 1]`. -/
theorem isLazyMatrix_pi (m n : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    IsLazyMatrix (fun ω : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ ω (i, j))
      (Measure.pi fun _ : Fin m × Fin n ↦ lazyMeasure μ) μ :=
  ⟨inferInstance, hμ0, hμ1,
    fun i j ↦ measurable_pi_apply (i, j),
    iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun i j ↦ (measurePreserving_eval (fun _ : Fin m × Fin n ↦ lazyMeasure μ) (i, j)).hasLaw⟩

end CanonicalLazyModels

end LazyPredicates

/-! ### 3. Maximal atom probability of integer-weighted lazy sums -/

section LazyMaxAtom

/-- Maximal point-mass probability `sup_{x ∈ ℤ} P(∑ i, ξ_i w_i = x)` for a vector `w : Fin n → ℤ`
and independent `μ`-lazy `ℤ`-valued coordinates. -/
def lazyMaxAtomProb (n : ℕ) (μ : ℝ) (w : Fin n → ℤ) : ℝ :=
  sSup ((fun x : ℤ ↦ (Measure.pi fun _ : Fin n ↦ lazyIntMeasure μ).real
    {ξ : Fin n → ℤ | ∑ i, ξ i * w i = x}) '' Set.univ)

/-- Definitional expansion of `ProbabilityTheory.lazyMaxAtomProb`. -/
theorem lazyMaxAtomProb_def (n : ℕ) (μ : ℝ) (w : Fin n → ℤ) :
    lazyMaxAtomProb n μ w =
      sSup ((fun x : ℤ ↦ (Measure.pi fun _ : Fin n ↦ lazyIntMeasure μ).real
        {ξ : Fin n → ℤ | ∑ i, ξ i * w i = x}) '' Set.univ) := by rfl

/-- `lazyMaxAtomProb n μ w` is always nonnegative. -/
theorem lazyMaxAtomProb_nonneg (n : ℕ) (μ : ℝ) (w : Fin n → ℤ) :
    0 ≤ lazyMaxAtomProb n μ w :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg)

/-- `lazyMaxAtomProb n μ w` is always at most `1`. -/
theorem lazyMaxAtomProb_le_one (n : ℕ) (μ : ℝ) (w : Fin n → ℤ) :
    lazyMaxAtomProb n μ w ≤ 1 := by
  refine csSup_le ⟨_, (0 : ℤ), Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Exact identity between the real point-mass probability of an integer-weighted sum of
independent `μ`-lazy random variables and the canonical integer product measure `Measure.pi`. -/
theorem measureReal_sum_lazyRV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ξ : Fin n → Ω → ℝ} {μ : ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, IsLazyRV (ξ i) P μ) (w : Fin n → ℤ) (x : ℤ) :
    P.real {ω | ∑ i, ξ i ω * (w i : ℝ) = (x : ℝ)} =
      (Measure.pi fun _ : Fin n ↦ lazyIntMeasure μ).real
        {k : Fin n → ℤ | ∑ i, k i * w i = x} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Qℤ : Measure (Fin n → ℤ) := Measure.pi fun _ : Fin n ↦ lazyIntMeasure μ
  let castVec : (Fin n → ℤ) → (Fin n → ℝ) := fun k i ↦ (k i : ℝ)
  have hcast_meas : Measurable castVec :=
    measurable_pi_iff.mpr fun i ↦ (measurable_of_countable _).comp (measurable_pi_apply i)
  have hξ_vec_meas : Measurable fun ω i ↦ ξ i ω :=
    measurable_pi_iff.mpr fun i ↦ (hξ i).measurable
  have hmap_P : P.map (fun ω i ↦ ξ i ω) = Measure.pi fun _ : Fin n ↦ lazyMeasure μ := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hξ i).measurable.aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hξ i).hasLaw.map_eq)
  have hmap_Q : Qℤ.map castVec = Measure.pi fun _ : Fin n ↦ lazyMeasure μ := by
    have hm : ∀ _ : Fin n, AEMeasurable (Int.cast : ℤ → ℝ) (lazyIntMeasure μ) :=
      fun _ ↦ (measurable_of_countable _).aemeasurable
    simpa [Qℤ, castVec, lazyMeasure_def] using
      (Measure.pi_map_pi (μ := fun _ : Fin n ↦ lazyIntMeasure μ) hm)
  let A : Set (Fin n → ℝ) := {v | ∑ i, v i * (w i : ℝ) = (x : ℝ)}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous fun v : Fin n → ℝ ↦ ∑ i, v i * (w i : ℝ) := by fun_prop
    exact isClosed_eq hcont continuous_const |>.measurableSet
  have hpre : castVec ⁻¹' A = {k : Fin n → ℤ | ∑ i, k i * w i = x} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, castVec]
    have hcast_sum : ∑ i : Fin n, (k i : ℝ) * (w i : ℝ) = ((∑ i : Fin n, k i * w i : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast_sum, Int.cast_inj]
  have hP_pre : {ω | ∑ i, ξ i ω * (w i : ℝ) = (x : ℝ)} = (fun ω i ↦ ξ i ω) ⁻¹' A := rfl
  rw [hP_pre, measureReal_def, ← Measure.map_apply hξ_vec_meas hA_meas, hmap_P, ← hmap_Q,
    Measure.map_apply hcast_meas hA_meas, hpre, measureReal_def]

/-- Point-mass probability bound for integer-weighted sums of independent `μ`-lazy random
variables via `lazyMaxAtomProb`. -/
theorem measureReal_sum_lazyRV_eq_le_lazyMaxAtomProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Fin n → Ω → ℝ} {μ : ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, IsLazyRV (ξ i) P μ) (w : Fin n → ℤ) (x : ℤ) :
    P.real {ω | ∑ i, ξ i ω * (w i : ℝ) = (x : ℝ)} ≤ lazyMaxAtomProb n μ w := by
  rw [measureReal_sum_lazyRV_eq hindep hξ w x, lazyMaxAtomProb_def]
  refine le_csSup ⟨1, ?_⟩ ⟨x, Set.mem_univ _, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end LazyMaxAtom

/-! ### 4. Characteristic decay, LCD small-ball smoothing, and matrix-vector lower tails -/

section LazyWalkBounds

/-- Elementary characteristic-function decay for `μ`-lazy variables: for `0 ≤ μ ≤ 1` and `y : ℝ`,
`|1 - μ + μ cos(π y)| ≤ 1 - 2 μ torusDist(y)² ≤ exp(-2 μ torusDist(y)²)`. -/
theorem abs_one_sub_add_mul_cos_le_exp {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (y : ℝ) :
    |1 - μ + μ * Real.cos (Real.pi * y)| ≤ 1 - 2 * μ * torusDist y ^ 2 ∧
      1 - 2 * μ * torusDist y ^ 2 ≤ Real.exp (-2 * μ * torusDist y ^ 2) := by
  have h1 : |1 - μ + μ * Real.cos (Real.pi * y)| ≤ 1 - 2 * μ * torusDist y ^ 2 := by
    calc |1 - μ + μ * Real.cos (Real.pi * y)|
        ≤ |1 - μ| + |μ * Real.cos (Real.pi * y)| := abs_add_le _ _
      _ = (1 - μ) + μ * |Real.cos (Real.pi * y)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hμ1), abs_mul, abs_of_nonneg hμ0]
      _ ≤ (1 - μ) + μ * (1 - 2 * torusDist y ^ 2) := by
          gcongr; exact abs_cos_pi_le_one_sub_two_torusDist_sq y
      _ = 1 - 2 * μ * torusDist y ^ 2 := by ring
  have h2 : 1 - 2 * μ * torusDist y ^ 2 ≤ Real.exp (-2 * μ * torusDist y ^ 2) := by
    linarith [Real.add_one_le_exp (-2 * μ * torusDist y ^ 2)]
  exact ⟨h1, h2⟩

private lemma norm_integral_cexp_sum_lazyRV_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {μ : ℝ} {ξ : Fin n → Ω → ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ) (a : Fin n → ℝ) (θ : ℝ) :
    ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        ((∑ j, ξ j ω * a j : ℝ) : ℂ)) ∂P‖ ≤
      Real.exp (-2 * μ * torusNorm ((2 * θ) • a) ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hprod_fun (ω : Ω) :
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((∑ j, ξ j ω * a j : ℝ) : ℂ)) =
        ∏ j : Fin n, Complex.exp (Complex.I * ((2 * Real.pi * θ * a j : ℝ) : ℂ) *
          (ξ j ω : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  simp_rw [hprod_fun]
  have hint_prod :
      (∫ ω, ∏ j : Fin n,
        Complex.exp (Complex.I * ((2 * Real.pi * θ * a j : ℝ) : ℂ) * (ξ j ω : ℂ)) ∂P) =
        ∏ j : Fin n, ∫ ω,
          Complex.exp (Complex.I * ((2 * Real.pi * θ * a j : ℝ) : ℂ) * (ξ j ω : ℂ)) ∂P :=
    hindep.integral_fun_prod_comp (fun j ↦ (hξ j).measurable.aemeasurable) fun j ↦
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi * θ * a j : ℝ) : ℂ) * (x : ℂ))).aestronglyMeasurable
  rw [hint_prod, norm_prod]
  have hterm (j : Fin n) :
      ‖∫ ω, Complex.exp (Complex.I * ((2 * Real.pi * θ * a j : ℝ) : ℂ) *
          (ξ j ω : ℂ)) ∂P‖ ≤
        Real.exp (-2 * μ * torusDist (2 * θ * a j) ^ 2) := by
    rw [(hξ j).charFun_eq (2 * Real.pi * θ * a j), Complex.norm_real, Real.norm_eq_abs,
      show 2 * Real.pi * θ * a j = Real.pi * (2 * θ * a j) by ring]
    have hdecay := abs_one_sub_add_mul_cos_le_exp hμ0 hμ1 (2 * θ * a j)
    exact hdecay.1.trans hdecay.2
  calc ∏ j : Fin n, ‖∫ ω,
        Complex.exp (Complex.I * ((2 * Real.pi * θ * a j : ℝ) : ℂ) * (ξ j ω : ℂ)) ∂P‖
      ≤ ∏ j : Fin n, Real.exp (-2 * μ * torusDist (2 * θ * a j) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hterm j
    _ = Real.exp (∑ j : Fin n, -2 * μ * torusDist (2 * θ * a j) ^ 2) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-2 * μ * torusNorm ((2 * θ) • a) ^ 2) := by
        congr 1
        rw [torusNorm_sq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma exp_neg_torusNorm_le_gaussian_add {n : ℕ} {μ γ α δ θ : ℝ}
    (hμ0 : 0 ≤ μ) (hγ0 : 0 < γ) (hα : 0 < α) (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ‖WithLp.toLp 2 a‖ = 1)
    (hδ : (2 / Real.pi) / leastCommonDenom (α ^ 2 / (n : ℝ)) γ a ≤ δ)
    (hδ_pos : 0 < δ) (hD_pos : 0 < leastCommonDenom (α ^ 2 / (n : ℝ)) γ a)
    (hθ : θ ∈ Set.Ioo (-(Real.pi * δ)⁻¹) (Real.pi * δ)⁻¹) :
    Real.exp (-2 * μ * torusNorm ((2 * θ) • a) ^ 2) ≤
      Real.exp (-8 * μ * γ ^ 2 * θ ^ 2) + Real.exp (-2 * μ * α ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne θ 0 with rfl | hθ_ne
  · simp only [mul_zero, zero_smul, torusNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.exp_zero]
    linarith [Real.exp_pos (-2 * μ * α ^ 2)]
  · have hθ_abs_lt : |θ| < (Real.pi * δ)⁻¹ := abs_lt.mpr ⟨hθ.1, hθ.2⟩
    set D : ℝ := leastCommonDenom (α ^ 2 / (n : ℝ)) γ a
    set t : ℝ := |2 * θ|
    have ht_pos : 0 < t := abs_pos.mpr (mul_ne_zero two_ne_zero hθ_ne)
    have h2R_le : 2 * (Real.pi * δ)⁻¹ ≤ D := by
      have h1 : (2 / Real.pi) / δ ≤ D :=
        (div_le_iff₀ hδ_pos).mpr (by linarith [(div_le_iff₀ hD_pos).mp hδ])
      have h2 : 2 * (Real.pi * δ)⁻¹ = (2 / Real.pi) / δ := by
        field_simp [Real.pi_pos.ne', hδ_pos.ne']
      linarith
    have ht_lt : t < 2 * (Real.pi * δ)⁻¹ := by
      dsimp only [t]; rw [abs_mul, abs_of_pos zero_lt_two]; linarith
    have ht_lt_D : t < D := lt_of_lt_of_le ht_lt h2R_le
    have htn_eq : torusNorm ((2 * θ) • a) = torusNorm (t • a) := by
      dsimp only [t]
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg (mul_nonneg zero_le_two h0)]
      · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two h0), neg_smul,
          torusNorm_neg]
    have hlcd_le := le_torusNorm_of_lt_leastCommonDenom ht_pos ht_lt_D
    have hnorm_ta : ‖WithLp.toLp 2 (t • a)‖ = t := by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, ha, mul_one]
    have hsqrt_eq : Real.sqrt ((α ^ 2 / (n : ℝ)) * (n : ℝ)) = α := by
      rw [div_mul_cancel₀ _ hn_pos.ne', Real.sqrt_sq hα.le]
    rw [hnorm_ta, hsqrt_eq, ← htn_eq] at hlcd_le
    have ht_eq : t = 2 * |θ| := by dsimp only [t]; rw [abs_mul, abs_of_pos zero_lt_two]
    rw [ht_eq] at hlcd_le
    rcases le_total (γ * (2 * |θ|)) α with hmin | hmin
    · have hle : 2 * γ * |θ| ≤ torusNorm ((2 * θ) • a) := by
        have := (min_eq_left hmin) ▸ hlcd_le; linarith
      have hsq : 4 * γ ^ 2 * θ ^ 2 ≤ torusNorm ((2 * θ) • a) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hle 2
        calc 4 * γ ^ 2 * θ ^ 2
            = (2 * γ * |θ|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ ≤ torusNorm ((2 * θ) • a) ^ 2 := h1
      exact (Real.exp_le_exp.mpr (by nlinarith)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hle : α ≤ torusNorm ((2 * θ) • a) := (min_eq_right hmin) ▸ hlcd_le
      have hsq : α ^ 2 ≤ torusNorm ((2 * θ) • a) ^ 2 := pow_le_pow_left₀ hα.le hle 2
      exact (Real.exp_le_exp.mpr (by nlinarith)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- **LCD small-ball inequality for independent `μ`-lazy linear combinations.** For `0 < μ ≤ 1`,
`0 < γ < 1`, `0 < α`, `1 ≤ n`, mutually independent `μ`-lazy coordinates `ξ`, unit vector `a`, and
`δ ≥ (2 / π) / leastCommonDenom (α² / n) γ a`,
`levyConc (∑ j, ξ_j a_j) P δ ≤ 16 (δ / (γ √μ) + exp(-2 μ α²))`. -/
theorem levyConc_sum_lazyRV_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {μ γ α : ℝ} {ξ : Fin n → Ω → ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α) (hn : 1 ≤ n)
    (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ)
    {a : Fin n → ℝ} (ha : ‖WithLp.toLp 2 a‖ = 1)
    {δ : ℝ} (hδ : (2 / Real.pi) / leastCommonDenom (α ^ 2 / (n : ℝ)) γ a ≤ δ) :
    levyConc (fun ω ↦ ∑ j, ξ j ω * a j) P δ ≤
      16 * (δ / (γ * Real.sqrt μ) + Real.exp (-2 * μ * α ^ 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_ne : a ≠ 0 := fun ha0 ↦ by simp [ha0] at ha
  set D : ℝ := leastCommonDenom (α ^ 2 / (n : ℝ)) γ a
  have hD_pos : 0 < D :=
    leastCommonDenom_pos (div_pos (sq_pos_of_pos hα) hn_pos) hγ0 hγ1.le ha_ne
  have hδ_pos : 0 < δ := (div_pos (div_pos zero_lt_two Real.pi_pos) hD_pos).trans_le hδ
  have hpiδ_pos : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ_pos
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, ξ j ω * a j
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ (hξ j).measurable.mul measurable_const
  have hmono : levyConc S P δ ≤ levyConc S P (Real.pi * δ) :=
    levyConc_mono S P (le_mul_of_one_le_left hδ_pos.le (by linarith [Real.pi_gt_three]))
  have hesseen := levyConc_le_integral_charFun (P := P) hS_meas hpiδ_pos
  set R : ℝ := (Real.pi * δ)⁻¹
  have hR_pos : 0 < R := inv_pos.mpr hpiδ_pos
  let f : ℝ → ℝ := fun θ ↦
    ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (S ω : ℂ)) ∂P‖
  have hf_bound (θ : ℝ) : f θ ≤ 1 := by
    refine (norm_integral_cexp_sum_lazyRV_le hμ0.le hμ1 hindep hξ a θ).trans ?_
    have htn_sq : 0 ≤ torusNorm ((2 * θ) • a) ^ 2 := sq_nonneg _
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hf_cont : Continuous f := by
    refine continuous_norm.comp (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun θ ↦ by fun_prop) (fun θ ↦ ae_of_all P fun ω ↦ ?_)
      (integrable_const 1) (ae_of_all P fun ω ↦ by fun_prop))
    rw [show (2 * Real.pi * Complex.I * (θ : ℂ) * (S ω : ℂ)) =
        ((2 * Real.pi * θ * S ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hf_int : IntegrableOn f (Set.Ioo (-R) R) :=
    IntegrableOn.of_bound measure_Ioo_lt_top hf_cont.aestronglyMeasurable.restrict 1
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf_bound θ)
  have hmaj1_int : IntegrableOn (fun θ : ℝ ↦ Real.exp (-8 * μ * γ ^ 2 * θ ^ 2))
      (Set.Ioo (-R) R) :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Real.exp (-8 * μ * γ ^ 2 * θ ^ 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmaj2_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-2 * μ * α ^ 2)) (Set.Ioo (-R) R) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_le : (∫ θ in Set.Icc (-R) R, f θ) ≤
      (∫ θ in Set.Ioo (-R) R, Real.exp (-8 * μ * γ ^ 2 * θ ^ 2)) +
        ∫ _ in Set.Ioo (-R) R, Real.exp (-2 * μ * α ^ 2) := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
    refine (setIntegral_mono_on hf_int (hmaj1_int.add hmaj2_int) measurableSet_Ioo fun θ hθ ↦
      (norm_integral_cexp_sum_lazyRV_le hμ0.le hμ1 hindep hξ a θ).trans
        (exp_neg_torusNorm_le_gaussian_add hμ0.le hγ0 hα hn ha hδ hδ_pos hD_pos hθ)).trans_eq ?_
    exact integral_add hmaj1_int hmaj2_int
  have hgauss_le : (∫ θ in Set.Ioo (-R) R, Real.exp (-8 * μ * γ ^ 2 * θ ^ 2)) ≤
      Real.sqrt Real.pi / (2 * Real.sqrt 2 * γ * Real.sqrt μ) := by
    have hset_le : (∫ θ in Set.Ioo (-R) R, Real.exp (-8 * μ * γ ^ 2 * θ ^ 2)) ≤
        ∫ θ : ℝ, Real.exp (-(8 * μ * γ ^ 2) * θ ^ 2) := by
      simpa only [neg_mul] using setIntegral_le_integral
        (integrable_exp_neg_mul_sq (by positivity)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    refine hset_le.trans_eq ?_
    rw [integral_gaussian]
    have hdenom_sq : (2 * Real.sqrt 2 * γ * Real.sqrt μ) ^ 2 = 8 * μ * γ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hμ0.le]; ring
    rw [Real.sqrt_div Real.pi_pos.le, ← hdenom_sq, Real.sqrt_sq (by positivity)]
  have hconst_eq : (∫ _ in Set.Ioo (-R) R, Real.exp (-2 * μ * α ^ 2)) =
      2 * R * Real.exp (-2 * μ * α ^ 2) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  have hpi_const : 4 * Real.pi * Real.sqrt Real.pi / Real.sqrt 2 ≤ 16 := by
    have hcube : Real.pi ^ 3 ≤ 32 :=
      (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3).trans (by norm_num)
    have hnum_sq : (Real.pi * Real.sqrt Real.pi) ^ 2 ≤ (4 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two]
      linarith [hcube, show Real.pi ^ 2 * Real.pi = Real.pi ^ 3 by ring]
    have hnum : Real.pi * Real.sqrt Real.pi ≤ 4 * Real.sqrt 2 :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hnum_sq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  have hprod_le : 8 * (Real.pi * δ) *
      (Real.sqrt Real.pi / (2 * Real.sqrt 2 * γ * Real.sqrt μ) +
        2 * R * Real.exp (-2 * μ * α ^ 2)) ≤
      16 * (δ / (γ * Real.sqrt μ) + Real.exp (-2 * μ * α ^ 2)) := by
    have hterm1 : 8 * (Real.pi * δ) * (Real.sqrt Real.pi / (2 * Real.sqrt 2 * γ * Real.sqrt μ)) =
        (4 * Real.pi * Real.sqrt Real.pi / Real.sqrt 2) * (δ / (γ * Real.sqrt μ)) := by
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne', hγ0.ne',
        (Real.sqrt_pos.mpr hμ0).ne']
      ring
    have hterm2 : 8 * (Real.pi * δ) * (2 * R * Real.exp (-2 * μ * α ^ 2)) =
        16 * Real.exp (-2 * μ * α ^ 2) := by
      dsimp only [R]; field_simp [Real.pi_pos.ne', hδ_pos.ne']; ring
    rw [mul_add, hterm1, hterm2]
    have h1 : (4 * Real.pi * Real.sqrt Real.pi / Real.sqrt 2) * (δ / (γ * Real.sqrt μ)) ≤
        16 * (δ / (γ * Real.sqrt μ)) := mul_le_mul_of_nonneg_right hpi_const (by positivity)
    linarith
  exact hmono.trans (hesseen.trans ((mul_le_mul_of_nonneg_left
    (hint_le.trans (add_le_add hgauss_le hconst_eq.le)) (by positivity)).trans hprod_le))

private lemma exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · let f : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 * 2⁻¹) - Real.exp (-t)
    have hf_cont : ContinuousOn f (Set.Icc 0 x) := by dsimp [f]; fun_prop
    have hf_deriv : ∀ t ∈ Set.Ioo 0 x,
        HasDerivAt f (Real.exp (-t) - (1 - t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 * 2⁻¹)
          (0 - 1 + (2 * t ^ (2 - 1) * 2⁻¹ + t ^ 2 * 0)) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_add
          ((hasDerivAt_pow 2 t).fun_mul (hasDerivAt_const t (2⁻¹ : ℝ)))
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      exact (h1.fun_sub h2).congr_deriv (by norm_num; ring)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f _ hx_pos hf_cont hf_deriv
    have hc_nn : 0 ≤ Real.exp (-c) - (1 - c) := by linarith [Real.add_one_le_exp (-c)]
    have hfx_nn : 0 ≤ f x := by
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hc
      rw [← hc]
      exact mul_nonneg hc_nn hx_pos.le
    dsimp [f] at hfx_nn
    linarith

private lemma integrable_sum_pow_of_isLazyRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℝ} {μ : ℝ}
    (hξ : ∀ j, IsLazyRV (ξ j) P μ) (s : Finset (Fin n)) (a : Fin n → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (∑ j ∈ s, ξ j ω * a j) ^ k) P := by
  have hmeas : Measurable fun ω ↦ (∑ j ∈ s, ξ j ω * a j) ^ k :=
    (Finset.measurable_sum s fun j _ ↦ (hξ j).measurable.mul measurable_const).pow_const k
  have hae : ∀ᵐ ω ∂P, ∀ j, |ξ j ω| ≤ 1 := ae_all_iff.mpr fun j ↦ (hξ j).abs_le_one_ae
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((∑ j ∈ s, |a j|) ^ k) ?_
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  calc |∑ j ∈ s, ξ j ω * a j|
      ≤ ∑ j ∈ s, |ξ j ω * a j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |ξ j ω| * |a j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j ∈ s, 1 * |a j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hω j) (abs_nonneg _)
    _ = ∑ j ∈ s, |a j| := by simp

private lemma integral_sum_lazyRV_sq_and_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Fin n → Ω → ℝ} {μ : ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ j, IsLazyRV (ξ j) P μ) (hμ0 : 0 ≤ μ) (s : Finset (Fin n)) (a : Fin n → ℝ) :
    ∫ ω, (∑ j ∈ s, ξ j ω * a j) ^ 2 ∂P = μ * ∑ j ∈ s, a j ^ 2 ∧
      ∫ ω, (∑ j ∈ s, ξ j ω * a j) ^ 4 ∂P ≤ (μ + 3 * μ ^ 2) * (∑ j ∈ s, a j ^ 2) ^ 2 := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hindep_scaled : iIndepFun (fun j : Fin n ↦ fun ω ↦ ξ j ω * a j) P :=
    hindep.comp (fun j x ↦ x * a j) fun _ ↦ by fun_prop
  have h_meas_scaled (j : Fin n) : Measurable fun ω ↦ ξ j ω * a j :=
    (hξ j).measurable.mul measurable_const
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let U : Ω → ℝ := fun ω ↦ ξ j ω * a j
    let V : Ω → ℝ := fun ω ↦ ∑ k ∈ s, ξ k ω * a k
    have hUV : IndepFun U V P := by
      have h0 := (hindep_scaled.indepFun_finsetSum_of_notMem h_meas_scaled hj).symm
      have hsum : (∑ k ∈ s, fun ω ↦ ξ k ω * a k) = V := by ext ω; simp [V]
      rwa [hsum] at h0
    have hU_meas : Measurable U := h_meas_scaled j
    have hV_meas : Measurable V := Finset.measurable_sum s fun k _ ↦ h_meas_scaled k
    have hU1 : ∫ ω, U ω ∂P = 0 := by
      dsimp only [U]; rw [integral_mul_const, (hξ j).integral_eq_zero, zero_mul]
    have hU2 : ∫ ω, U ω ^ 2 ∂P = μ * a j ^ 2 := by
      have heq : (fun ω ↦ U ω ^ 2) = fun ω ↦ ξ j ω ^ 2 * a j ^ 2 := by ext ω; dsimp [U]; ring
      rw [heq, integral_mul_const, (hξ j).integral_sq_eq]
    have hU3 : ∫ ω, U ω ^ 3 ∂P = 0 := by
      have heq : (fun ω ↦ U ω ^ 3) = fun ω ↦ ξ j ω ^ 3 * a j ^ 3 := by ext ω; dsimp [U]; ring
      rw [heq, integral_mul_const, (hξ j).integral_pow_three_eq_zero, zero_mul]
    have hU4 : ∫ ω, U ω ^ 4 ∂P = μ * a j ^ 4 := by
      have heq : (fun ω ↦ U ω ^ 4) = fun ω ↦ ξ j ω ^ 4 * a j ^ 4 := by ext ω; dsimp [U]; ring
      rw [heq, integral_mul_const, (hξ j).integral_pow_four_eq]
    have h_ind_pow (p q : ℕ) :
        ∫ ω, U ω ^ p * V ω ^ q ∂P = (∫ ω, U ω ^ p ∂P) * ∫ ω, V ω ^ q ∂P :=
      (hUV.comp (measurable_id.pow_const p)
        (measurable_id.pow_const q)).integral_fun_mul_eq_mul_integral
        (hU_meas.pow_const p).aestronglyMeasurable (hV_meas.pow_const q).aestronglyMeasurable
    have hUV11 : ∫ ω, U ω * V ω ∂P = 0 := by
      have h := h_ind_pow 1 1; simp only [pow_one, hU1, zero_mul] at h; exact h
    have hUV31 : ∫ ω, U ω ^ 3 * V ω ∂P = 0 := by
      have h := h_ind_pow 3 1; simp only [pow_one, hU3, zero_mul] at h; exact h
    have hUV13 : ∫ ω, U ω * V ω ^ 3 ∂P = 0 := by
      have h := h_ind_pow 1 3; simp only [pow_one, hU1, zero_mul] at h; exact h
    have hUV22 : ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P = μ ^ 2 * a j ^ 2 * ∑ k ∈ s, a k ^ 2 := by
      rw [h_ind_pow 2 2, hU2, ih.1]; ring
    have hU2_int : Integrable (fun ω ↦ U ω ^ 2) P :=
      by simpa [U] using integrable_sum_pow_of_isLazyRV hξ {j} a 2
    have hV2_int : Integrable (fun ω ↦ V ω ^ 2) P := integrable_sum_pow_of_isLazyRV hξ s a 2
    have hU4_int : Integrable (fun ω ↦ U ω ^ 4) P :=
      by simpa [U] using integrable_sum_pow_of_isLazyRV hξ {j} a 4
    have hV4_int : Integrable (fun ω ↦ V ω ^ 4) P := integrable_sum_pow_of_isLazyRV hξ s a 4
    have hUV_int (p q : ℕ) : Integrable (fun ω ↦ U ω ^ p * V ω ^ q) P :=
      (hUV.comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integrable_mul
        (by simpa [U, Function.comp_def] using integrable_sum_pow_of_isLazyRV hξ {j} a p)
        (integrable_sum_pow_of_isLazyRV hξ s a q)
    have hUV11_int : Integrable (fun ω ↦ U ω * V ω) P := by simpa using hUV_int 1 1
    have hUV31_int : Integrable (fun ω ↦ U ω ^ 3 * V ω) P := by simpa using hUV_int 3 1
    have hUV13_int : Integrable (fun ω ↦ U ω * V ω ^ 3) P := by simpa using hUV_int 1 3
    have hUV22_int : Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P := hUV_int 2 2
    simp_rw [Finset.sum_insert hj]
    constructor
    · change ∫ ω, (U ω + V ω) ^ 2 ∂P = _
      have hexp2 : (fun ω ↦ (U ω + V ω) ^ 2) =
          fun ω ↦ (U ω ^ 2 + 2 * (U ω * V ω)) + V ω ^ 2 := by ext ω; ring
      rw [hexp2, integral_add (f := fun ω ↦ U ω ^ 2 + 2 * (U ω * V ω)) (g := fun ω ↦ V ω ^ 2)
          (hU2_int.add (hUV11_int.const_mul 2)) hV2_int,
        integral_add (f := fun ω ↦ U ω ^ 2) (g := fun ω ↦ 2 * (U ω * V ω))
          hU2_int (hUV11_int.const_mul 2),
        integral_const_mul, hU2, hUV11, ih.1]
      ring
    · change ∫ ω, (U ω + V ω) ^ 4 ∂P ≤ _
      have hexp4 : (fun ω ↦ (U ω + V ω) ^ 4) =
          fun ω ↦ (((U ω ^ 4 + 4 * (U ω ^ 3 * V ω)) + 6 * (U ω ^ 2 * V ω ^ 2)) +
            4 * (U ω * V ω ^ 3)) + V ω ^ 4 := by ext ω; ring
      rw [hexp4,
        integral_add (f := fun ω ↦ ((U ω ^ 4 + 4 * (U ω ^ 3 * V ω)) +
            6 * (U ω ^ 2 * V ω ^ 2)) + 4 * (U ω * V ω ^ 3)) (g := fun ω ↦ V ω ^ 4)
          (((hU4_int.add (hUV31_int.const_mul 4)).add
            (hUV22_int.const_mul 6)).add (hUV13_int.const_mul 4)) hV4_int,
        integral_add (f := fun ω ↦ (U ω ^ 4 + 4 * (U ω ^ 3 * V ω)) + 6 * (U ω ^ 2 * V ω ^ 2))
          (g := fun ω ↦ 4 * (U ω * V ω ^ 3))
          ((hU4_int.add (hUV31_int.const_mul 4)).add (hUV22_int.const_mul 6))
          (hUV13_int.const_mul 4),
        integral_add (f := fun ω ↦ U ω ^ 4 + 4 * (U ω ^ 3 * V ω))
          (g := fun ω ↦ 6 * (U ω ^ 2 * V ω ^ 2))
          (hU4_int.add (hUV31_int.const_mul 4)) (hUV22_int.const_mul 6),
        integral_add (f := fun ω ↦ U ω ^ 4) (g := fun ω ↦ 4 * (U ω ^ 3 * V ω))
          hU4_int (hUV31_int.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hU4, hUV31, hUV22, hUV13]
      have hQ_nn : 0 ≤ ∑ k ∈ s, a k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [ih.2, sq_nonneg (a j ^ 2), mul_nonneg hμ0 (mul_nonneg (sq_nonneg (a j)) hQ_nn)]

/-- **Image lower tail for independent `μ`-lazy matrices.** For `0 < μ ≤ 1`, an independent
`μ`-lazy matrix `M : Ω → Matrix (Fin m) (Fin n) ℝ`, and any unit vector `a` in
`EuclideanSpace ℝ (Fin n)`,
`P.real {ω | ‖(M ω).toEuclideanLin a‖ ≤ (1 / 2) * √(m * μ)} ≤ exp(-(m * μ) / 16)`. -/
theorem IsLazyMatrix.measureReal_norm_mulVec_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω} {μ : ℝ}
    (hM : IsLazyMatrix M P μ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1) :
    P.real {ω | ‖(M ω).toEuclideanLin a‖ ≤ (1 / 2) * Real.sqrt ((m : ℝ) * μ)} ≤
      Real.exp (-((m : ℝ) * μ) / 16) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let S : Fin m → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, M ω i j * a j
  have hS_sq_norm (ω : Ω) : ‖(M ω).toEuclideanLin a‖ ^ 2 = ∑ i : Fin m, S i ω ^ 2 := by
    rw [Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [S, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have ha_sq : ∑ j : Fin n, a j ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq a; rw [ha, one_pow] at h
    simpa [Real.norm_eq_abs] using h.symm
  have hrow_exp (i : Fin m) :
      ∫ ω, Real.exp (-S i ω ^ 2 / 4) ∂P ≤ Real.exp (-μ / 8) := by
    have hmom := integral_sum_lazyRV_sq_and_pow_four_le
      (hM.iIndepFun_row_entries i) (fun j ↦ hM.entry_isLazyRV i j) hμ0.le Finset.univ a.ofLp
    rw [ha_sq, mul_one, one_pow, mul_one] at hmom
    have hS2_eq : ∫ ω, S i ω ^ 2 ∂P = μ := hmom.1
    have hS4_le : ∫ ω, S i ω ^ 4 ∂P ≤ 4 * μ :=
      hmom.2.trans (by nlinarith [mul_le_of_le_one_right hμ0.le hμ1])
    have hpt (ω : Ω) :
        Real.exp (-S i ω ^ 2 / 4) ≤ (1 - S i ω ^ 2 / 4) + S i ω ^ 4 / 32 := by
      have h := exp_neg_le_one_sub_add_sq_div_two (show 0 ≤ S i ω ^ 2 / 4 by positivity)
      rw [show -(S i ω ^ 2 / 4) = -S i ω ^ 2 / 4 by ring] at h
      exact h.trans_eq (by ring)
    have hS_meas : Measurable (S i) :=
      Finset.measurable_sum _ fun j _ ↦ (hM.measurable_entry i j).mul measurable_const
    have hexp_int : Integrable (fun ω ↦ Real.exp (-S i ω ^ 2 / 4)) P :=
      (integrable_const 1).mono' ((hS_meas.pow_const 2).neg.div_const 4).exp.aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (S i ω)]))
    have hS2_int : Integrable (fun ω ↦ S i ω ^ 2) P :=
      integrable_sum_pow_of_isLazyRV (fun j ↦ hM.entry_isLazyRV i j) Finset.univ a.ofLp 2
    have hS4_int : Integrable (fun ω ↦ S i ω ^ 4) P :=
      integrable_sum_pow_of_isLazyRV (fun j ↦ hM.entry_isLazyRV i j) Finset.univ a.ofLp 4
    have hrhs_int : Integrable (fun ω ↦ (1 - S i ω ^ 2 / 4) + S i ω ^ 4 / 32) P :=
      ((integrable_const 1).sub (hS2_int.div_const 4)).add (hS4_int.div_const 32)
    have hint_le := integral_mono hexp_int hrhs_int hpt
    rw [integral_add (f := fun ω ↦ 1 - S i ω ^ 2 / 4) (g := fun ω ↦ S i ω ^ 4 / 32)
        ((integrable_const 1).sub (hS2_int.div_const 4)) (hS4_int.div_const 32),
      integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ S i ω ^ 2 / 4)
        (integrable_const 1) (hS2_int.div_const 4),
      integral_const, probReal_univ, one_smul, integral_div, integral_div, hS2_eq] at hint_le
    have h1 : 1 - μ / 4 + (∫ ω, S i ω ^ 4 ∂P) / 32 ≤ 1 - μ / 8 := by linarith
    exact hint_le.trans (h1.trans (by linarith [Real.add_one_le_exp (-μ / 8)]))
  have hprod_exp_eq (ω : Ω) :
      Real.exp (-‖(M ω).toEuclideanLin a‖ ^ 2 / 4) =
        ∏ i : Fin m, Real.exp (-S i ω ^ 2 / 4) := by
    rw [← Real.exp_sum, hS_sq_norm, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hrows_indep := hM.iIndepFun_rows
  let g : (Fin n → ℝ) → ℝ := fun r ↦ Real.exp (-(∑ j : Fin n, r j * a j) ^ 2 / 4)
  have hexp_indep :
      ProbabilityTheory.iIndepFun (fun i : Fin m ↦ fun ω ↦ Real.exp (-S i ω ^ 2 / 4)) P :=
    hrows_indep.comp (fun _ ↦ g) fun _ ↦ (by dsimp [g]; fun_prop : Continuous g).measurable
  have hS_meas (i : Fin m) : Measurable (S i) :=
    Finset.measurable_sum _ fun j _ ↦ (hM.measurable_entry i j).mul measurable_const
  have hexp_tot :
      ∫ ω, Real.exp (-‖(M ω).toEuclideanLin a‖ ^ 2 / 4) ∂P ≤ Real.exp (-((m : ℝ) * μ) / 8) := by
    simp_rw [hprod_exp_eq]
    rw [hexp_indep.integral_fun_prod_eq_prod_integral fun i ↦
      ((hS_meas i).pow_const 2).neg.div_const 4 |>.exp.aestronglyMeasurable]
    calc ∏ i : Fin m, ∫ ω, Real.exp (-S i ω ^ 2 / 4) ∂P
        ≤ ∏ _i : Fin m, Real.exp (-μ / 8) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            fun i _ ↦ hrow_exp i
      _ = Real.exp (-((m : ℝ) * μ) / 8) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  have hexp_tot_int : Integrable (fun ω ↦ Real.exp (-‖(M ω).toEuclideanLin a‖ ^ 2 / 4)) P := by
    have hm : Measurable fun ω ↦ Real.exp (-‖(M ω).toEuclideanLin a‖ ^ 2 / 4) := by
      simp_rw [hS_sq_norm]
      exact ((Finset.measurable_sum _ fun i _ ↦
        (hS_meas i).pow_const 2).neg.div_const 4).exp
    exact (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖(M ω).toEuclideanLin a‖]))
  let E : Set Ω := {ω | ‖(M ω).toEuclideanLin a‖ ≤ (1 / 2) * Real.sqrt ((m : ℝ) * μ)}
  have hsub : E ⊆ {ω | Real.exp (-((m : ℝ) * μ) / 16) ≤
      Real.exp (-‖(M ω).toEuclideanLin a‖ ^ 2 / 4)} := fun ω hω ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hω 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hexp_tot_int (Real.exp (-((m : ℝ) * μ) / 16))
  have hmul : Real.exp (-((m : ℝ) * μ) / 16) * P.real E ≤ Real.exp (-((m : ℝ) * μ) / 8) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hexp_tot)
  calc P.real E
      ≤ Real.exp (-((m : ℝ) * μ) / 8) / Real.exp (-((m : ℝ) * μ) / 16) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
    _ = Real.exp (-((m : ℝ) * μ) / 16) := by rw [← Real.exp_sub]; congr 1; ring

end LazyWalkBounds

/-! ### 5. `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive `[Nontrivial]` witness on `Fin 2`** confirming that all hypotheses and conclusions
of `levyConc_sum_lazyRV_le` are simultaneously satisfiable. -/
theorem exists_nontrivial_lazyRV_lcd_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (ξ : Fin 2 → (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
      iIndepFun ξ P ∧
      (∀ j, IsLazyRV (ξ j) P (1 / 2)) ∧
      ‖WithLp.toLp 2 a‖ = 1 ∧
      (2 / Real.pi) / leastCommonDenom ((1 / 10 : ℝ) ^ 2 / (2 : ℕ)) (1 / 10) a ≤ 1 / 4 ∧
      levyConc (fun ω ↦ ∑ j, ξ j ω * a j) P (1 / 4) ≤
        16 * ((1 / 4) / ((1 / 10 : ℝ) * Real.sqrt (1 / 2)) +
          Real.exp (-2 * (1 / 2) * (1 / 10 : ℝ) ^ 2)) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ lazyMeasure (1 / 2)
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
  obtain ⟨a, ha_norm, ha_lcd, _⟩ := leastCommonDenom_unitVec_unstructured_witness
  have hindep : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hξ : ∀ j : Fin 2, IsLazyRV (ξ j) P (1 / 2) :=
    fun j ↦ isLazyRV_eval_pi 2 (by norm_num) (by norm_num) j
  have hδ : (2 / Real.pi) / leastCommonDenom ((1 / 10 : ℝ) ^ 2 / (2 : ℕ)) (1 / 10) a ≤ 1 / 4 := by
    have hα_eq : (1 / 10 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) = 1 / 200 := by norm_num
    rw [hα_eq]
    have h2pi : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    exact div_le_div₀ zero_le_one h2pi.le (by norm_num) ha_lcd
  have hnt : Nontrivial (Fin 2 → ℝ) := ⟨0, a, fun h0 ↦ by rw [← h0] at ha_norm; simp at ha_norm⟩
  refine ⟨P, ξ, a, hnt, hindep, hξ, ha_norm, hδ, ?_⟩
  exact levyConc_sum_lazyRV_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hindep hξ ha_norm hδ

/-- **Positive `[Nontrivial]` witness on `Fin 2 × Fin 2`** confirming that `IsLazyMatrix` and
`IsLazyMatrix.measureReal_norm_mulVec_le` are inhabited on nontrivial matrices. -/
theorem exists_nontrivial_lazyMatrix_witness :
    ∃ (P : Measure (Fin 2 × Fin 2 → ℝ))
      (M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (a : EuclideanSpace ℝ (Fin 2)),
      Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsLazyMatrix M P (1 / 2) ∧
      ‖a‖ = 1 ∧
      P.real {ω | ‖(M ω).toEuclideanLin a‖ ≤ (1 / 2) * Real.sqrt ((2 : ℕ) * (1 / 2 : ℝ))} ≤
        Real.exp (-((2 : ℕ) * (1 / 2 : ℝ)) / 16) := by
  let P : Measure (Fin 2 × Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 × Fin 2 ↦ lazyMeasure (1 / 2)
  let M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hM : IsLazyMatrix M P (1 / 2) := isLazyMatrix_pi 2 2 (by norm_num) (by norm_num)
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  have ha : ‖a‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) := inferInstance
  refine ⟨P, M, a, hnt, hM, ha, hM.measureReal_norm_mulVec_le (by norm_num) (by norm_num) ha⟩

/-- **Negative witness on `Fin 2`**: the constant zero random variable is not `(1 / 2)`-lazy. -/
theorem not_isLazyRV_zero_fin_two :
    ¬ IsLazyRV (fun _ : Fin 2 → ℝ ↦ (0 : ℝ))
      (Measure.pi fun _ : Fin 2 ↦ lazyMeasure (1 / 2)) (1 / 2) := by
  intro h
  have hsq := h.integral_sq_eq
  simp at hsq

/-- **Negative witness on `Fin 2 × Fin 2` (degenerate zero matrix)**: the constant zero matrix
fails `IsLazyMatrix` at `μ = 1 / 2`. -/
theorem not_isLazyMatrix_zero_fin_two :
    ¬ IsLazyMatrix (fun _ : Fin 2 × Fin 2 → ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (Measure.pi fun _ : Fin 2 × Fin 2 ↦ lazyMeasure (1 / 2)) (1 / 2) := by
  intro h
  have hsq := (h.entry_isLazyRV 0 0).integral_sq_eq
  simp at hsq

/-- **Negative witness on `Fin 2 × Fin 2` (dependent off-diagonal entries)**: a symmetric matrix
whose every marginal entry has law `lazyMeasure (1 / 2)` still fails `IsLazyMatrix` when `(0, 1)`
and `(1, 0)` are coupled. -/
theorem not_isLazyMatrix_coupled_entries_fin_two :
    ∃ (P : Measure (Fin 2 × Fin 2 → ℝ))
      (M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, HasLaw (fun ω ↦ M ω i j) (lazyMeasure (1 / 2)) P) ∧
      ¬ IsLazyMatrix M P (1 / 2) := by
  let P : Measure (Fin 2 × Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 × Fin 2 ↦ lazyMeasure (1 / 2)
  let M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then ω (0, 1) else ω (i, j)
  refine ⟨P, M, fun i j ↦ ?_, fun hM ↦ ?_⟩
  · have hEq : (fun ω : Fin 2 × Fin 2 → ℝ ↦ M ω i j) =
        fun ω ↦ ω (if i = 1 ∧ j = 0 then (0, 1) else (i, j)) := by
      ext ω; dsimp [M]; split_ifs <;> rfl
    rw [hEq]
    exact (measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ lazyMeasure (1 / 2)) _).hasLaw
  · have hind := hM.iIndepFun.indepFun (show ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) by decide)
    have hme := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul ({1} : Set ℝ)
      ({1} : Set ℝ) (measurableSet_singleton 1) (measurableSet_singleton 1))
    rw [ENNReal.toReal_mul] at hme
    simp only [← measureReal_def] at hme
    have hpre : (fun ω ↦ M ω 0 1) ⁻¹' {1} ∩ (fun ω ↦ M ω 1 0) ⁻¹' {1} =
        (fun ω : Fin 2 × Fin 2 → ℝ ↦ ω (0, 1)) ⁻¹' {1} := by
      ext ω; simp [M]
    have h01 : P.real ((fun ω ↦ M ω 0 1) ⁻¹' {1}) = 1 / 4 := by
      have h := (hM.hasLaw 0 1).measureReal_eq (p := (· = 1)) (measurableSet_singleton 1)
      change P.real ((fun ω ↦ M ω 0 1) ⁻¹' {1}) = (lazyMeasure (1 / 2)).real {1} at h
      rw [h, measureReal_def, lazyMeasure_singleton]
      norm_num
    have h10 : P.real ((fun ω ↦ M ω 1 0) ⁻¹' {1}) = 1 / 4 := by
      have h := (hM.hasLaw 1 0).measureReal_eq (p := (· = 1)) (measurableSet_singleton 1)
      change P.real ((fun ω ↦ M ω 1 0) ⁻¹' {1}) = (lazyMeasure (1 / 2)).real {1} at h
      rw [h, measureReal_def, lazyMeasure_singleton]
      norm_num
    have hinter : P.real ((fun ω ↦ M ω 0 1) ⁻¹' {1} ∩ (fun ω ↦ M ω 1 0) ⁻¹' {1}) = 1 / 4 := by
      have hev := (measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ lazyMeasure (1 / 2))
        (0, 1)).hasLaw.measureReal_eq (p := (· = 1)) (measurableSet_singleton 1)
      change P.real ((fun ω : Fin 2 × Fin 2 → ℝ ↦ ω (0, 1)) ⁻¹' {1}) =
        (lazyMeasure (1 / 2)).real {1} at hev
      rw [hpre, hev, measureReal_def, lazyMeasure_singleton]
      norm_num
    rw [hinter, h01, h10] at hme
    norm_num at hme

end Witnesses

end ProbabilityTheory
