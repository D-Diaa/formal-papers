module

public import PaperLib.Probability.MarkovChain.LazyKernel
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fourier Analysis on Integer Lattices, Drift Transience, and Lazy Walk Spectral Bounds

Characteristic-function and Fourier-inversion tools on `Fin d → ℤ`, Chernoff-tilt transience for
biased walks, and quadratic/cubic spectral bounds for lazy random walks:

1. **Characteristic functions, lazy steps, and Fourier inversion**: `fourierTorusBox d`,
   `latticeCharFun μ θ`, convolution factorization, orthogonality, compact Fourier inversion for
   `(μ.convolutionPower n).real {x}`, `lazyStep μ`, `Kernel.stdLazyKernel` identification, and
   `‖(1 + w) / 2‖ ≤ exp (-(1 - Re w) / 4)`.
2. **Non-zero drift transience**: Chernoff exponential tilt yields geometric decay of
   `(μ.convolutionPower n).real {0}` and hence `μ.additiveWalk.IsTransient`.
3. **Quadratic and cubic lazy bounds**: cosine/sine expansions, quadratic upper bound, cubic
   imaginary bound under zero drift, and quadratic lower bound on `fourierTorusBox d` when
   `{z ∈ S | 0 < μ {z}}` generates `Fin d → ℤ`.
4. **Concrete witnesses and sharpness** on `Fin 1 → ℤ` and `Fin 2 → ℤ`.

## Main declarations

* `ProbabilityTheory.fourierTorusBox`, `ProbabilityTheory.latticeCharFun`,
  `ProbabilityTheory.lazyStep`, `ProbabilityTheory.setIntegral_fourierTorusBox_cexp_I_mul_dot`,
  `ProbabilityTheory.ofReal_convolutionPower_real_singleton_eq`,
  `ProbabilityTheory.convolutionPower_real_singleton_le`.
* `ProbabilityTheory.latticeCharFun_lazyStep`, `ProbabilityTheory.additiveWalk_lazyStep`,
  `ProbabilityTheory.norm_sq_add_one_div_two_le`, `ProbabilityTheory.norm_add_one_div_two_le_exp`.
* `ProbabilityTheory.isTransient_additiveWalk_of_drift_ne_zero`,
  `ProbabilityTheory.one_sub_re_latticeCharFun_lazy_eq`,
  `ProbabilityTheory.one_sub_re_latticeCharFun_lazy_le`,
  `ProbabilityTheory.abs_im_latticeCharFun_lazy_le`,
  `ProbabilityTheory.exists_pos_one_sub_re_latticeCharFun_lazy_ge`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Characteristic Functions, Lazy Steps, and Compact Fourier Inversion -/

section FourierInversion

/-- The compact Fourier torus box `[-π, π]^d` in `Fin d → ℝ`. -/
def fourierTorusBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi

/-- Definitional unfolding of `ProbabilityTheory.fourierTorusBox`. -/
theorem fourierTorusBox_def (d : ℕ) :
    fourierTorusBox d = Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi := by rfl

/-- Membership characterization for `ProbabilityTheory.fourierTorusBox`. -/
@[simp, grind =]
theorem mem_fourierTorusBox {d : ℕ} {θ : Fin d → ℝ} :
    θ ∈ fourierTorusBox d ↔ ∀ i : Fin d, θ i ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [fourierTorusBox_def, Set.mem_univ_pi]

/-- `fourierTorusBox d` is a measurable subset of `Fin d → ℝ`. -/
theorem measurableSet_fourierTorusBox (d : ℕ) : MeasurableSet (fourierTorusBox d) := by
  rw [fourierTorusBox_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `fourierTorusBox d` is compact in `Fin d → ℝ`. -/
theorem isCompact_fourierTorusBox (d : ℕ) : IsCompact (fourierTorusBox d) := by
  rw [fourierTorusBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `fourierTorusBox d` has finite Lebesgue measure. -/
theorem volume_fourierTorusBox_lt_top (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (fourierTorusBox d) < ⊤ := by
  rw [fourierTorusBox_def, MeasureTheory.volume_pi_pi, Real.volume_Icc]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- The characteristic function `θ ↦ ∫ z, exp(i ⟨z, θ⟩) dμ` of a measure on `Fin d → ℤ`. -/
def latticeCharFun {d : ℕ} (μ : Measure (Fin d → ℤ)) (θ : Fin d → ℝ) : ℂ :=
  ∫ z : Fin d → ℤ, Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.latticeCharFun`. -/
theorem latticeCharFun_def {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    latticeCharFun (d := d) μ = fun θ ↦
      ∫ z : Fin d → ℤ, Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) ∂μ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.latticeCharFun`. -/
@[simp, grind =]
theorem latticeCharFun_apply {d : ℕ} (μ : Measure (Fin d → ℤ)) (θ : Fin d → ℝ) :
    latticeCharFun μ θ =
      ∫ z : Fin d → ℤ, Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) ∂μ := by
  rfl

private lemma cexp_I_mul_dot_eq {d : ℕ} (z : Fin d → ℤ) (θ : Fin d → ℝ) :
    Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) =
      Complex.exp (((∑ i : Fin d, (z i : ℝ) * θ i : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma norm_cexp_I_mul_dot {d : ℕ} (z : Fin d → ℤ) (θ : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ))‖ = 1 := by
  rw [cexp_I_mul_dot_eq, Complex.norm_exp_ofReal_mul_I]

/-- For a finite measure `μ` on `Fin d → ℤ`, `‖latticeCharFun μ θ‖ ≤ μ.real Set.univ`. -/
theorem norm_latticeCharFun_le_univ_real {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsFiniteMeasure μ] (θ : Fin d → ℝ) : ‖latticeCharFun μ θ‖ ≤ μ.real Set.univ := by
  rw [latticeCharFun_apply]
  simpa using MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun z : Fin d → ℤ ↦ Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)))
    (C := 1) (ae_of_all _ fun z ↦ (norm_cexp_I_mul_dot z θ).le)

/-- For any probability measure `μ` on `Fin d → ℤ`, `‖latticeCharFun μ θ‖ ≤ 1`. -/
theorem norm_latticeCharFun_le_one {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] (θ : Fin d → ℝ) : ‖latticeCharFun μ θ‖ ≤ 1 := by
  simpa [measureReal_def] using norm_latticeCharFun_le_univ_real μ θ

/-- Characteristic function of a Dirac mass on `Fin d → ℤ`. -/
theorem latticeCharFun_dirac {d : ℕ} (z : Fin d → ℤ) (θ : Fin d → ℝ) :
    latticeCharFun (Measure.dirac z) θ =
      Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) := by
  rw [latticeCharFun_apply, integral_dirac' _ z Measurable.of_discrete.stronglyMeasurable]

/-- Characteristic function of the point mass at `0` is identically `1`. -/
theorem latticeCharFun_dirac_zero {d : ℕ} (θ : Fin d → ℝ) :
    latticeCharFun (Measure.dirac (0 : Fin d → ℤ)) θ = 1 := by
  rw [latticeCharFun_dirac]; simp

private lemma integrable_cexp_I_mul_dot {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsFiniteMeasure μ] (θ : Fin d → ℝ) : Integrable (fun z : Fin d → ℤ ↦
      Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ))) μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ (norm_cexp_I_mul_dot z θ).le)

/-- Characteristic function of an additive convolution on `Fin d → ℤ` factors as a product. -/
theorem latticeCharFun_conv {d : ℕ} (μ ν : Measure (Fin d → ℤ)) (θ : Fin d → ℝ) :
    latticeCharFun (μ ∗ ν) θ = latticeCharFun μ θ * latticeCharFun ν θ := by
  let g : (Fin d → ℤ) → ℂ := fun z ↦
    Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ))
  have hmap : ∫ z, g z ∂(μ ∗ ν) = ∫ p : (Fin d → ℤ) × (Fin d → ℤ), g (p.1 + p.2) ∂(μ.prod ν) :=
    MeasureTheory.integral_map measurable_add.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
  have hmul : (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ g (p.1 + p.2)) = fun p ↦ g p.1 * g p.2 := by
    ext p; simp only [g, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
      Complex.exp_add]
  rw [latticeCharFun_apply, latticeCharFun_apply, latticeCharFun_apply]
  change ∫ z, g z ∂(μ ∗ ν) = (∫ z, g z ∂μ) * (∫ z, g z ∂ν)
  rw [hmap, hmul]; exact MeasureTheory.integral_prod_mul g g

/-- Characteristic function of the `n`-th convolution power on `Fin d → ℤ`. -/
theorem latticeCharFun_convolutionPower {d : ℕ} (μ : Measure (Fin d → ℤ))
    (n : ℕ) (θ : Fin d → ℝ) :
    latticeCharFun (μ.convolutionPower n) θ = (latticeCharFun μ θ) ^ n := by
  induction n with
  | zero => rw [Measure.convolutionPower_zero, latticeCharFun_dirac_zero, pow_zero]
  | succ n ih => rw [Measure.convolutionPower_succ, latticeCharFun_conv, ih, pow_succ]

/-- Multidimensional integer character orthogonality on `fourierTorusBox d`. -/
theorem setIntegral_fourierTorusBox_cexp_I_mul_dot (d : ℕ) (x : Fin d → ℤ) :
    ∫ θ in fourierTorusBox d,
      Complex.exp (Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) =
        if x = 0 then ((2 * Real.pi : ℂ) ^ d) else 0 := by
  have hprod : (fun θ : Fin d → ℝ ↦
      Complex.exp (Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ))) =
      fun θ : Fin d → ℝ ↦ ∏ i : Fin d, Complex.exp (Complex.I * (θ i : ℂ) * (x i : ℂ)) := by
    ext θ; rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  have hrest : (volume : Measure (Fin d → ℝ)).restrict (fourierTorusBox d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) := by
    rw [fourierTorusBox_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have : ∀ _ : Fin d,
      IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) :=
    fun _ ↦ isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [hprod, hrest, MeasureTheory.integral_fintype_prod_eq_prod
    (fun i (t : ℝ) ↦ Complex.exp (Complex.I * (t : ℂ) * (x i : ℂ)))]
  simp_rw [setIntegral_Icc_cexp_I_mul_intCast]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim)

/-- Compact Fourier inversion on `fourierTorusBox d` for any finite measure on `Fin d → ℤ`. -/
theorem ofReal_measureReal_singleton_eq_inv_two_pi_pow_mul_setIntegral
    {d : ℕ} (ν : Measure (Fin d → ℤ)) [IsFiniteMeasure ν] (x : Fin d → ℤ) :
    (ν.real {x} : ℂ) = ((2 * (Real.pi : ℂ)) ^ d)⁻¹ * ∫ θ in fourierTorusBox d,
      Complex.exp (-Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) * latticeCharFun ν θ := by
  let μB : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (fourierTorusBox d)
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr (volume_fourierTorusBox_lt_top d).ne
  let F : (Fin d → ℝ) → (Fin d → ℤ) → ℂ := fun θ z ↦
    Complex.exp (Complex.I * ∑ i : Fin d, ((z i - x i : ℤ) : ℂ) * (θ i : ℂ))
  have hF_int : Integrable (Function.uncurry F) (μB.prod ν) := by
    refine Integrable.of_bound (Complex.continuous_exp.measurable.comp (measurable_const.mul <|
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_of_countable fun z : Fin d → ℤ ↦ ((z i - x i : ℤ) : ℂ)).comp
          measurable_snd).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_fst)))).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ (norm_cexp_I_mul_dot (p.2 - x) p.1).le)
  have hleft : ∀ θ : Fin d → ℝ,
      Complex.exp (-Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) * latticeCharFun ν θ =
        ∫ z, F θ z ∂ν := fun θ ↦ by
    rw [latticeCharFun_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hright : ∀ z : Fin d → ℤ,
      ∫ θ, F θ z ∂μB = ({x} : Set (Fin d → ℤ)).indicator (fun _ ↦ (2 * Real.pi : ℂ) ^ d) z :=
    fun z ↦ by
    change ∫ θ in fourierTorusBox d,
      Complex.exp (Complex.I * ∑ i : Fin d, (((z - x) i : ℤ) : ℂ) * (θ i : ℂ)) = _
    rw [setIntegral_fourierTorusBox_cexp_I_mul_dot d (z - x)]
    by_cases hzx : z = x <;> simp [hzx, sub_ne_zero.mpr]
  have hEq : ∫ θ in fourierTorusBox d,
      Complex.exp (-Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) * latticeCharFun ν θ =
      (ν.real {x} : ℂ) * (2 * Real.pi : ℂ) ^ d := by
    calc ∫ θ in fourierTorusBox d,
          Complex.exp (-Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) * latticeCharFun ν θ
        = ∫ θ, ∫ z, F θ z ∂ν ∂μB := by simp_rw [hleft]; rfl
      _ = ∫ z, ∫ θ, F θ z ∂μB ∂ν := MeasureTheory.integral_integral_swap hF_int
      _ = ∫ z, ({x} : Set (Fin d → ℤ)).indicator (fun _ ↦ (2 * Real.pi : ℂ) ^ d) z ∂ν := by
            simp_rw [hright]
      _ = (ν.real {x} : ℂ) * (2 * Real.pi : ℂ) ^ d := by
            rw [integral_indicator (measurableSet_singleton x), setIntegral_const,
              Complex.real_smul]
  rw [hEq, mul_comm ((ν.real {x} : ℂ)), inv_mul_cancel_left₀
    (pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))]

/-- Compact Fourier inversion on `fourierTorusBox d` for `n`-step convolution powers. -/
theorem ofReal_convolutionPower_real_singleton_eq {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] (n : ℕ) (x : Fin d → ℤ) :
    (((μ.convolutionPower n).real {x} : ℝ) : ℂ) = ((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
      ∫ θ in fourierTorusBox d, Complex.exp (-Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) *
        (latticeCharFun μ θ) ^ n := by
  rw [ofReal_measureReal_singleton_eq_inv_two_pi_pow_mul_setIntegral (μ.convolutionPower n) x]
  simp_rw [latticeCharFun_convolutionPower]

/-- Fourier modulus upper bound for `n`-step transition probabilities on `Fin d → ℤ`. -/
theorem convolutionPower_real_singleton_le {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] (n : ℕ) (x : Fin d → ℤ) :
    (μ.convolutionPower n).real {x} ≤
      ((2 * Real.pi) ^ d)⁻¹ * ∫ θ in fourierTorusBox d, ‖latticeCharFun μ θ‖ ^ n := by
  rw [← Complex.norm_of_nonneg (measureReal_nonneg : 0 ≤ (μ.convolutionPower n).real {x}),
    ofReal_convolutionPower_real_singleton_eq μ n x, norm_mul, norm_inv, norm_pow,
    show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]]
  refine mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all _ fun θ ↦ ?_))) (by positivity)
  dsimp only
  rw [norm_mul, show Complex.exp (-Complex.I * ∑ i : Fin d, (x i : ℂ) * (θ i : ℂ)) =
      Complex.exp (((-(∑ i : Fin d, (x i : ℝ) * θ i) : ℝ) : ℂ) * Complex.I) by
      congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]

/-- The standard lazy step measure `(1 / 2) • δ₀ + (1 / 2) • μ` on a measurable space with `0`. -/
def lazyStep {α : Type*} [MeasurableSpace α] [Zero α] (μ : Measure α) : Measure α :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • μ

/-- Definitional unfolding of `ProbabilityTheory.lazyStep`. -/
theorem lazyStep_def {α : Type*} [MeasurableSpace α] [Zero α] (μ : Measure α) :
    lazyStep μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • μ := by rfl

/-- Set evaluation of `ProbabilityTheory.lazyStep`. -/
@[simp, grind =]
theorem lazyStep_apply {α : Type*} [MeasurableSpace α] [Zero α] (μ : Measure α) (s : Set α) :
    lazyStep μ s = (1 / 2 : ℝ≥0∞) * Measure.dirac 0 s + (1 / 2 : ℝ≥0∞) * μ s := by
  simp [lazyStep_def]

/-- `lazyStep μ` is s-finite whenever `μ` is s-finite. -/
instance instSFiniteLazyStep {α : Type*} [MeasurableSpace α] [Zero α]
    (μ : Measure α) [SFinite μ] : SFinite (lazyStep μ) := by rw [lazyStep_def]; infer_instance

/-- `lazyStep μ` is a finite measure whenever `μ` is finite. -/
instance instIsFiniteMeasureLazyStep {α : Type*} [MeasurableSpace α] [Zero α]
    (μ : Measure α) [IsFiniteMeasure μ] : IsFiniteMeasure (lazyStep μ) :=
  ⟨by rw [lazyStep_apply, Measure.dirac_apply_of_mem (Set.mem_univ 0), mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top (by norm_num) (by norm_num),
        ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num))
          (measure_lt_top μ univ)⟩⟩

/-- `lazyStep μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureLazyStep {α : Type*} [MeasurableSpace α] [Zero α]
    (μ : Measure α) [IsProbabilityMeasure μ] : IsProbabilityMeasure (lazyStep μ) where
  measure_univ := by
    rw [lazyStep_apply, Measure.dirac_apply_of_mem (Set.mem_univ 0), measure_univ, mul_one]
    simp only [one_div, ENNReal.inv_two_add_inv_two]

/-- Characteristic function of the lazy step measure `lazyStep μ`. -/
theorem latticeCharFun_lazyStep {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsFiniteMeasure μ] (θ : Fin d → ℝ) :
    latticeCharFun (lazyStep μ) θ = (1 + latticeCharFun μ θ) / 2 := by
  have h1 := (integrable_cexp_I_mul_dot (Measure.dirac 0) θ).smul_measure
    (c := (1 / 2 : ℝ≥0∞)) (by norm_num)
  have h2 := (integrable_cexp_I_mul_dot μ θ).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by norm_num)
  rw [latticeCharFun_apply, lazyStep_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (1 / 2 : ℂ) := by norm_num [ENNReal.toReal_div]
  change (((1 / 2 : ℝ≥0∞).toReal) • latticeCharFun (Measure.dirac 0) θ +
    ((1 / 2 : ℝ≥0∞).toReal) • latticeCharFun μ θ) = (1 + latticeCharFun μ θ) / 2
  rw [latticeCharFun_dirac_zero, Complex.real_smul, Complex.real_smul, hhalf]; ring

/-- The additive walk kernel of `lazyStep μ` equals the standard lazy Markov kernel of
`μ.additiveWalk`. -/
theorem additiveWalk_lazyStep {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ] :
    (lazyStep μ).additiveWalk = (μ.additiveWalk).stdLazyKernel := by
  ext a s hs
  rw [Measure.additiveWalk_apply' _ a hs, Kernel.stdLazyKernel_apply_set, lazyStep_apply,
    Measure.additiveWalk_apply' μ a hs, Measure.dirac_apply' a hs,
    Measure.dirac_apply' 0 ((measurable_const_add a) hs),
    show ((fun b : α ↦ a + b) ⁻¹' s).indicator (1 : α → ℝ≥0∞) 0 = s.indicator 1 a by
      by_cases h : a ∈ s <;> simp [h], one_div]

/-- Counting-measure irreducibility is preserved by `lazyStep`. -/
theorem isIrreducible_count_additiveWalk_lazyStep_iff {α : Type*} [MeasurableSpace α]
    [AddMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ] :
    Kernel.IsIrreducible Measure.count (lazyStep μ).additiveWalk ↔
      Kernel.IsIrreducible Measure.count μ.additiveWalk := by
  rw [additiveWalk_lazyStep μ]; exact Kernel.isIrreducible_count_stdLazyKernel_iff μ.additiveWalk

/-- Unit-disk squared contraction inequality for lazy characteristic functions:
for `‖w‖ ≤ 1`, `‖(1 + w) / 2‖ ^ 2 ≤ 1 - (1 - w.re) / 2`. -/
theorem norm_sq_add_one_div_two_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 + w) / 2‖ ^ 2 ≤ 1 - (1 - w.re) / 2 := by
  have hnorm_sq : ‖1 + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]; ring
  have hw_sq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h0; linarith
  rw [show ‖(1 + w) / 2‖ ^ 2 = ‖1 + w‖ ^ 2 / 4 by
    rw [norm_div, Complex.norm_ofNat, div_pow]; norm_num, hnorm_sq]; linarith

/-- Exponential contraction inequality for lazy characteristic functions:
for `‖w‖ ≤ 1`, `‖(1 + w) / 2‖ ≤ Real.exp (-(1 - w.re) / 4)`. -/
theorem norm_add_one_div_two_le_exp {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 + w) / 2‖ ≤ Real.exp (-(1 - w.re) / 4) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  calc ‖(1 + w) / 2‖ ^ 2 ≤ 1 - (1 - w.re) / 2 := norm_sq_add_one_div_two_le hw
    _ = -(1 - w.re) / 2 + 1 := by ring
    _ ≤ Real.exp (-(1 - w.re) / 2) := Real.add_one_le_exp _
    _ = Real.exp (-(1 - w.re) / 4 + -(1 - w.re) / 4) := by congr 1; ring
    _ = Real.exp (-(1 - w.re) / 4) ^ 2 := by rw [Real.exp_add, sq]

/-- Exponential bound on `‖latticeCharFun (lazyStep μ) θ‖` in terms of `1 - Re`. -/
theorem norm_latticeCharFun_lazyStep_le_exp {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] (θ : Fin d → ℝ) :
    ‖latticeCharFun (lazyStep μ) θ‖ ≤
      Real.exp (-(1 - (latticeCharFun (lazyStep μ) θ).re) / 2) := by
  have hre : 1 - (latticeCharFun μ θ).re = 2 * (1 - (latticeCharFun (lazyStep μ) θ).re) := by
    rw [latticeCharFun_lazyStep]; simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    ring
  calc ‖latticeCharFun (lazyStep μ) θ‖ = ‖(1 + latticeCharFun μ θ) / 2‖ := by
        rw [latticeCharFun_lazyStep]
    _ ≤ Real.exp (-(1 - (latticeCharFun μ θ).re) / 4) :=
        norm_add_one_div_two_le_exp (norm_latticeCharFun_le_one μ θ)
    _ = Real.exp (-(1 - (latticeCharFun (lazyStep μ) θ).re) / 2) := by rw [hre]; congr 1; ring

end FourierInversion

/-! ### Non-Zero Drift Transience via Chernoff Tilt -/

section DriftTransience

/-- On a space with measurable singletons, if a probability measure `μ` assigns mass `1` to a
finite set `S`, then the singleton weights `μ.real {z}` over `S` sum to `1`. -/
theorem sum_measureReal_singleton_eq_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ]
    {S : Finset α} (hS : μ (S : Set α) = 1) : ∑ z ∈ S, μ.real {z} = 1 := by
  have hint : IntegrableOn (fun _ : α ↦ (1 : ℝ)) (S : Set α) μ :=
    integrableOn_const (measure_ne_top μ _)
  have h1 : ∫ _ in (S : Set α), (1 : ℝ) ∂μ = ∑ z ∈ S, μ.real {z} := by
    simp [MeasureTheory.setIntegral_finset S hint]
  have h2 : ∫ _ in (S : Set α), (1 : ℝ) ∂μ = μ.real (S : Set α) := by simp [smul_eq_mul]
  rw [← h1, h2, measureReal_def, hS, ENNReal.toReal_one]

private lemma restrict_finset_eq_self {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsProbabilityMeasure μ] {S : Finset α} (hS : μ (S : Set α) = 1) :
    μ.restrict (S : Set α) = μ := by
  have hcompl : μ (S : Set α)ᶜ = 0 := by
    rw [measure_compl S.measurableSet (measure_ne_top μ _), hS, measure_univ, tsub_self]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)

private lemma integrableOn_finset_of_isFiniteMeasure {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    (S : Finset α) (f : α → E) : IntegrableOn f (S : Set α) μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact (integrableOn_singleton (f := f) (x := a) (hx := measure_lt_top μ {a})).union ih

private lemma integral_eq_finsetSum_of_measure_eq_one {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsProbabilityMeasure μ] {S : Finset α} (hS : μ (S : Set α) = 1)
    (f : α → E) : ∫ z, f z ∂μ = ∑ z ∈ S, μ.real {z} • f z := by
  calc ∫ z, f z ∂μ = ∫ z in (S : Set α), f z ∂μ := by nth_rw 1 [← restrict_finset_eq_self hS]
    _ = ∑ z ∈ S, μ.real {z} • f z :=
        MeasureTheory.setIntegral_finset S (integrableOn_finset_of_isFiniteMeasure S f)

private lemma lintegral_eq_finsetSum_of_measure_eq_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ]
    {S : Finset α} (hS : μ (S : Set α) = 1) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂μ = ∑ z ∈ S, f z * μ {z} := by
  calc ∫⁻ z, f z ∂μ = ∫⁻ z in (S : Set α), f z ∂μ := by nth_rw 1 [← restrict_finset_eq_self hS]
    _ = ∑ z ∈ S, f z * μ {z} := MeasureTheory.lintegral_finset S f

/-- Exponential moment decay for finitely supported random walks on `Fin d → ℤ` with non-zero
mean drift: `(μ.convolutionPower n).real {0}` is summable over `n : ℕ`. -/
theorem summable_convolutionPower_real_zero_of_drift_ne_zero {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hm : (fun i : Fin d ↦ ∑ z ∈ S, μ.real {z} * (z i : ℝ)) ≠ 0) :
    Summable fun n : ℕ ↦ (μ.convolutionPower n).real {0} := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
  let m₀ : ℝ := ∑ z ∈ S, μ.real {z} * (z i₀ : ℝ)
  have hm₀ : m₀ ≠ 0 := hi₀
  let sgn : ℝ := if 0 < m₀ then 1 else -1
  have hsgn_mul : sgn * m₀ = |m₀| := by
    by_cases hpos : 0 < m₀
    · simp [sgn, hpos, abs_of_pos hpos]
    · simp [sgn, hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hm₀)]
  let a : (Fin d → ℤ) → ℝ := fun z ↦ sgn * (z i₀ : ℝ)
  let g : ℝ → ℝ := fun t ↦ ∑ z ∈ S, μ.real {z} * Real.exp (-t * a z)
  have hg0 : g 0 = 1 := by simp [g, sum_measureReal_singleton_eq_one hS]
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have hg_deriv : HasDerivAt g (-|m₀|) 0 := by
    have hterm : ∀ z ∈ S, HasDerivAt (fun t : ℝ ↦ μ.real {z} * Real.exp (-t * a z))
        (μ.real {z} * (-a z)) 0 := fun z _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const (a z)).exp).const_mul (μ.real {z})
    have hval : (∑ z ∈ S, μ.real {z} * (-a z)) = -|m₀| := by
      calc ∑ z ∈ S, μ.real {z} * (-a z)
          = -sgn * ∑ z ∈ S, μ.real {z} * (z i₀ : ℝ) := by
            simp only [a]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
        _ = -(sgn * m₀) := by simp [m₀]
        _ = -|m₀| := by rw [hsgn_mul]
    have hsum := HasDerivAt.fun_sum hterm
    simp only [mul_neg, Finset.sum_neg_distrib] at hval hsum; rwa [hval] at hsum
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (0 + t) - g 0)) (𝓝[>] 0) (𝓝 (-|m₀|)) := by
    simpa [smul_eq_mul] using hg_deriv.tendsto_slope_zero_right
  obtain ⟨t, ht_neg, ht_pos⟩ :=
    (Filter.Eventually.and (htend.eventually (Iio_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr hm₀))))
      (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t)).exists
  rw [zero_add, hg0] at ht_neg
  have hgt_lt_one : g t < 1 := by
    have : g t - 1 < 0 := by nlinarith [inv_pos.mpr ht_pos]
    linarith
  let f : (Fin d → ℤ) → ℝ := fun z ↦ Real.exp (-t * a z)
  have hf_add : ∀ x y : (Fin d → ℤ), f (x + y) = f x * f y := fun x y ↦ by
    simp only [f, a, Pi.add_apply, Int.cast_add]; rw [← Real.exp_add]; congr 1; ring
  have hf_lint_one : ∫⁻ z, ENNReal.ofReal (f z) ∂μ = ENNReal.ofReal (g t) := by
    rw [lintegral_eq_finsetSum_of_measure_eq_one hS,
      Finset.sum_congr rfl fun z _ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {z}), ← measureReal_def,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm], ← ENNReal.ofReal_sum_of_nonneg
        (fun z _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)]
  have hf_lint_pow : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal (f z) ∂(μ.convolutionPower n) =
      (ENNReal.ofReal (g t)) ^ n := fun n ↦ by
    induction n with
    | zero =>
      rw [Measure.convolutionPower_zero, lintegral_dirac' 0 Measurable.of_discrete, pow_zero]
      simp [f, a]
    | succ n ih =>
      rw [Measure.lintegral_convolutionPower_succ μ n _ Measurable.of_discrete]
      have hinner : ∀ x : Fin d → ℤ,
          ∫⁻ y, ENNReal.ofReal (f (x + y)) ∂μ = ENNReal.ofReal (f x) * ENNReal.ofReal (g t) :=
        fun x ↦ by
        simp_rw [fun y ↦ show ENNReal.ofReal (f (x + y)) =
          ENNReal.ofReal (f x) * ENNReal.ofReal (f y) by
          rw [hf_add x y, ENNReal.ofReal_mul (Real.exp_pos _).le]]
        rw [lintegral_const_mul _ Measurable.of_discrete, hf_lint_one]
      simp_rw [hinner]; rw [lintegral_mul_const _ Measurable.of_discrete, ih, pow_succ]
  have hbound : ∀ n : ℕ, (μ.convolutionPower n).real {0} ≤ (g t) ^ n := fun n ↦ by
    have hle_enn : (μ.convolutionPower n) {0} ≤ ENNReal.ofReal ((g t) ^ n) := by
      have hind : ({0} : Set (Fin d → ℤ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤
          fun z ↦ ENNReal.ofReal (f z) := fun z ↦ by
        by_cases hz : z = 0 <;> simp [hz, f, a]
      calc (μ.convolutionPower n) {0}
          = ∫⁻ z, ({0} : Set (Fin d → ℤ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
              ∂(μ.convolutionPower n) := by
            rw [lintegral_indicator_const (measurableSet_singleton 0), one_mul]
        _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(μ.convolutionPower n) := lintegral_mono hind
        _ = ENNReal.ofReal ((g t) ^ n) := by rw [hf_lint_pow n, ENNReal.ofReal_pow (hg_nn t) n]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [← measureReal_def, ENNReal.toReal_ofReal (pow_nonneg (hg_nn t) n)] at hreal
  exact (summable_geometric_of_lt_one (hg_nn t) hgt_lt_one).of_nonneg_of_le
    (fun _ ↦ measureReal_nonneg) hbound

/-- **Non-zero drift transience via Chernoff tilt**: if a finitely supported probability measure
`μ` on `Fin d → ℤ` has non-zero mean drift, then `μ.additiveWalk` is transient at every state
`x : Fin d → ℤ`. -/
theorem isTransient_additiveWalk_of_drift_ne_zero {d : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)} (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hm : (fun i : Fin d ↦ ∑ z ∈ S, μ.real {z} * (z i : ℝ)) ≠ 0) (x : Fin d → ℤ) :
    μ.additiveWalk.IsTransient x := by
  have hpow : ∀ n : ℕ, (μ.additiveWalk ^ n) x {x} =
      ENNReal.ofReal ((μ.convolutionPower n).real {0}) := fun n ↦ by
    rw [Measure.additiveWalk_pow μ n, Measure.additiveWalk_apply' _ x (measurableSet_singleton x),
      show (fun b : Fin d → ℤ ↦ x + b) ⁻¹' {x} = {0} by ext b; simp,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlt_top : ∑' n : ℕ, (μ.additiveWalk ^ n) x {x} < ⊤ := by
    simp_rw [hpow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
      (summable_convolutionPower_real_zero_of_drift_ne_zero hS hm)]
    exact ENNReal.ofReal_lt_top
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]; exact hlt_top.ne

end DriftTransience

/-! ### Quadratic Form and Lazy Characteristic Function Bounds for Zero-Drift Walks -/

section LazyBounds

private lemma latticeCharFun_eq_finsetSum {d : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)} (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (θ : Fin d → ℝ) : latticeCharFun μ θ = ∑ z ∈ S,
      (μ.real {z} : ℂ) * Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) := by
  rw [latticeCharFun_apply, integral_eq_finsetSum_of_measure_eq_one hS]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [Complex.real_smul]

/-- Exact cosine expansion of `1 - Re(latticeCharFun (lazyStep μ) θ)` for a finitely supported
probability measure `μ` on `Fin d → ℤ`. -/
theorem one_sub_re_latticeCharFun_lazy_eq {d : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)} (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (θ : Fin d → ℝ) :
    1 - (latticeCharFun (lazyStep μ) θ).re =
      (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) := by
  have hre : (latticeCharFun μ θ).re =
      ∑ z ∈ S, μ.real {z} * Real.cos (∑ i : Fin d, (z i : ℝ) * θ i) := by
    rw [latticeCharFun_eq_finsetSum hS, Complex.re_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [Complex.re_ofReal_mul, cexp_I_mul_dot_eq, Complex.exp_ofReal_mul_I_re]
  rw [show 1 - (latticeCharFun (lazyStep μ) θ).re = (1 - (latticeCharFun μ θ).re) / 2 by
    rw [latticeCharFun_lazyStep]; simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    ring, hre]
  calc (1 - ∑ z ∈ S, μ.real {z} * Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) / 2
      = (1 / 2 : ℝ) * (∑ z ∈ S, μ.real {z} -
          ∑ z ∈ S, μ.real {z} * Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) := by
        rw [sum_measureReal_singleton_eq_one hS]; ring
    _ = (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) := by
        rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Exact sine expansion of `Im(latticeCharFun (lazyStep μ) θ)` for a finitely supported
probability measure `μ` on `Fin d → ℤ`. -/
theorem im_latticeCharFun_lazy_eq {d : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)} (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (θ : Fin d → ℝ) :
    (latticeCharFun (lazyStep μ) θ).im =
      (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) := by
  have him : (latticeCharFun μ θ).im =
      ∑ z ∈ S, μ.real {z} * Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) := by
    rw [latticeCharFun_eq_finsetSum hS, Complex.im_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [Complex.im_ofReal_mul, cexp_I_mul_dot_eq, Complex.exp_ofReal_mul_I_im]
  rw [latticeCharFun_lazyStep]
  simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add]; rw [him]; ring

/-- Quadratic upper bound for `1 - Re(latticeCharFun (lazyStep μ) θ)`. -/
theorem one_sub_re_latticeCharFun_lazy_le {d : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)} (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (θ : Fin d → ℝ) :
    1 - (latticeCharFun (lazyStep μ) θ).re ≤
      ((1 / 4 : ℝ) * ∑ z ∈ S, μ.real {z} * ∑ i : Fin d, (z i : ℝ) ^ 2) *
        ∑ i : Fin d, θ i ^ 2 := by
  rw [one_sub_re_latticeCharFun_lazy_eq hS]
  let B : ℝ := ∑ i : Fin d, θ i ^ 2
  have hterm : ∀ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) ≤
      μ.real {z} * ((1 / 2 : ℝ) * (∑ i : Fin d, (z i : ℝ) ^ 2) * B) := fun z _ ↦
    mul_le_mul_of_nonneg_left (by
      have hcos := Real.one_sub_sq_div_two_le_cos (x := ∑ i : Fin d, (z i : ℝ) * θ i)
      linarith [Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (z i : ℝ)) θ])
      measureReal_nonneg
  calc (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i))
      ≤ (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * ((1 / 2 : ℝ) * (∑ i : Fin d, (z i : ℝ) ^ 2) * B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = ((1 / 4 : ℝ) * ∑ z ∈ S, μ.real {z} * ∑ i : Fin d, (z i : ℝ) ^ 2) * B := by
        rw [Finset.mul_sum (s := S), Finset.mul_sum (s := S), Finset.sum_mul (s := S)]
        exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Cubic imaginary bound for `|(latticeCharFun (lazyStep μ) θ).im|` under zero drift. -/
theorem abs_im_latticeCharFun_lazy_le {d : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)} (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hm : ∀ i : Fin d, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0) (θ : Fin d → ℝ) :
    |(latticeCharFun (lazyStep μ) θ).im| ≤
      ((1 / 12 : ℝ) * ∑ z ∈ S, μ.real {z} * (∑ i : Fin d, (z i : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) *
        (∑ i : Fin d, θ i ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [im_latticeCharFun_lazy_eq hS]
  have hmean_dot : ∑ z ∈ S, μ.real {z} * ∑ i : Fin d, (z i : ℝ) * θ i = 0 := by
    calc ∑ z ∈ S, μ.real {z} * ∑ i : Fin d, (z i : ℝ) * θ i
        = ∑ z ∈ S, ∑ i : Fin d, (μ.real {z} * (z i : ℝ)) * θ i :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin d, (∑ z ∈ S, μ.real {z} * (z i : ℝ)) * θ i := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
      _ = 0 := by simp [hm]
  have hdiff : ∑ z ∈ S, μ.real {z} * Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) =
      ∑ z ∈ S, μ.real {z} *
        (Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) - ∑ i : Fin d, (z i : ℝ) * θ i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hmean_dot, sub_zero]
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri : |∑ z ∈ S, μ.real {z} *
      (Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) - ∑ i : Fin d, (z i : ℝ) * θ i)| ≤
      ∑ z ∈ S, μ.real {z} *
        |Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) - ∑ i : Fin d, (z i : ℝ) * θ i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun z _ ↦ by rw [abs_mul, abs_of_nonneg measureReal_nonneg])
  let B32 : ℝ := (∑ i : Fin d, θ i ^ 2) ^ ((3 : ℝ) / 2)
  have hterm : ∀ z ∈ S,
      μ.real {z} * |Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) - ∑ i : Fin d, (z i : ℝ) * θ i| ≤
        μ.real {z} * ((1 / 6 : ℝ) * ((∑ i : Fin d, (z i : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * B32)) :=
    fun z _ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    let u : ℝ := ∑ i : Fin d, (z i : ℝ) * θ i
    let A : ℝ := ∑ i : Fin d, (z i : ℝ) ^ 2
    let B : ℝ := ∑ i : Fin d, θ i ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsin : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact Real.abs_sub_sin_le u
    have hu_le : |u| ≤ Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (z i : ℝ)) θ)
    have hcube : |u| ^ 3 ≤ A ^ ((3 : ℝ) / 2) * B ^ ((3 : ℝ) / 2) := by
      calc |u| ^ 3 ≤ (Real.sqrt (A * B)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_le 3
        _ = (A * B) ^ (((1 : ℝ) / 2) * ((3 : ℕ) : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hA hB)]
        _ = A ^ ((3 : ℝ) / 2) * B ^ ((3 : ℝ) / 2) := by
            rw [show ((1 : ℝ) / 2) * ((3 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num, Real.mul_rpow hA hB]
    linarith
  calc (1 / 2 : ℝ) * |∑ z ∈ S, μ.real {z} *
        (Real.sin (∑ i : Fin d, (z i : ℝ) * θ i) - ∑ i : Fin d, (z i : ℝ) * θ i)|
      ≤ (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * ((1 / 6 : ℝ) *
          ((∑ i : Fin d, (z i : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * B32)) :=
        mul_le_mul_of_nonneg_left (htri.trans (Finset.sum_le_sum hterm)) (by norm_num)
    _ = ((1 / 12 : ℝ) * ∑ z ∈ S, μ.real {z} * (∑ i : Fin d, (z i : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) *
          B32 := by
        simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma quadratic_form_pos_on_sphere {d : ℕ} (hd : 0 < d) {μ : Measure (Fin d → ℤ)}
    {Spos : Finset (Fin d → ℤ)} (hSpos_gen : AddSubgroup.closure (Spos : Set (Fin d → ℤ)) = ⊤)
    (hSpos_pos : ∀ z ∈ Spos, 0 < μ.real {z}) :
    ∃ lamMin > 0, ∀ θ : Fin d → ℝ,
      lamMin * ∑ i : Fin d, θ i ^ 2 ≤
        ∑ z ∈ Spos, μ.real {z} * (∑ i : Fin d, (z i : ℝ) * θ i) ^ 2 := by
  let Q : (Fin d → ℝ) → ℝ := fun v ↦ ∑ z ∈ Spos, μ.real {z} * (∑ i : Fin d, (z i : ℝ) * v i) ^ 2
  have hQ_nn : ∀ v, 0 ≤ Q v := fun v ↦
    Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  let sphere : Set (Fin d → ℝ) := {v : Fin d → ℝ | ∑ i : Fin d, v i ^ 2 = 1}
  have hsphere_compact : IsCompact sphere := by
    have hsub : sphere ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := fun v hv i _ ↦
      abs_le_of_sq_le_sq' (by simpa using (Finset.single_le_sum
        (f := fun j : Fin d ↦ v j ^ 2) (fun j _ ↦ sq_nonneg (v j))
        (Finset.mem_univ i)).trans_eq hv) zero_le_one
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) hsub
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hsphere_compact.exists_isMinOn
    ⟨Pi.single ⟨0, hd⟩ 1, by simp [sphere, Pi.single_apply]⟩
    (by fun_prop : Continuous Q).continuousOn
  have hQ_pos : 0 < Q v₀ := by
    refine lt_of_le_of_ne (hQ_nn v₀) (Ne.symm fun hzero ↦ ?_)
    have hterm_zero : ∀ z ∈ Spos, μ.real {z} * (∑ i : Fin d, (z i : ℝ) * v₀ i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg measureReal_nonneg (sq_nonneg _)).mp hzero
    let φ : (Fin d → ℤ) →+ ℝ :=
      { toFun := fun z ↦ ∑ i : Fin d, (z i : ℝ) * v₀ i
        map_zero' := by simp
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
    have hker : (Spos : Set (Fin d → ℤ)) ⊆ φ.ker := fun z hz ↦ by
      rcases mul_eq_zero.mp (hterm_zero z hz) with hμ0 | hsq0
      · exact False.elim ((hSpos_pos z hz).ne' hμ0)
      · exact sq_eq_zero_iff.mp hsq0
    have hker_top : φ.ker = ⊤ := top_unique (hSpos_gen ▸ (AddSubgroup.closure_le _).mpr hker)
    have hv₀_zero : ∀ j : Fin d, v₀ j = 0 := fun j ↦ by
      simpa [φ, Pi.single_apply] using (hker_top ▸ trivial : Pi.single j (1 : ℤ) ∈ φ.ker)
    have hsum1 : ∑ i : Fin d, v₀ i ^ 2 = 1 := hv₀_mem
    have hsum0 : ∑ i : Fin d, v₀ i ^ 2 = 0 := by simp [hv₀_zero]
    linarith
  refine ⟨Q v₀, hQ_pos, fun θ ↦ ?_⟩
  by_cases hθ0 : ∑ i : Fin d, θ i ^ 2 = 0
  · rw [hθ0, mul_zero]; exact hQ_nn θ
  · have hθ_pos : 0 < ∑ i : Fin d, θ i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hθ0)
    let r : ℝ := Real.sqrt (∑ i : Fin d, θ i ^ 2)
    have hmin : Q v₀ ≤ Q (fun i ↦ θ i / r) := hv₀_min (by
      simp only [sphere, Set.mem_ofPred_eq, div_pow, ← Finset.sum_div, r, Real.sq_sqrt hθ_pos.le]
      exact div_self hθ_pos.ne')
    have hscale : Q (fun i ↦ θ i / r) = (∑ i : Fin d, θ i ^ 2)⁻¹ * Q θ := by
      simp only [Q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show ∑ i : Fin d, (z i : ℝ) * (θ i / r) = (∑ i : Fin d, (z i : ℝ) * θ i) / r by
        simp_rw [mul_div_assoc', ← Finset.sum_div], div_pow, Real.sq_sqrt hθ_pos.le]; ring
    rw [hscale] at hmin
    calc Q v₀ * ∑ i : Fin d, θ i ^ 2
        ≤ ((∑ i : Fin d, θ i ^ 2)⁻¹ * Q θ) * ∑ i : Fin d, θ i ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hθ_pos.le
      _ = Q θ := by
          rw [mul_assoc, mul_comm (Q θ), ← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]

/-- **Quadratic lower bound on the Fourier torus box for lazy lattice walks**: if `μ` is
supported on `S` and its positive-probability support `{z ∈ S | 0 < μ {z}}` generates `Fin d → ℤ`
as an additive subgroup, then there exists `c > 0` such that
`c * ∑ i, θ i ^ 2 ≤ 1 - (latticeCharFun (lazyStep μ) θ).re` for all `θ ∈ fourierTorusBox d`. -/
theorem exists_pos_one_sub_re_latticeCharFun_lazy_ge {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) :
    ∃ c > 0, ∀ θ ∈ fourierTorusBox d,
      c * ∑ i : Fin d, θ i ^ 2 ≤ 1 - (latticeCharFun (lazyStep μ) θ).re := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun θ _ ↦ ?_⟩; rw [one_sub_re_latticeCharFun_lazy_eq hS]; simp
  classical
  let Spos : Finset (Fin d → ℤ) := S.filter fun z ↦ 0 < μ {z}
  have hSpos_sub : Spos ⊆ S := Finset.filter_subset _ S
  have hSpos_gen : AddSubgroup.closure (Spos : Set (Fin d → ℤ)) = ⊤ := by
    simpa [Spos, Set.ext_iff] using hgen
  have hSpos_pos : ∀ z ∈ Spos, 0 < μ.real {z} := fun z hz ↦
    ENNReal.toReal_pos (Finset.mem_filter.mp hz).2.ne' (measure_ne_top μ {z})
  obtain ⟨lamMin, hlam_pos, hQ_ge⟩ := quadratic_form_pos_on_sphere hd hSpos_gen hSpos_pos
  let M : ℝ := 1 + ∑ z ∈ S, ∑ i : Fin d, (z i : ℝ) ^ 2
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ z ∈ S, ∑ i : Fin d, (z i : ℝ) ^ 2 :=
      Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  have hM_ge : ∀ z ∈ S, ∑ i : Fin d, (z i : ℝ) ^ 2 ≤ M := fun z hz ↦ by
    have hle := Finset.single_le_sum (f := fun w : Fin d → ℤ ↦ ∑ i : Fin d, (w i : ℝ) ^ 2)
      (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hz
    linarith
  let δ : ℝ := Real.pi / Real.sqrt M
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (Real.sqrt_pos.mpr hM_pos)
  have hnear : ∀ θ : Fin d → ℝ, ∑ i : Fin d, θ i ^ 2 ≤ δ ^ 2 →
      (lamMin / Real.pi ^ 2) * ∑ i : Fin d, θ i ^ 2 ≤ 1 - (latticeCharFun (lazyStep μ) θ).re :=
    fun θ hθ_le ↦ by
    rw [one_sub_re_latticeCharFun_lazy_eq hS]
    have hcos_ge : ∀ z ∈ Spos, (2 / Real.pi ^ 2) * (∑ i : Fin d, (z i : ℝ) * θ i) ^ 2 ≤
        1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i) := fun z hz ↦ by
      have hsq_le : (∑ i : Fin d, (z i : ℝ) * θ i) ^ 2 ≤ Real.pi ^ 2 := by
        calc (∑ i : Fin d, (z i : ℝ) * θ i) ^ 2
            ≤ (∑ i : Fin d, (z i : ℝ) ^ 2) * ∑ i : Fin d, θ i ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (z i : ℝ)) θ
          _ ≤ M * δ ^ 2 := mul_le_mul (hM_ge z (hSpos_sub hz)) hθ_le
              (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hM_pos.le
          _ = Real.pi ^ 2 := by
              simp only [δ, div_pow, Real.sq_sqrt hM_pos.le]; field_simp [hM_pos.ne']
      have habs : |∑ i : Fin d, (z i : ℝ) * θ i| ≤ Real.pi := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq Real.pi_pos.le]; exact Real.sqrt_le_sqrt hsq_le
      linarith [Real.cos_le_one_sub_mul_cos_sq habs]
    have hsum_pos : (1 / Real.pi ^ 2) * ∑ z ∈ Spos, μ.real {z} * (∑ i, (z i : ℝ) * θ i) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ z ∈ Spos, μ.real {z} * (1 - Real.cos (∑ i, (z i : ℝ) * θ i)) := by
      rw [show (1 / Real.pi ^ 2) * ∑ z ∈ Spos, μ.real {z} * (∑ i, (z i : ℝ) * θ i) ^ 2 =
          (1 / 2 : ℝ) * ∑ z ∈ Spos,
            μ.real {z} * ((2 / Real.pi ^ 2) * (∑ i, (z i : ℝ) * θ i) ^ 2) by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦
        mul_le_mul_of_nonneg_left (hcos_ge z hz) measureReal_nonneg) (by norm_num)
    have hsum_sub : ∑ z ∈ Spos, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) ≤
        ∑ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSpos_sub fun z _ _ ↦
        mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
    calc (lamMin / Real.pi ^ 2) * ∑ i : Fin d, θ i ^ 2
        = (1 / Real.pi ^ 2) * (lamMin * ∑ i : Fin d, θ i ^ 2) := by ring
      _ ≤ (1 / Real.pi ^ 2) * ∑ z ∈ Spos, μ.real {z} * (∑ i, (z i : ℝ) * θ i) ^ 2 :=
          mul_le_mul_of_nonneg_left (hQ_ge θ) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∑ z ∈ Spos, μ.real {z} * (1 - Real.cos (∑ i, (z i : ℝ) * θ i)) := hsum_pos
      _ ≤ (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i, (z i : ℝ) * θ i)) :=
          mul_le_mul_of_nonneg_left hsum_sub (by norm_num)
  let K : Set (Fin d → ℝ) := fourierTorusBox d ∩ {θ : Fin d → ℝ | δ ^ 2 ≤ ∑ i : Fin d, θ i ^ 2}
  by_cases hKne : K.Nonempty
  · let F : (Fin d → ℝ) → ℝ := fun θ ↦
      (1 / 2 : ℝ) * ∑ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ i))
    have hF_nn : ∀ θ, 0 ≤ F θ := fun θ ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Real.cos_le_one _)))
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := ((isCompact_fourierTorusBox d).inter_right
      (isClosed_le continuous_const (by fun_prop))).exists_isMinOn
      hKne (by fun_prop : Continuous F).continuousOn
    have hF_pos : 0 < F θ₀ := by
      refine lt_of_le_of_ne (hF_nn θ₀) (Ne.symm fun hzero ↦ ?_)
      have hterm0 : ∀ z ∈ S, μ.real {z} * (1 - Real.cos (∑ i : Fin d, (z i : ℝ) * θ₀ i)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
          mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Real.cos_le_one _))).mp
          (by dsimp only [F] at hzero; linarith)
      let ψ : (Fin d → ℤ) →+ ℝ :=
        { toFun := fun z ↦ ∑ i : Fin d, (z i : ℝ) * θ₀ i
          map_zero' := by simp
          map_add' := fun x y ↦ by
            simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
      let H : AddSubgroup (Fin d → ℤ) :=
        AddSubgroup.comap ψ (AddSubgroup.zmultiples (2 * Real.pi))
      have hsub_H : (Spos : Set (Fin d → ℤ)) ⊆ H := fun z hz ↦ by
        rcases mul_eq_zero.mp (hterm0 z (hSpos_sub hz)) with hμ0 | hcos0
        · exact False.elim ((hSpos_pos z hz).ne' hμ0)
        · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ψ z)).mp (by
            change Real.cos (∑ i : Fin d, (z i : ℝ) * θ₀ i) = 1; linarith)
          exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
      have hH_top : H = ⊤ := top_unique (hSpos_gen ▸ (AddSubgroup.closure_le _).mpr hsub_H)
      have hθ₀_zero : ∀ i : Fin d, θ₀ i = 0 := fun i ↦ by
        obtain ⟨k, hk⟩ := (hH_top ▸ trivial : Pi.single i (1 : ℤ) ∈ H)
        have hψ : ψ (Pi.single i (1 : ℤ)) = θ₀ i := by simp [ψ, Pi.single_apply]
        dsimp only at hk; rw [zsmul_eq_mul, hψ] at hk
        have hbox := mem_fourierTorusBox.mp hθ₀_mem.1 i
        have hk_int : (-1 : ℤ) < k ∧ k < 1 := by
          exact_mod_cast (⟨by nlinarith [Real.pi_pos, hbox.1],
            by nlinarith [Real.pi_pos, hbox.2]⟩ : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hk.symm
      have hge_δ : δ ^ 2 ≤ ∑ i : Fin d, θ₀ i ^ 2 := hθ₀_mem.2
      simp only [hθ₀_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at hge_δ
      linarith [sq_pos_of_pos hδ_pos]
    let c₂ : ℝ := F θ₀ / ((d : ℝ) * Real.pi ^ 2)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hc₂_pos : 0 < c₂ := div_pos hF_pos (mul_pos hd_pos (sq_pos_of_pos Real.pi_pos))
    refine ⟨min (lamMin / Real.pi ^ 2) c₂,
      lt_min (div_pos hlam_pos (sq_pos_of_pos Real.pi_pos)) hc₂_pos, fun θ hθ_box ↦ ?_⟩
    by_cases hθ_near : ∑ i : Fin d, θ i ^ 2 ≤ δ ^ 2
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).trans (hnear θ hθ_near)
    · have hθ_sq_box : ∑ i : Fin d, θ i ^ 2 ≤ (d : ℝ) * Real.pi ^ 2 := by
        calc ∑ i : Fin d, θ i ^ 2 ≤ ∑ _i : Fin d, Real.pi ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                have hbox := mem_fourierTorusBox.mp hθ_box i
                simpa [sq_abs] using
                  pow_le_pow_left₀ (abs_nonneg (θ i)) (abs_le.mpr ⟨hbox.1, hbox.2⟩) 2
          _ = (d : ℝ) * Real.pi ^ 2 := by simp
      calc min (lamMin / Real.pi ^ 2) c₂ * ∑ i : Fin d, θ i ^ 2
          ≤ c₂ * ∑ i : Fin d, θ i ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _)
              (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        _ ≤ c₂ * ((d : ℝ) * Real.pi ^ 2) := mul_le_mul_of_nonneg_left hθ_sq_box hc₂_pos.le
        _ = F θ₀ := by dsimp only [c₂]; field_simp [hd_pos.ne', Real.pi_ne_zero]
        _ ≤ F θ := hθ₀_min ⟨hθ_box, (not_le.mp hθ_near).le⟩
        _ = 1 - (latticeCharFun (lazyStep μ) θ).re :=
            (one_sub_re_latticeCharFun_lazy_eq hS θ).symm
  · refine ⟨lamMin / Real.pi ^ 2, div_pos hlam_pos (sq_pos_of_pos Real.pi_pos), fun θ hθ_box ↦ ?_⟩
    exact hnear θ (by_contra fun hgt ↦ hKne ⟨θ, hθ_box, (not_le.mp hgt).le⟩)

/-- Exponential quadratic decay bound for `‖latticeCharFun (lazyStep μ) θ‖` on
`fourierTorusBox d` when the positive-probability support generates `Fin d → ℤ`. -/
theorem exists_pos_norm_latticeCharFun_lazy_le_exp {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) :
    ∃ c > 0, ∀ θ ∈ fourierTorusBox d,
      ‖latticeCharFun (lazyStep μ) θ‖ ≤ Real.exp (-c * ∑ i : Fin d, θ i ^ 2) := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_pos_one_sub_re_latticeCharFun_lazy_ge hS hgen
  refine ⟨c₀ / 2, half_pos hc₀, fun θ hθ ↦ ?_⟩
  exact (norm_latticeCharFun_lazyStep_le_exp μ θ).trans
    (Real.exp_le_exp.mpr (by linarith [hbound θ hθ]))

end LazyBounds

/-! ### Concrete Witnesses and Sharpness on `Fin 1 → ℤ` and `Fin 2 → ℤ` -/

section Witnesses

private lemma ennreal_one_fourth_add : (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  calc (1 / 4 : ℝ≥0∞) + 1 / 4 = (1 + 1 : ℝ≥0∞) / 4 := (ENNReal.add_div).symm
    _ = (2 * 1 : ℝ≥0∞) / (2 * 2) := by norm_num
    _ = 1 / 2 := ENNReal.mul_div_mul_left 1 2 (by norm_num) (by norm_num)

private lemma ennreal_three_fourth_add : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  calc (3 / 4 : ℝ≥0∞) + 1 / 4 = (3 + 1 : ℝ≥0∞) / 4 := (ENNReal.add_div).symm
    _ = 4 / 4 := by norm_num
    _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)

private lemma ennreal_half_quarters : (1 / 2 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [add_assoc, ennreal_one_fourth_add, one_div, ENNReal.inv_two_add_inv_two]

private lemma ennreal_four_quarters :
    (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [add_assoc (1 / 4 + 1 / 4 : ℝ≥0∞), ennreal_one_fourth_add, one_div,
    ENNReal.inv_two_add_inv_two]

private lemma two_dirac_prob {α : Type*} [MeasurableSpace α] {a b : ℝ≥0∞} (hab : a + b = 1)
    (x y : α) : IsProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y) :=
  ⟨by simp [add_apply, smul_apply, hab]⟩

private lemma two_dirac_support {α : Type*} [MeasurableSpace α] {a b : ℝ≥0∞} (hab : a + b = 1)
    {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) :
    (a • Measure.dirac x + b • Measure.dirac y) (S : Set α) = 1 := by
  simp [add_apply, smul_apply, hx, hy, hab]

private lemma three_dirac_prob {α : Type*} [MeasurableSpace α] {a b c : ℝ≥0∞}
    (habc : a + b + c = 1) (x y z : α) :
    IsProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y + c • Measure.dirac z) :=
  ⟨by simp [add_apply, smul_apply, habc]⟩

private lemma three_dirac_support {α : Type*} [MeasurableSpace α] {a b c : ℝ≥0∞}
    (habc : a + b + c = 1) {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    (a • Measure.dirac x + b • Measure.dirac y + c • Measure.dirac z) (S : Set α) = 1 := by
  simp [add_apply, smul_apply, hx, hy, hz, habc]

private lemma four_dirac_prob {α : Type*} [MeasurableSpace α] {a b c d : ℝ≥0∞}
    (habcd : a + b + c + d = 1) (x y z w : α) : IsProbabilityMeasure
      (a • Measure.dirac x + b • Measure.dirac y + c • Measure.dirac z + d • Measure.dirac w) :=
  ⟨by simp [add_apply, smul_apply, habcd]⟩

private lemma four_dirac_support {α : Type*} [MeasurableSpace α] {a b c d : ℝ≥0∞}
    (habcd : a + b + c + d = 1) {x y z w : α} {S : Finset α}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S) :
    (a • Measure.dirac x + b • Measure.dirac y + c • Measure.dirac z + d • Measure.dirac w)
      (S : Set α) = 1 := by simp [add_apply, smul_apply, hx, hy, hz, hw, habcd]

/-- Concrete 1D biased-walk transience witness: the `(3/4, 1/4)` walk on `Fin 1 → ℤ` is a
probability walk and is transient at every state. -/
theorem isTransient_biasedWalk_fin_one (x : Fin 1 → ℤ) :
    ∃ (_ : IsProbabilityMeasure
        ((3 / 4 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (1 : ℤ)) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (-1 : ℤ)))),
      Kernel.IsTransient
        ((3 / 4 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (1 : ℤ)) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (-1 : ℤ))).additiveWalk x := by
  let e1 : Fin 1 → ℤ := fun _ ↦ 1
  let em1 : Fin 1 → ℤ := fun _ ↦ -1
  let μ : Measure (Fin 1 → ℤ) :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac e1 + (1 / 4 : ℝ≥0∞) • Measure.dirac em1
  have hprob : IsProbabilityMeasure μ := two_dirac_prob ennreal_three_fourth_add e1 em1
  refine ⟨hprob, ?_⟩
  let S : Finset (Fin 1 → ℤ) := {e1, em1}
  have hne : e1 ≠ em1 := fun h ↦ by have h0 := congrFun h 0; dsimp only [e1, em1] at h0; omega
  have hS : μ (S : Set (Fin 1 → ℤ)) = 1 :=
    two_dirac_support ennreal_three_fourth_add (by simp [S]) (by simp [S])
  have hm0 : ∑ z ∈ S, μ.real {z} * (z 0 : ℝ) ≠ 0 := by
    rw [Finset.sum_pair hne]
    have hp : μ.real {e1} = 3 / 4 := by
      simp [measureReal_def, μ, add_apply, smul_apply, hne, ENNReal.toReal_div]
    have hq : μ.real {em1} = 1 / 4 := by
      simp [measureReal_def, μ, add_apply, smul_apply, hne.symm]
    rw [hp, hq]; simp only [e1, em1, Int.cast_one, Int.cast_neg]; norm_num
  exact isTransient_additiveWalk_of_drift_ne_zero hS (fun h ↦ hm0 (congrFun h 0)) x

/-- Concrete 1D lazy simple random walk witness on `Fin 1 → ℤ`: `1 - Re` admits a quadratic
lower bound on `fourierTorusBox 1`. -/
theorem exists_pos_one_sub_re_lazy_simple_fin_one :
    ∃ c > 0, ∀ θ ∈ fourierTorusBox 1,
      c * ∑ i : Fin 1, θ i ^ 2 ≤
        1 - (latticeCharFun (lazyStep ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (1 : ℤ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (-1 : ℤ)))) θ).re := by
  let e1 : Fin 1 → ℤ := fun _ ↦ 1
  let em1 : Fin 1 → ℤ := fun _ ↦ -1
  let μ : Measure (Fin 1 → ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac e1 + (1 / 2 : ℝ≥0∞) • Measure.dirac em1
  have h12 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by simp only [one_div, ENNReal.inv_two_add_inv_two]
  have : IsProbabilityMeasure μ := two_dirac_prob h12 e1 em1
  let S : Finset (Fin 1 → ℤ) := {e1, em1}
  have hS : μ (S : Set (Fin 1 → ℤ)) = 1 :=
    two_dirac_support h12 (by simp [S]) (by simp [S])
  have hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤ := top_unique fun z _ ↦ by
    have he1 : e1 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, e1], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e1),
          smul_eq_mul, mul_one]; exact lt_of_lt_of_le (by norm_num) le_self_add⟩
    rw [show z = (z 0) • e1 by ext i; rw [Fin.fin_one_eq_zero i]; simp [e1]]
    exact AddSubgroup.zsmul_mem _ he1 (z 0)
  exact exists_pos_one_sub_re_latticeCharFun_lazy_ge hS hgen

/-- Sharpness witness showing that the subgroup-generation hypothesis cannot be omitted in
`exists_pos_one_sub_re_latticeCharFun_lazy_ge`: for the bipartite step distribution supported on
`{2, -2}` in `Fin 1 → ℤ`, `1 - Re(latticeCharFun (lazyStep μ) θ)` vanishes at `θ = fun _ ↦ π`
inside `fourierTorusBox 1`. -/
theorem not_exists_pos_one_sub_re_ge_even_walk_fin_one :
    ¬ ∃ c > 0, ∀ θ ∈ fourierTorusBox 1,
      c * ∑ i : Fin 1, θ i ^ 2 ≤
        1 - (latticeCharFun (lazyStep ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (2 : ℤ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (-2 : ℤ)))) θ).re := by
  let e2 : Fin 1 → ℤ := fun _ ↦ 2
  let em2 : Fin 1 → ℤ := fun _ ↦ -2
  let μ : Measure (Fin 1 → ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac e2 + (1 / 2 : ℝ≥0∞) • Measure.dirac em2
  have h12 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by simp only [one_div, ENNReal.inv_two_add_inv_two]
  have : IsProbabilityMeasure μ := two_dirac_prob h12 e2 em2
  let S : Finset (Fin 1 → ℤ) := {e2, em2}
  have hS : μ (S : Set (Fin 1 → ℤ)) = 1 :=
    two_dirac_support h12 (by simp [S]) (by simp [S])
  rintro ⟨c, hc, hbound⟩
  let θπ : Fin 1 → ℝ := fun _ ↦ Real.pi
  have hle := hbound θπ (mem_fourierTorusBox.mpr fun _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩)
  have hrhs : 1 - (latticeCharFun (lazyStep μ) θπ).re = 0 := by
    rw [one_sub_re_latticeCharFun_lazy_eq hS,
      Finset.sum_eq_zero fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp [θπ, e2, Real.cos_two_pi]
        · rw [Finset.mem_singleton.mp hz']; simp [θπ, em2, Real.cos_two_pi], mul_zero]
  rw [hrhs] at hle
  have hpos : 0 < c * ∑ i : Fin 1, θπ i ^ 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, θπ]
    exact mul_pos hc (sq_pos_of_pos Real.pi_pos)
  linarith

/-- Concrete 2D drifted walk transience witness on `Fin 2 → ℤ`: adding drift `(1/2, 0)` to a
symmetric vertical step yields a transient probability walk at every state. -/
theorem isTransient_driftedWalk_fin_two (x : Fin 2 → ℤ) :
    ∃ (_ : IsProbabilityMeasure
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (-(Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ)))),
      Kernel.IsTransient
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
          (1 / 4 : ℝ≥0∞) •
            Measure.dirac (-(Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ))).additiveWalk x := by
  let v₀ : Fin 2 → ℤ := Pi.single 0 1
  let v₁ : Fin 2 → ℤ := Pi.single 1 1
  let v₂ : Fin 2 → ℤ := -Pi.single 1 1
  let μ : Measure (Fin 2 → ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac v₀ + (1 / 4 : ℝ≥0∞) • Measure.dirac v₁ +
      (1 / 4 : ℝ≥0∞) • Measure.dirac v₂
  have hprob : IsProbabilityMeasure μ := three_dirac_prob ennreal_half_quarters v₀ v₁ v₂
  refine ⟨hprob, ?_⟩
  let S : Finset (Fin 2 → ℤ) := {v₀, v₁, v₂}
  have h01 : v₀ ≠ v₁ := fun h ↦ by have := congrFun h 0; simp [v₀, v₁] at this
  have h02 : v₀ ≠ v₂ := fun h ↦ by have := congrFun h 0; simp [v₀, v₂] at this
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := congrFun h 1; simp [v₁, v₂] at this
  have hS : μ (S : Set (Fin 2 → ℤ)) = 1 :=
    three_dirac_support ennreal_half_quarters (by simp [S]) (by simp [S]) (by simp [S])
  have hm0 : ∑ z ∈ S, μ.real {z} * (z 0 : ℝ) ≠ 0 := by
    have hmass : μ.real {v₀} = 1 / 2 := by
      simp [measureReal_def, μ, add_apply, smul_apply, h01, h02]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; simp [v₀, v₁, v₂, hmass]
  exact isTransient_additiveWalk_of_drift_ne_zero hS (fun h ↦ hm0 (congrFun h 0)) x

/-- Concrete 2D symmetric lazy simple random walk witness on `Fin 2 → ℤ`: the uniform measure on
`{±e₀, ±e₁}` generates `Fin 2 → ℤ` and satisfies the quadratic spectral lower bound on
`fourierTorusBox 2`. -/
theorem exists_pos_one_sub_re_lazy_simple_fin_two :
    ∃ c > 0, ∀ θ ∈ fourierTorusBox 2,
      c * ∑ i : Fin 2, θ i ^ 2 ≤
        1 - (latticeCharFun (lazyStep
          ((1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
            (1 / 4 : ℝ≥0∞) • Measure.dirac (-(Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ)) +
            (1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
            (1 / 4 : ℝ≥0∞) •
              Measure.dirac (-(Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ)))) θ).re := by
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  let e₁ : Fin 2 → ℤ := Pi.single 1 1
  let μ : Measure (Fin 2 → ℤ) :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 4 : ℝ≥0∞) • Measure.dirac (-e₀) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac e₁ + (1 / 4 : ℝ≥0∞) • Measure.dirac (-e₁)
  have : IsProbabilityMeasure μ := four_dirac_prob ennreal_four_quarters e₀ (-e₀) e₁ (-e₁)
  let S : Finset (Fin 2 → ℤ) := {e₀, -e₀, e₁, -e₁}
  have hS : μ (S : Set (Fin 2 → ℤ)) = 1 :=
    four_dirac_support ennreal_four_quarters (by simp [S]) (by simp [S]) (by simp [S])
      (by simp [S])
  have hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤ := top_unique fun z _ ↦ by
    have he₀ : e₀ ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, e₀], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e₀),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num)
          (le_trans le_self_add (le_trans le_self_add le_self_add))⟩
    have he₁ : e₁ ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, e₁], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e₁),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num) (le_trans le_add_self le_self_add)⟩
    rw [show z = (z 0) • e₀ + (z 1) • e₁ by ext i; fin_cases i <;> simp [e₀, e₁]]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ he₀ _) (AddSubgroup.zsmul_mem _ he₁ _)
  exact exists_pos_one_sub_re_latticeCharFun_lazy_ge hS hgen

end Witnesses

end ProbabilityTheory
