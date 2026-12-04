module

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import PaperLib.Probability.CentralLimitTheorem.NonLatticeLocal.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Fejér–Sinc Boxcar Smoothing and Uniform Local CLT Convergence

This module develops the Fourier-analytic smoothing engine for Stone's non-lattice local central
limit theorem:

1. **Smoothed boxcar kernel**: `ProbabilityTheory.smoothedBoxcar a b A y` convolves the indicator
   `1_{[a, b]}` with the band-limited probability kernel `ProbabilityTheory.fejerSincKernel A`,
   satisfying nonnegativity, `≤ 1`, measurability, and an exact Fourier representation on `[-A, A]`.
2. **Second-order Taylor and uniform convergence**: under `MemLp id 2 μ`, zero mean, positive
   variance, and `IsNonLattice μ`, splitting `[-A √n, A √n]` into a quadratic Taylor neighborhood
   `[-δ √n, δ √n]` (dominated by `exp(-v w^2 / 4)`) and the non-lattice contraction annulus
   `{δ √n < |w| ≤ A √n}` (exponentially damped by `√n ρ^n → 0`) proves uniform-in-`s` convergence
   of `√n · ∫ smoothedBoxcar a b A (x - s) d(μ.convolutionPower n)(x)` to the scaled Gaussian
   density.

## Main declarations

* `ProbabilityTheory.smoothedBoxcar`, `ProbabilityTheory.smoothedBoxcar_def`,
  `ProbabilityTheory.smoothedBoxcar_nonneg`, `ProbabilityTheory.smoothedBoxcar_le_one`,
  `ProbabilityTheory.measurable_smoothedBoxcar`.
* `ProbabilityTheory.tendsto_forall_sqrt_mul_integral_smoothedBoxcar_convolutionPower`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Smoothed Boxcar and Uniform Fourier Convergence -/

/-- The Fejér–sinc smoothed boxcar function `(1_{[a, b]} ∗ fejerSincKernel A) y`, defined as
`∫ u in a..b, fejerSincKernel A (y - u)`. -/
noncomputable def smoothedBoxcar (a b A y : ℝ) : ℝ :=
  ∫ u in a..b, fejerSincKernel A (y - u)

/-- Unfolding equation for `ProbabilityTheory.smoothedBoxcar`. -/
theorem smoothedBoxcar_def (a b A y : ℝ) :
    smoothedBoxcar a b A y = ∫ u in a..b, fejerSincKernel A (y - u) := rfl

/-- Nonnegativity of `smoothedBoxcar a b A y` for `a ≤ b` and `0 ≤ A`. -/
theorem smoothedBoxcar_nonneg {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A) (y : ℝ) :
    0 ≤ smoothedBoxcar a b A y :=
  intervalIntegral.integral_nonneg hab fun u _ ↦ fejerSincKernel_nonneg hA (y - u)

/-- Unit upper bound `smoothedBoxcar a b A y ≤ 1` for `a ≤ b` and `0 < A`. -/
theorem smoothedBoxcar_le_one {a b A : ℝ} (hab : a ≤ b) (hA : 0 < A) (y : ℝ) :
    smoothedBoxcar a b A y ≤ 1 := by
  rw [smoothedBoxcar_def,
    intervalIntegral.integral_comp_sub_left (fun z ↦ fejerSincKernel A z) y,
    intervalIntegral.integral_of_le (by linarith)]
  calc ∫ z in Set.Ioc (y - b) (y - a), fejerSincKernel A z
      ≤ ∫ z : ℝ, fejerSincKernel A z :=
        setIntegral_le_integral (integrable_fejerSincKernel A)
          (ae_of_all _ (fejerSincKernel_nonneg hA.le))
    _ = 1 := integral_fejerSincKernel hA

/-- `smoothedBoxcar a b A` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_smoothedBoxcar (a b A : ℝ) : Measurable (smoothedBoxcar a b A) := by
  have hcont : Continuous (smoothedBoxcar a b A) := by
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ |A| / (2 * Real.pi))
      (Eventually.of_forall fun y ↦ (continuous_fejerSincKernel A).comp
        (continuous_const.sub continuous_id) |>.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_of_all _ fun u _ ↦ ?_)
      intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ ((continuous_fejerSincKernel A).comp
        (continuous_id.sub continuous_const)).continuousAt)
    rw [Real.norm_eq_abs, abs_le]
    rcases le_or_gt 0 A with hA | hA
    · have h1 := fejerSincKernel_nonneg hA (y - u)
      have h2 := fejerSincKernel_le_div_two_pi hA (y - u)
      rw [abs_of_nonneg hA]
      exact ⟨by linarith [div_nonneg hA Real.two_pi_pos.le], h2⟩
    · have hA' : 0 ≤ -A := neg_nonneg.mpr hA.le
      have hneg : fejerSincKernel A (y - u) = -fejerSincKernel (-A) (y - u) := by
        rw [← fejerSincKernel_neg_left, neg_neg]
      have h1 := fejerSincKernel_nonneg hA' (y - u)
      have h2 := fejerSincKernel_le_div_two_pi hA' (y - u)
      rw [abs_of_neg hA, hneg]
      exact ⟨by linarith, by linarith [div_nonneg hA' Real.two_pi_pos.le]⟩
  exact hcont.measurable

private noncomputable def boxcarFourier (a b t : ℝ) : ℂ :=
  ∫ u in a..b, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))

private lemma continuous_boxcarFourier (a b : ℝ) : Continuous (boxcarFourier a b) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun u _ ↦ ?_)
    intervalIntegrable_const
    (ae_of_all _ fun u _ ↦ (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))).continuousAt)
  rw [show -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma boxcarFourier_zero (a b : ℝ) : boxcarFourier a b 0 = ((b - a : ℝ) : ℂ) := by
  simp [boxcarFourier, Complex.real_smul]

private lemma norm_boxcarFourier_le {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ‖boxcarFourier a b t‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := (1 : ℝ))
    (f := fun u : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) fun u _ ↦ by
      rw [show -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma ofReal_fejerSincKernel_eq_inv_two_pi_mul_intervalIntegral
    {A : ℝ} (hA : 0 < A) (z : ℝ) :
    ((fejerSincKernel A z : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (-A)..A,
          (((1 - |t| / A : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦
    (((1 - |t| / A : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (z : ℂ))
  have hg_cont : Continuous g := by fun_prop
  have hneg : (∫ t in (-A)..(0 : ℝ), g t) = ∫ t in (0 : ℝ)..A, g (-t) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := A)).symm
  rw [show ∫ t in (-A)..A, g t = (∫ t in (-A)..(0 : ℝ), g t) + ∫ t in (0 : ℝ)..A, g t from
      (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-A) 0)
        (hg_cont.intervalIntegrable 0 A)).symm,
    hneg, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t ↦ g (-t)).intervalIntegrable 0 A)
      (hg_cont.intervalIntegrable 0 A)]
  have hcongr : Set.EqOn (fun t : ℝ ↦ g (-t) + g t)
      (fun t : ℝ ↦ ((2 * ((1 - t / A) * Real.cos (t * z)) : ℝ) : ℂ)) (Set.uIcc 0 A) := by
    intro t ht
    rw [Set.uIcc_of_le hA.le] at ht
    simp only [g, abs_neg, abs_of_nonneg ht.1, ← mul_add]
    have hcos : Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (z : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) =
        2 * ((Real.cos (t * z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.two_cos, add_comm]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hcos]; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos A z, Complex.ofReal_mul, Complex.ofReal_inv]
  have hsym : (∫ t in (0 : ℝ)..A, 2 * ((1 - t / A) * Real.cos (t * z))) =
      2 * ∫ t in (0 : ℝ)..A, (1 - t / A) * Real.cos (t * z) :=
    intervalIntegral.integral_const_mul _ _
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hsym, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    show (2 * (Real.pi : ℂ))⁻¹ * (2 : ℂ) = (Real.pi : ℂ)⁻¹ by field_simp [hpi]]

private lemma ofReal_smoothedBoxcar_eq {a b A : ℝ} (hab : a ≤ b) (hA : 0 < A) (y : ℝ) :
    ((smoothedBoxcar a b A y : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (-A)..A,
          (((1 - |t| / A : ℝ) : ℂ)) * boxcarFourier a b t *
            Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) := by
  let μu : Measure ℝ := volume.restrict (Set.Ioc a b)
  let μt : Measure ℝ := volume.restrict (Set.Ioc (-A) A)
  have hfin_u : IsFiniteMeasure μu := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hfin_t : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let F : ℝ → ℝ → ℂ := fun u t ↦
    (((1 - |t| / A : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * ((y - u : ℝ) : ℂ))
  have hF_cont : Continuous (Function.uncurry F) := by fun_prop
  have hF_int : Integrable (Function.uncurry F) (μu.prod μt) := by
    rw [show μu.prod μt = (volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc (-A) A) from
      Measure.prod_restrict (Set.Ioc a b) (Set.Ioc (-A) A)]
    exact (hF_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS : ((smoothedBoxcar a b A y : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ u, ∫ t, F u t ∂μt ∂μu := by
    rw [smoothedBoxcar_def, intervalIntegral.integral_of_le hab, ← integral_complex_ofReal]
    have hcongr : (fun u : ℝ ↦ ((fejerSincKernel A (y - u) : ℝ) : ℂ)) =
        fun u : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ t, F u t ∂μt := by
      ext u
      rw [ofReal_fejerSincKernel_eq_inv_two_pi_mul_intervalIntegral hA (y - u),
        intervalIntegral.integral_of_le (by linarith)]
    rw [hcongr, integral_const_mul]
  rw [hLHS, hswap, intervalIntegral.integral_of_le (by linarith)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have hsplit : (fun u : ℝ ↦ F u t) = fun u : ℝ ↦
      ((((1 - |t| / A : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) *
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) := by
    ext u
    dsimp only [F]
    have hexp : Complex.exp (Complex.I * (t : ℂ) * ((y - u : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  change ∫ u in Set.Ioc a b, F u t = _
  rw [hsplit, integral_const_mul, boxcarFourier, intervalIntegral.integral_of_le hab]
  ring

private lemma ofReal_integral_smoothedBoxcar_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a b A : ℝ} (hab : a ≤ b) (hA : 0 < A) (s : ℝ) :
    ((∫ x : ℝ, smoothedBoxcar a b A (x - s) ∂ν : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (-A)..A,
          (((1 - |t| / A : ℝ) : ℂ)) * boxcarFourier a b t *
            Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) * charFun ν t := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc (-A) A)
  have hfin_t : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let G : ℝ → ℝ → ℂ := fun x t ↦
    (((1 - |t| / A : ℝ) : ℂ)) * boxcarFourier a b t *
      Complex.exp (Complex.I * (t : ℂ) * ((x - s : ℝ) : ℂ))
  have hG_cont : Continuous (Function.uncurry G) := by
    have hbf := continuous_boxcarFourier a b
    fun_prop
  have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μt), p.2 ∈ Set.Ioc (-A) A := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | p.2 ∉ Set.Ioc (-A) A} = Set.univ ×ˢ (Set.Ioc (-A) A)ᶜ := by
      ext p; simp
    rw [hset, Measure.prod_prod, measure_univ, one_mul]
    simp [μt]
  have hG_int : Integrable (Function.uncurry G) (ν.prod μt) := by
    refine Integrable.of_bound hG_cont.aestronglyMeasurable ((b - a) + 1) ?_
    filter_upwards [hae_mem] with ⟨x, t⟩ ht
    have htabs : |t| ≤ A := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have htent : ‖(((1 - |t| / A : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hA).mpr htabs))]
      exact sub_le_self 1 (div_nonneg (abs_nonneg t) hA.le)
    have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * ((x - s : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) * ((x - s : ℝ) : ℂ) =
          (((t * (x - s) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, hexp, mul_one]
    exact (mul_le_mul htent (norm_boxcarFourier_le hab t) (norm_nonneg _) zero_le_one).trans
      (by linarith)
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hLHS : ((∫ x : ℝ, smoothedBoxcar a b A (x - s) ∂ν : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x, ∫ t, G x t ∂μt ∂ν := by
    rw [← integral_complex_ofReal]
    have hcongr : (fun x : ℝ ↦ ((smoothedBoxcar a b A (x - s) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ t, G x t ∂μt := by
      ext x
      rw [ofReal_smoothedBoxcar_eq hab hA (x - s), intervalIntegral.integral_of_le (by linarith)]
    rw [hcongr, integral_const_mul]
  rw [hLHS, hswap, intervalIntegral.integral_of_le (by linarith)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have hsplit : (fun x : ℝ ↦ G x t) = fun x : ℝ ↦
      ((((1 - |t| / A : ℝ) : ℂ)) * boxcarFourier a b t *
        Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ))) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    ext x
    dsimp only [G]
    have hexp : Complex.exp (Complex.I * (t : ℂ) * ((x - s : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  change ∫ x, G x t ∂ν = _
  rw [hsplit, integral_const_mul, ← charFun_apply_real]

private lemma integrable_exp_neg_mul_sq_div_two' {v : ℝ} (hv : 0 < v) :
    Integrable (fun w : ℝ ↦ Real.exp (-(v * w ^ 2 / 2))) := by
  refine (integrable_exp_neg_mul_sq (half_pos hv)).congr (ae_of_all _ fun w ↦ ?_)
  simp only [show -(v / 2) * w ^ 2 = -(v * w ^ 2 / 2) by ring]

private lemma abs_sqrt_mul_integral_smoothedBoxcar_sub_gaussian_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b A : ℝ} (hab : a ≤ b) (hA : 0 < A)
    {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) (s : ℝ) :
    |Real.sqrt (n : ℝ) * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
        ((b - a) / Real.sqrt (2 * Real.pi * v)) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v))| ≤
      (2 * Real.pi)⁻¹ *
        (∫ w in Set.Icc (-A * Real.sqrt (n : ℝ)) (A * Real.sqrt (n : ℝ)),
          ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
              boxcarFourier a b (w / Real.sqrt (n : ℝ)) *
              charFun μ (w / Real.sqrt (n : ℝ)) ^ n -
            ((b - a : ℝ) : ℂ) * Complex.exp (-((v * w ^ 2 / 2 : ℝ) : ℂ))‖) +
      ((b - a) / (2 * Real.pi)) *
        ∫ w in (Set.Icc (-A * Real.sqrt (n : ℝ)) (A * Real.sqrt (n : ℝ)))ᶜ,
          Real.exp (-(v * w ^ 2 / 2)) := by
  set r : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set I : Set ℝ := Set.Icc (-A * r) (A * r)
  set φ : ℝ → ℂ := fun t ↦ charFun μ t
  set g : ℝ → ℂ := fun w ↦ Complex.exp (-((v * w ^ 2 / 2 : ℝ) : ℂ))
  set u : ℝ := s / r
  set e : ℝ → ℂ := fun w ↦ Complex.exp (-Complex.I * (w : ℂ) * (u : ℂ))
  have he_norm : ∀ w : ℝ, ‖e w‖ = 1 := fun w ↦ by
    dsimp only [e]
    rw [show -Complex.I * (w : ℂ) * (u : ℂ) = ((-(w * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hg_norm : ∀ w : ℝ, ‖g w‖ = Real.exp (-(v * w ^ 2 / 2)) := fun w ↦ by
    dsimp only [g]
    rw [show -((v * w ^ 2 / 2 : ℝ) : ℂ) = ((-(v * w ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hLHS_repr :
      ((r * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ w in I,
          e w * ((((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) * φ (w / r) ^ n) := by
    let F : ℝ → ℂ := fun t ↦
      (((1 - |t| / A : ℝ) : ℂ)) * boxcarFourier a b t *
        Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) * charFun (μ.convolutionPower n) t
    have hcomp := intervalIntegral.integral_comp_div (f := F) (a := -A * r) (b := A * r) (c := r)
      hr_ne
    rw [mul_div_cancel_right₀ _ hr_ne, mul_div_cancel_right₀ _ hr_ne] at hcomp
    have hinv := ofReal_integral_smoothedBoxcar_eq (ν := μ.convolutionPower n) hab hA s
    rw [Complex.ofReal_mul, hinv,
      show (r : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * ∫ t in (-A)..A, F t) =
        (2 * (Real.pi : ℂ))⁻¹ * (r • ∫ t in (-A)..A, F t) by rw [Complex.real_smul]; ring,
      ← hcomp, intervalIntegral.integral_of_le (by nlinarith), ← integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun w _ ↦ ?_
    dsimp only [F, e, u, φ]
    rw [Measure.charFun_convolutionPower μ n (w / r), abs_div, abs_of_pos hr_pos, div_div,
      mul_comm r A,
      show Complex.exp (-Complex.I * ((w / r : ℝ) : ℂ) * (s : ℂ)) =
        Complex.exp (-Complex.I * (w : ℂ) * ((s / r : ℝ) : ℂ)) by
        congr 1; push_cast; field_simp [hr_ne]]
    ring
  have hRHS_repr :
      ((((b - a) / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-s ^ 2 / (2 * (n : ℝ) * v)) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ w : ℝ, e w * (((b - a : ℝ) : ℂ) * g w) := by
    have hu_sq : -u ^ 2 / (2 * v) = -s ^ 2 / (2 * (n : ℝ) * v) := by
      dsimp only [u]; rw [div_pow, hr_sq]; field_simp [hn_pos.ne', hv.ne']
    have hgauss := ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hv u
    rw [hu_sq] at hgauss
    have hmul := congrArg (((b - a : ℝ) : ℂ) * ·) hgauss
    have hre_eq : ((b - a : ℝ) : ℂ) *
        (((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v)) : ℝ) : ℂ) =
        ((((b - a) / Real.sqrt (2 * Real.pi * v)) *
          Real.exp (-s ^ 2 / (2 * (n : ℝ) * v)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hre_eq] at hmul
    rw [hmul, ← mul_assoc, mul_comm ((b - a : ℝ) : ℂ) (2 * (Real.pi : ℂ))⁻¹, mul_assoc,
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [e, g]; ring)
  have heg_int : Integrable (fun w : ℝ ↦ e w * (((b - a : ℝ) : ℂ) * g w)) := by
    refine ((integrable_exp_neg_mul_sq_div_two' hv).const_mul (b - a)).mono' (by fun_prop)
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_mul, he_norm, one_mul, hg_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  have hsplit : ∫ w : ℝ, e w * (((b - a : ℝ) : ℂ) * g w) =
      (∫ w in I, e w * (((b - a : ℝ) : ℂ) * g w)) +
        ∫ w in Iᶜ, e w * (((b - a : ℝ) : ℂ) * g w) :=
    (integral_add_compl measurableSet_Icc heg_int).symm
  have hcont_lhs : Continuous (fun w : ℝ ↦
      e w * ((((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) * φ (w / r) ^ n)) := by
    have hbf := continuous_boxcarFourier a b
    have hcf : Continuous φ := continuous_charFun
    fun_prop
  have hlhs_intOn : IntegrableOn (fun w : ℝ ↦
      e w * ((((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) * φ (w / r) ^ n)) I :=
    hcont_lhs.continuousOn.integrableOn_Icc
  have hdiff :
      ((r * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
          ((b - a) / Real.sqrt (2 * Real.pi * v)) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v)) : ℝ) :
          ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ((∫ w in I, e w * ((((1 - |w| / (A * r) : ℝ) : ℂ)) *
              boxcarFourier a b (w / r) * φ (w / r) ^ n - ((b - a : ℝ) : ℂ) * g w)) -
            ∫ w in Iᶜ, e w * (((b - a : ℝ) : ℂ) * g w)) := by
    rw [Complex.ofReal_sub, hLHS_repr, hRHS_repr, hsplit, ← mul_sub]
    congr 1
    rw [sub_add_eq_sub_sub, ← integral_sub hlhs_intOn heg_int.integrableOn]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun w _ ↦ by ring
  have hnorm_eq :
      |r * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
          ((b - a) / Real.sqrt (2 * Real.pi * v)) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v))| =
        ‖((r * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
          ((b - a) / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-s ^ 2 / (2 * (n : ℝ) * v)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖∫ w in I, e w * ((((1 - |w| / (A * r) : ℝ) : ℂ)) *
        boxcarFourier a b (w / r) * φ (w / r) ^ n - ((b - a : ℝ) : ℂ) * g w)‖ ≤
      ∫ w in I, ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) *
        boxcarFourier a b (w / r) * φ (w / r) ^ n - ((b - a : ℝ) : ℂ) * g w‖ := by
    calc ‖∫ w in I, _‖
        ≤ ∫ w in I, ‖e w * _‖ := norm_integral_le_integral_norm _
      _ = _ := setIntegral_congr_fun measurableSet_Icc fun w _ ↦ by rw [norm_mul, he_norm, one_mul]
  have h2 : ‖∫ w in Iᶜ, e w * (((b - a : ℝ) : ℂ) * g w)‖ ≤
      (b - a) * ∫ w in Iᶜ, Real.exp (-(v * w ^ 2 / 2)) := by
    calc ‖∫ w in Iᶜ, e w * (((b - a : ℝ) : ℂ) * g w)‖
        ≤ ∫ w in Iᶜ, ‖e w * (((b - a : ℝ) : ℂ) * g w)‖ := norm_integral_le_integral_norm _
      _ = ∫ w in Iᶜ, (b - a) * Real.exp (-(v * w ^ 2 / 2)) :=
          setIntegral_congr_fun measurableSet_Icc.compl fun w _ ↦ by
            rw [norm_mul, norm_mul, he_norm, one_mul, hg_norm, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hab)]
      _ = (b - a) * ∫ w in Iᶜ, Real.exp (-(v * w ^ 2 / 2)) := integral_const_mul _ _
  have hpref : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  calc |r * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
          ((b - a) / Real.sqrt (2 * Real.pi * v)) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v))|
      = (2 * Real.pi)⁻¹ * ‖(∫ w in I, _) - ∫ w in Iᶜ, _‖ := by rw [hnorm_eq, hdiff, norm_mul, hpref]
    _ ≤ (2 * Real.pi)⁻¹ * (‖∫ w in I, _‖ + ‖∫ w in Iᶜ, _‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((∫ w in I, _) + (b - a) * ∫ w in Iᶜ, Real.exp (-(v * w ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = _ := by ring

private lemma charFun_sub_taylor_isLittleO {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) :
    (fun t : ℝ ↦ charFun μ t - (1 - (variance id μ : ℂ) * (t : ℂ) ^ 2 / 2)) =o[𝓝 0]
      fun t : ℝ ↦ t ^ 2 := by
  have hv : variance id μ = ∫ x : ℝ, x ^ 2 ∂μ := by
    rw [variance_eq_sub hL2]; simp [Pi.pow_apply, hMean]
  have htay : ∀ t : ℝ,
      taylorWithinEval (charFun μ) 2 Set.univ 0 t =
        1 - (variance id μ : ℂ) * (t : ℂ) ^ 2 / 2 := fun t ↦ by
    rw [taylorWithinEval_charFun_zero hL2 t]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul,
      Nat.factorial_one, pow_one, one_mul, Nat.factorial_two, Nat.cast_ofNat]
    rw [hMean, ← hv, mul_pow, Complex.I_sq]
    push_cast
    ring
  have hlo := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_charFun hL2)
  refine hlo.congr (fun t ↦ by rw [htay t]) (fun t ↦ by simp)

private lemma exists_delta_norm_charFun_le_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {A : ℝ} (hA : 0 < A) :
    ∃ δ > 0, δ ≤ A ∧ ∀ t : ℝ, |t| ≤ δ →
      ‖charFun μ t‖ ≤ Real.exp (-(variance id μ * t ^ 2 / 4)) := by
  set v : ℝ := variance id μ
  have hlo := (charFun_sub_taylor_isLittleO hL2 hMean).bound (show (0 : ℝ) < v / 4 by positivity)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ₁, hδ₁, hbound⟩ := hlo
  set δ : ℝ := min A (min (δ₁ / 2) (1 / Real.sqrt v))
  have hδ_pos : 0 < δ := lt_min hA (lt_min (half_pos hδ₁) (by positivity))
  have hδA : δ ≤ A := min_le_left _ _
  refine ⟨δ, hδ_pos, hδA, fun t ht ↦ ?_⟩
  have ht1 : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt (lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)))
  have hbd := hbound ht1
  simp only [Real.norm_eq_abs, abs_sq] at hbd
  have hvt : v * t ^ 2 ≤ 1 := by
    have htsq : t ^ 2 ≤ (1 / Real.sqrt v) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (ht.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
    rw [div_pow, one_pow, Real.sq_sqrt hVar.le] at htsq
    calc v * t ^ 2 ≤ v * (1 / v) := mul_le_mul_of_nonneg_left htsq hVar.le
      _ = 1 := mul_one_div_cancel hVar.ne'
  have hnonneg : 0 ≤ 1 - v * t ^ 2 / 2 := by linarith
  have hnorm_tay : ‖(1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ = 1 - v * t ^ 2 / 2 := by
    rw [show (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2) = ((1 - v * t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hle_lin : ‖charFun μ t‖ ≤ 1 - v * t ^ 2 / 4 := by
    have htri := norm_le_norm_add_norm_sub' (charFun μ t) (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)
    rw [hnorm_tay] at htri
    linarith
  exact hle_lin.trans (by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(v * t ^ 2 / 4)))

private lemma norm_pow_sub_pow_le {z ζ : ℂ} (hz : ‖z‖ ≤ 1) (hζ : ‖ζ‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - ζ ^ n‖ ≤ (n : ℝ) * ‖z - ζ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : z ^ (n + 1) - ζ ^ (n + 1) = z * (z ^ n - ζ ^ n) + (z - ζ) * ζ ^ n := by ring
    rw [hsplit]
    calc ‖z * (z ^ n - ζ ^ n) + (z - ζ) * ζ ^ n‖
        ≤ ‖z‖ * ‖z ^ n - ζ ^ n‖ + ‖z - ζ‖ * ‖ζ ^ n‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * ((n : ℝ) * ‖z - ζ‖) + ‖z - ζ‖ * 1 := by
          refine add_le_add (mul_le_mul hz ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ)
              (norm_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * ‖z - ζ‖ := by push_cast; ring

private lemma abs_one_sub_sub_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    |(1 - y) - Real.exp (-y)| ≤ y ^ 2 / 2 := by
  have hlow : 1 - y ≤ Real.exp (-y) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-y)
  have hup : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    let F : ℝ → ℝ := fun u ↦ (1 - u + u ^ 2 / 2) - Real.exp (-u)
    have hd : ∀ t : ℝ, HasDerivAt F (-1 + t + Real.exp (-t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + t) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact hlin.fun_add hsq
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      simpa only [sub_neg_eq_add] using h1.fun_sub h2
    have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ -1 + t + Real.exp (-t) := fun t _ ↦ by
      linarith [Real.add_one_le_exp (-t)]
    have hm := image_le_of_deriv_right_le_deriv_boundary
      (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
      (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp [F])
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ hnn t ht.1) ⟨hy, le_rfl⟩
    dsimp only [F] at hm
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_charFun_div_sqrt_pow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ) (w : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun μ (w / Real.sqrt (n : ℝ)) ^ n)
      atTop (𝓝 (Complex.exp (-((variance id μ * w ^ 2 / 2 : ℝ) : ℂ)))) := by
  by_cases hw : w = 0
  · subst hw; simp
  set v : ℝ := variance id μ
  have ht_zero : Tendsto (fun n : ℕ ↦ w / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hrem_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ‖charFun μ (w / Real.sqrt (n : ℝ)) -
        (1 - (v : ℂ) * ((w / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 / 2)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbd_ev := (charFun_sub_taylor_isLittleO hL2 hMean).bound
      (show (0 : ℝ) < ε / (2 * w ^ 2) by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hbd_ev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (ht_zero.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdist : dist (w / Real.sqrt (n : ℝ)) 0 < δ := hN n ((le_max_left N 1).trans hn)
    have hbd := hδ hdist
    simp only [Real.norm_eq_abs, abs_sq] at hbd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
    calc (n : ℝ) * ‖charFun μ (w / Real.sqrt (n : ℝ)) -
            (1 - (v : ℂ) * ((w / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 / 2)‖
        ≤ (n : ℝ) * ((ε / (2 * w ^ 2)) * (w / Real.sqrt (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
      _ = ε / 2 := by rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hw, hn_pos.ne']
      _ < ε := half_lt_self hε
  have hexp_rem_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * (v * (w / Real.sqrt (n : ℝ)) ^ 2 / 2) ^ 2 / 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ v ^ 2 * w ^ 4 / (8 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 8)).mpr
          tendsto_natCast_atTop_atTop)
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']; ring
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      ‖charFun μ (w / Real.sqrt (n : ℝ)) ^ n - Complex.exp (-((v * w ^ 2 / 2 : ℝ) : ℂ))‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using hrem_zero.add hexp_rem_zero)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set t : ℝ := w / Real.sqrt (n : ℝ)
    set y : ℝ := v * t ^ 2 / 2
    set ζ : ℂ := Complex.exp (-((y : ℝ) : ℂ))
    have hζ_pow : ζ ^ n = Complex.exp (-((v * w ^ 2 / 2 : ℝ) : ℂ)) := by
      dsimp only [ζ, y, t]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      push_cast
      field_simp [hne]
    have hζ_norm : ‖ζ‖ ≤ 1 := by
      dsimp only [ζ]
      rw [show -((y : ℝ) : ℂ) = ((-y : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by dsimp only [y]; nlinarith [hVar.le, sq_nonneg t])
    have hpow_bd := norm_pow_sub_pow_le (norm_charFun_le_one (μ := μ) t) hζ_norm n
    rw [hζ_pow] at hpow_bd
    have hsub_eq : charFun μ t - ζ =
        (charFun μ t - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)) -
          (ζ - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)) := by ring
    have h2 : ‖ζ - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ y ^ 2 / 2 := by
      have heq : ζ - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2) =
          (((Real.exp (-y) - (1 - y) : ℝ)) : ℂ) := by
        dsimp only [ζ, y]; rw [Complex.ofReal_sub, Complex.ofReal_exp]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact abs_one_sub_sub_exp_neg_le (by dsimp only [y]; positivity)
    have hstep : ‖charFun μ t - ζ‖ ≤
        ‖charFun μ t - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ + y ^ 2 / 2 := by
      rw [hsub_eq]; exact (norm_sub_le _ _).trans (add_le_add le_rfl h2)
    calc ‖charFun μ t ^ n - Complex.exp (-((v * w ^ 2 / 2 : ℝ) : ℂ))‖
        ≤ (n : ℝ) * ‖charFun μ t - ζ‖ := hpow_bd
      _ ≤ (n : ℝ) * (‖charFun μ t - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ + y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (n : ℝ) * ‖charFun μ t - (1 - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ + (n : ℝ) * y ^ 2 / 2 := by
          ring
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_zero

private lemma tendsto_sqrt_mul_pow_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ρ ^ n) atTop (𝓝 0) := by
  by_cases hρz : ρ = 0
  · subst hρz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [Nat.ne_of_gt hn]
  have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
  have hb : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρpos hρ1)
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (-Real.log ρ) hb).comp
    tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  simp only [Function.comp_def, ← Real.sqrt_eq_rpow]
  rw [show -(-Real.log ρ) * (n : ℝ) = Real.log ρ * (n : ℝ) by ring,
    ← Real.rpow_def_of_pos hρpos, Real.rpow_natCast]

/-- **Uniform smoothed boxcar local CLT**: for any centered finite-variance non-lattice probability
measure `μ` on `ℝ`, any `a ≤ b`, and any bandwidth `A > 0`,
`√n · ∫ smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n)` converges uniformly in `s ∈ ℝ` to
`((b - a) / (√(2π) · √(Var[id; μ]))) · exp(-s^2 / (2 · Var[id; μ] · n))`. -/
theorem tendsto_forall_sqrt_mul_integral_smoothedBoxcar_convolutionPower
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {a b A : ℝ} (hab : a ≤ b) (hA : 0 < A) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |Real.sqrt (n : ℝ) * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
        ((b - a) / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
          Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))| < ε := by
  intro ε hε
  set v : ℝ := variance id μ
  have hsqrt_eq : Real.sqrt (2 * Real.pi) * Real.sqrt v = Real.sqrt (2 * Real.pi * v) :=
    (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) v).symm
  obtain ⟨δ, hδ_pos, hδA, hδ_exp⟩ := exists_delta_norm_charFun_le_exp hL2 hMean hVar hA
  obtain ⟨ρ, hρ1, hρ0, hρ_bd⟩ := exists_lt_one_forall_abs_mem_Icc_norm_charFun_le hNonLat hδ_pos hδA
  set g : ℝ → ℂ := fun w ↦ Complex.exp (-((v * w ^ 2 / 2 : ℝ) : ℂ))
  have hg_norm : ∀ w : ℝ, ‖g w‖ = Real.exp (-(v * w ^ 2 / 2)) := fun w ↦ by
    dsimp only [g]
    rw [show -((v * w ^ 2 / 2 : ℝ) : ℂ) = ((-(v * w ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hint_exp4 : Integrable (fun w : ℝ ↦ 2 * (b - a) * Real.exp (-(v * w ^ 2 / 4))) := by
    have h0 := integrable_exp_neg_mul_sq (show 0 < v / 4 by positivity)
    exact (h0.congr (ae_of_all _ fun w ↦ by ring_nf)).const_mul (2 * (b - a))
  have hmid_zero : Tendsto (fun n : ℕ ↦
      ∫ w : ℝ, (Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ))).indicator
        (fun w : ℝ ↦ ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
          boxcarFourier a b (w / Real.sqrt (n : ℝ)) *
          charFun μ (w / Real.sqrt (n : ℝ)) ^ n - ((b - a : ℝ) : ℂ) * g w‖) w)
      atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (fun w ↦ 2 * (b - a) * Real.exp (-(v * w ^ 2 / 4))) ?_ hint_exp4 ?_ ?_
    · intro n
      have hbf := continuous_boxcarFourier a b
      have hcf : Continuous (charFun μ) := continuous_charFun
      have hcont : Continuous (fun w : ℝ ↦
          ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
            boxcarFourier a b (w / Real.sqrt (n : ℝ)) *
            charFun μ (w / Real.sqrt (n : ℝ)) ^ n - ((b - a : ℝ) : ℂ) * g w‖) := by fun_prop
      exact hcont.aestronglyMeasurable.indicator measurableSet_Icc
    · intro n
      refine ae_of_all _ fun w ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) w)]
      by_cases hw : w ∈ Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ))
      · rw [Set.indicator_of_mem hw]
        by_cases hn0 : n = 0
        · subst hn0
          simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Set.Icc_self,
            Set.mem_singleton_iff] at hw
          subst hw
          simp [boxcarFourier_zero, g, hab]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hw_abs : |w| ≤ δ * Real.sqrt (n : ℝ) := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
        have hwr_abs : |w / Real.sqrt (n : ℝ)| ≤ δ := by
          rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; exact hw_abs
        have htent : ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ))‖ ≤ 1 := by
          have hle1 : |w| / (A * Real.sqrt (n : ℝ)) ≤ 1 :=
            (div_le_one (mul_pos hA hr_pos)).mpr
              (hw_abs.trans (mul_le_mul_of_nonneg_right hδA hr_pos.le))
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)]
          exact sub_le_self 1 (div_nonneg (abs_nonneg _) (mul_pos hA hr_pos).le)
        have hcf_bd : ‖charFun μ (w / Real.sqrt (n : ℝ)) ^ n‖ ≤ Real.exp (-(v * w ^ 2 / 4)) := by
          rw [norm_pow]
          calc ‖charFun μ (w / Real.sqrt (n : ℝ))‖ ^ n
              ≤ (Real.exp (-(v * (w / Real.sqrt (n : ℝ)) ^ 2 / 4))) ^ n :=
                pow_le_pow_left₀ (norm_nonneg _) (hδ_exp _ hwr_abs) n
            _ = Real.exp ((n : ℝ) * -(v * (w / Real.sqrt (n : ℝ)) ^ 2 / 4)) :=
                (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-(v * w ^ 2 / 4)) := by
                congr 1; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
        have h1 : ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
              boxcarFourier a b (w / Real.sqrt (n : ℝ)) *
              charFun μ (w / Real.sqrt (n : ℝ)) ^ n‖ ≤ (b - a) * Real.exp (-(v * w ^ 2 / 4)) := by
          rw [norm_mul, norm_mul]
          calc ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ))‖ *
                ‖boxcarFourier a b (w / Real.sqrt (n : ℝ))‖ *
                ‖charFun μ (w / Real.sqrt (n : ℝ)) ^ n‖
              ≤ (1 * (b - a)) * Real.exp (-(v * w ^ 2 / 4)) :=
                mul_le_mul (mul_le_mul htent (norm_boxcarFourier_le hab _)
                  (norm_nonneg _) zero_le_one) hcf_bd (norm_nonneg _) (by linarith)
            _ = (b - a) * Real.exp (-(v * w ^ 2 / 4)) := by ring
        have h2 : ‖((b - a : ℝ) : ℂ) * g w‖ ≤ (b - a) * Real.exp (-(v * w ^ 2 / 4)) := by
          rw [norm_mul, hg_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hab)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sub_nonneg.mpr hab)
          nlinarith [sq_nonneg w, hVar.le]
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [Set.indicator_of_notMem hw]
        exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hab)) (Real.exp_pos _).le
    · refine ae_of_all _ fun w ↦ ?_
      have hge : ∀ᶠ n : ℕ in atTop,
          w ∈ Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ)) := by
        have htop : ∀ᶠ n : ℕ in atTop, |w| / δ ≤ Real.sqrt (n : ℝ) :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (|w| / δ)
        filter_upwards [htop] with n hn
        have hwδ : |w| ≤ δ * Real.sqrt (n : ℝ) := (div_le_iff₀' hδ_pos).mp hn
        exact ⟨by linarith [(abs_le.mp hwδ).1], (abs_le.mp hwδ).2⟩
      have hlim_in : Tendsto (fun n : ℕ ↦
          ‖(((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
            boxcarFourier a b (w / Real.sqrt (n : ℝ)) *
            charFun μ (w / Real.sqrt (n : ℝ)) ^ n - ((b - a : ℝ) : ℂ) * g w‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)))
            atTop (𝓝 1) := by
          have hr : Tendsto (fun n : ℕ ↦ 1 - |w| / (A * Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              ((tendsto_const_mul_atTop_of_pos hA).mpr
                (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
          exact ((Complex.continuous_ofReal.tendsto 1).comp hr).congr fun _ ↦ rfl
        have h2 : Tendsto (fun n : ℕ ↦ boxcarFourier a b (w / Real.sqrt (n : ℝ)))
            atTop (𝓝 ((b - a : ℝ) : ℂ)) := by
          rw [← boxcarFourier_zero a b]
          exact (continuous_boxcarFourier a b).continuousAt.tendsto.comp
            (tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
        have h3 := tendsto_charFun_div_sqrt_pow hL2 hMean hVar w
        have hprod : Tendsto (fun n : ℕ ↦
            (((1 - |w| / (A * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
              boxcarFourier a b (w / Real.sqrt (n : ℝ)) *
              charFun μ (w / Real.sqrt (n : ℝ)) ^ n) atTop (𝓝 (((b - a : ℝ) : ℂ) * g w)) := by
          simpa only [one_mul, g] using (h1.mul h2).mul h3
        have hsub := (hprod.sub (tendsto_const_nhds (x := ((b - a : ℝ) : ℂ) * g w))).norm
        simpa only [sub_self, norm_zero] using hsub
      refine hlim_in.congr' ?_
      filter_upwards [hge] with n hn
      rw [Set.indicator_of_mem hn]
  have houter_zero :
      Tendsto (fun n : ℕ ↦ 2 * A * (b - a) * (Real.sqrt (n : ℝ) * ρ ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_mul_pow_zero hρ0 hρ1).const_mul (2 * A * (b - a))
  have hgauss_tail_zero : Tendsto (fun n : ℕ ↦
      ∫ w in (Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ)))ᶜ,
        Real.exp (-(v * w ^ 2 / 2))) atTop (𝓝 0) := by
    have h0 := integrable_exp_neg_mul_sq_div_two' hVar
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ w : ℝ, ((Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ)))ᶜ).indicator
          (fun w : ℝ ↦ Real.exp (-(v * w ^ 2 / 2))) w) atTop (𝓝 0) := by
      rw [← integral_zero (ℝ) (ℝ)]
      refine tendsto_integral_of_dominated_convergence (fun w ↦ Real.exp (-(v * w ^ 2 / 2)))
        (fun n ↦ h0.aestronglyMeasurable.indicator measurableSet_Icc.compl) h0
        (fun n ↦ ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) w)]
          exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) w)
        (ae_of_all _ fun w ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [(Real.tendsto_sqrt_atTop.comp
            tendsto_natCast_atTop_atTop).eventually_gt_atTop (|w| / δ)] with n hn
          have hwδ : |w| ≤ δ * Real.sqrt (n : ℝ) := ((div_lt_iff₀' hδ_pos).mp hn).le
          have hmem : w ∈ Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ)) :=
            ⟨by linarith [(abs_le.mp hwδ).1], (abs_le.mp hwδ).2⟩
          exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _).symm)
    exact hlim.congr fun n ↦ integral_indicator measurableSet_Icc.compl
  have hpiε : 0 < Real.pi * ε / 2 := by positivity
  have h1_ev := hmid_zero.eventually (gt_mem_nhds hpiε)
  have h2_ev := houter_zero.eventually (gt_mem_nhds hpiε)
  have h3_ev : ∀ᶠ n : ℕ in atTop,
      (b - a) * ∫ w in (Set.Icc (-δ * Real.sqrt (n : ℝ)) (δ * Real.sqrt (n : ℝ)))ᶜ,
        Real.exp (-(v * w ^ 2 / 2)) < Real.pi * ε / 2 := by
    by_cases hba : b - a = 0
    · filter_upwards with n; rw [hba, zero_mul]; exact hpiε
    · exact (hgauss_tail_zero.const_mul (b - a)).eventually (gt_mem_nhds (by simpa using hpiε))
  filter_upwards [Filter.eventually_ge_atTop 1, h1_ev, h2_ev, h3_ev] with n hn h1 h2 h3 s
  have hbound := abs_sqrt_mul_integral_smoothedBoxcar_sub_gaussian_le μ hab hA hn hVar s
  set r : ℝ := Real.sqrt (n : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set In : Set ℝ := Set.Icc (-A * r) (A * r)
  set J1 : Set ℝ := Set.Icc (-δ * r) (δ * r)
  set J2 : Set ℝ := {w ∈ In | δ * r < |w|}
  have hJ1_sub : J1 ⊆ In := fun w hw ↦
    ⟨by nlinarith [hw.1, hδA, hr_pos.le], by nlinarith [hw.2, hδA, hr_pos.le]⟩
  have hJ2_sub : J2 ⊆ In := Set.sep_subset In _
  have hJ2_meas : MeasurableSet J2 :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const continuous_abs.measurable)
  have hJ_disj : Disjoint J1 J2 := Set.disjoint_left.mpr fun w hw1 hw2 ↦
    not_lt_of_ge (abs_le.mpr ⟨by linarith [hw1.1], hw1.2⟩) hw2.2
  have hJ_union : J1 ∪ J2 = In := by
    ext w; simp only [J1, J2, In, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro (hw1 | ⟨hwIn, _⟩)
      · exact ⟨by nlinarith [hw1.1, hδA, hr_pos.le], by nlinarith [hw1.2, hδA, hr_pos.le]⟩
      · exact hwIn
    · intro hwIn
      rcases le_or_gt |w| (δ * r) with hle | hgt
      · exact Or.inl (by rcases abs_le.mp hle with ⟨hl, hr⟩; exact ⟨by linarith, hr⟩)
      · exact Or.inr ⟨hwIn, hgt⟩
  set Fw : ℝ → ℝ := fun w ↦
    ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) * charFun μ (w / r) ^ n -
      ((b - a : ℝ) : ℂ) * g w‖
  have hFw_cont : Continuous Fw := by
    have hbf := continuous_boxcarFourier a b
    have hcf : Continuous (charFun μ) := continuous_charFun
    fun_prop
  have hFw_intIn : IntegrableOn Fw In := hFw_cont.continuousOn.integrableOn_Icc
  have hsplit_In : ∫ w in In, Fw w = (∫ w in J1, Fw w) + ∫ w in J2, Fw w := by
    rw [← hJ_union, setIntegral_union hJ_disj hJ2_meas (hFw_intIn.mono_set hJ1_sub)
      (hFw_intIn.mono_set hJ2_sub)]
  have hJ1_bd : ∫ w in J1, Fw w < Real.pi * ε / 2 := by
    rwa [← integral_indicator measurableSet_Icc]
  have hJ2_tri : ∫ w in J2, Fw w ≤
      (∫ w in J2, ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) *
        charFun μ (w / r) ^ n‖) +
      ∫ w in J2, (b - a) * Real.exp (-(v * w ^ 2 / 2)) := by
    have ha1 : IntegrableOn (fun w ↦ ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) *
        boxcarFourier a b (w / r) * charFun μ (w / r) ^ n‖) J2 := by
      have hbf := continuous_boxcarFourier a b
      have hcf : Continuous (charFun μ) := continuous_charFun
      exact (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set hJ2_sub
    have ha2 : IntegrableOn (fun w ↦ (b - a) * Real.exp (-(v * w ^ 2 / 2))) J2 :=
      ((integrable_exp_neg_mul_sq_div_two' hVar).const_mul (b - a)).integrableOn
    calc ∫ w in J2, Fw w
        ≤ ∫ w in J2, (‖(((1 - |w| / (A * r) : ℝ) : ℂ)) *
            boxcarFourier a b (w / r) * charFun μ (w / r) ^ n‖ +
            (b - a) * Real.exp (-(v * w ^ 2 / 2))) :=
          setIntegral_mono_on (hFw_intIn.mono_set hJ2_sub) (ha1.add ha2) hJ2_meas
            fun w _ ↦ by
              dsimp only [Fw]
              have hg' : ‖((b - a : ℝ) : ℂ) * g w‖ = (b - a) * Real.exp (-(v * w ^ 2 / 2)) := by
                rw [norm_mul, hg_norm, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.mpr hab)]
              rw [← hg']; exact norm_sub_le _ _
      _ = _ := integral_add ha1 ha2
  have hJ2_1 : ∫ w in J2, ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) *
        charFun μ (w / r) ^ n‖ ≤ 2 * A * (b - a) * (r * ρ ^ n) := by
    have hpt : ∀ w ∈ J2, ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) * boxcarFourier a b (w / r) *
        charFun μ (w / r) ^ n‖ ≤ (b - a) * ρ ^ n := fun w hw ↦ by
      have hwIn := hJ2_sub hw
      have hw_abs : |w| ≤ A * r := abs_le.mpr ⟨by linarith [hwIn.1], hwIn.2⟩
      have hwr_hi : |w / r| ≤ A := by
        rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; exact hw_abs
      have hwr_lo : δ ≤ |w / r| := by
        rw [abs_div, abs_of_pos hr_pos, le_div_iff₀ hr_pos]; exact hw.2.le
      have htent : ‖(((1 - |w| / (A * r) : ℝ) : ℂ))‖ ≤ 1 := by
        have hle1 : |w| / (A * r) ≤ 1 := (div_le_one (mul_pos hA hr_pos)).mpr hw_abs
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)]
        exact sub_le_self 1 (div_nonneg (abs_nonneg _) (mul_pos hA hr_pos).le)
      have hcf : ‖charFun μ (w / r) ^ n‖ ≤ ρ ^ n := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hρ_bd _ hwr_lo hwr_hi) n
      rw [norm_mul, norm_mul]
      calc ‖(((1 - |w| / (A * r) : ℝ) : ℂ))‖ * ‖boxcarFourier a b (w / r)‖ *
            ‖charFun μ (w / r) ^ n‖
          ≤ (1 * (b - a)) * ρ ^ n :=
            mul_le_mul (mul_le_mul htent (norm_boxcarFourier_le hab _) (norm_nonneg _) zero_le_one)
              hcf (norm_nonneg _) (by linarith)
        _ = (b - a) * ρ ^ n := by ring
    have ha1 : IntegrableOn (fun w ↦ ‖(((1 - |w| / (A * r) : ℝ) : ℂ)) *
        boxcarFourier a b (w / r) * charFun μ (w / r) ^ n‖) J2 := by
      have hbf := continuous_boxcarFourier a b
      have hcf : Continuous (charFun μ) := continuous_charFun
      exact (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set hJ2_sub
    have hfinJ2 : volume J2 ≠ ⊤ := (measure_mono hJ2_sub |>.trans_lt measure_Icc_lt_top).ne
    have hvol : volume.real J2 ≤ 2 * A * r := by
      calc volume.real J2 ≤ volume.real In := measureReal_mono hJ2_sub measure_Icc_lt_top.ne
        _ = 2 * A * r := by
            rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith)]
            ring
    calc ∫ w in J2, _ ≤ ∫ _ in J2, (b - a) * ρ ^ n :=
          setIntegral_mono_on ha1 (integrableOn_const (hs := hfinJ2)) hJ2_meas hpt
      _ = volume.real J2 * ((b - a) * ρ ^ n) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * A * r) * ((b - a) * ρ ^ n) :=
          mul_le_mul_of_nonneg_right hvol (mul_nonneg (sub_nonneg.mpr hab) (pow_nonneg hρ0 n))
      _ = 2 * A * (b - a) * (r * ρ ^ n) := by ring
  have hJ2_2_plus_tail :
      (∫ w in J2, (b - a) * Real.exp (-(v * w ^ 2 / 2))) +
        (b - a) * ∫ w in Inᶜ, Real.exp (-(v * w ^ 2 / 2)) ≤
      (b - a) * ∫ w in J1ᶜ, Real.exp (-(v * w ^ 2 / 2)) := by
    have hI0 := integrable_exp_neg_mul_sq_div_two' hVar
    rw [integral_const_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab)
    have hdisj : Disjoint J2 Inᶜ := Set.disjoint_left.mpr fun w hw2 hwIc ↦ hwIc (hJ2_sub hw2)
    have hsub : J2 ∪ Inᶜ ⊆ J1ᶜ := by
      rintro w (hw2 | hwIc)
      · intro hw1; exact not_le_of_gt hw2.2 (abs_le.mpr ⟨by linarith [hw1.1], hw1.2⟩)
      · intro hw1; exact hwIc (hJ1_sub hw1)
    rw [← setIntegral_union hdisj measurableSet_Icc.compl hI0.integrableOn hI0.integrableOn]
    exact setIntegral_mono_set hI0.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  have htotal : (∫ w in In, Fw w) + (b - a) * ∫ w in Inᶜ, Real.exp (-(v * w ^ 2 / 2)) <
      2 * Real.pi * ε := by
    linarith [hsplit_In, hJ1_bd, hJ2_tri, hJ2_1, hJ2_2_plus_tail, h1, h2, h3]
  have hrew : (b - a) / Real.sqrt (2 * Real.pi * v) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v)) =
      (b - a) / (Real.sqrt (2 * Real.pi) * Real.sqrt v) *
        Real.exp (-s ^ 2 / (2 * v * (n : ℝ))) := by
    rw [hsqrt_eq]; ring_nf
  rw [← hrew]
  calc |r * ∫ x, smoothedBoxcar a b A (x - s) ∂(μ.convolutionPower n) -
          ((b - a) / Real.sqrt (2 * Real.pi * v)) * Real.exp (-s ^ 2 / (2 * (n : ℝ) * v))|
      ≤ (2 * Real.pi)⁻¹ *
          ((∫ w in In, Fw w) + (b - a) * ∫ w in Inᶜ, Real.exp (-(v * w ^ 2 / 2))) := by
        convert hbound using 1; ring
    _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * ε) := mul_lt_mul_of_pos_left htotal (by positivity)
    _ = ε := by field_simp [Real.pi_ne_zero]

end ProbabilityTheory
