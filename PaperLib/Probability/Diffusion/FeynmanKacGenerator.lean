module

public import PaperLib.Probability.Diffusion.KilledFeynmanKac

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Infinitesimal Generator and Uniform Quadratic Growth of Killed Feynman–Kac Semigroups

This module establishes the infinitesimal generator convergence and uniform quadratic spatial
growth bound for the killed Feynman–Kac semigroup `PaperLib.ProbabilityTheory.killedFeynmanKac`
associated with multivariate additive-noise SDEs `dX_t = φ₁(X_t) dt + (diffSqrt A) dW_t`
(`A.PosSemidef`, globally Lipschitz drift `φ₁`) on `Euc(d) = EuclideanSpace ℝ (Fin d)`:

1. **Infinitesimal generator**: `PaperLib.ProbabilityTheory.tendsto_generator_killedFeynmanKac`
   proves that for any `C²` test function `f` with uniformly bounded `f`, `Df`, and `D²f`, and any
   bounded continuous killing rate `q`,
   `h⁻¹ * (killedFeynmanKac A φ₁ q f h x - f x) → L f(x) - q(x) f(x)` as `h → 0⁺`, where `L` is
   `kolmogorovOperator A φ₁ 0`.
2. **Uniform quadratic growth bound**:
   `PaperLib.ProbabilityTheory.exists_bound_killedFeynmanKac_sub_div_le` proves that there exists
   `C ≥ 0` independent of `y : Euc(d)` and `h ∈ (0, 1]` such that
   `|h⁻¹ * (killedFeynmanKac A φ₁ q f h y - f y)| ≤ C * (1 + ‖y‖ ^ 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal Gradient NNReal Real

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Infinitesimal generator and uniform quadratic growth bound -/

section GeneratorAndGrowth

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Icc (min u 0) (max u 0))
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (hx.2.trans (max_le (le_abs_self u) (abs_nonneg u))))
    (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa [Real.norm_eq_abs, mul_comm] using h

private lemma second_order_first_taylor_bound {d : ℕ} {f : Euc(d) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂) (y v : Euc(d)) :
    |f (y + v) - f y - fderiv ℝ f y v| ≤ M₂ * ‖v‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  have hd_path : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y + r • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hdf_path : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ f (y + r • v))
      (fderiv ℝ f (y + s • v) v) s := fun s ↦
    (hf1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hd_path s)
  have hd_lip : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (y + s • v) v - fderiv ℝ f y v‖ ≤ M₂ * ‖v‖ ^ 2 := fun s hs ↦ by
    have hf_df1 : ContDiff ℝ 1 (fderiv ℝ f) :=
      hf_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hderiv2 : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ fderiv ℝ f (y + r • v))
        (fderiv ℝ (fderiv ℝ f) (y + r • v) v) r := fun r ↦
      (hf_df1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
        r (hd_path r)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ ↦ fderiv ℝ f (y + r • v))
      (f' := fun r : ℝ ↦ fderiv ℝ (fderiv ℝ f) (y + r • v) v) (s := Icc 0 s)
      (fun r _ ↦ (hderiv2 r).hasDerivWithinAt)
      (fun r _ ↦ ((fderiv ℝ (fderiv ℝ f) (y + r • v)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hf_d2 _) (norm_nonneg v)))
      (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    simp only [zero_smul, add_zero, sub_zero, Real.norm_of_nonneg hs.1] at hmv
    calc ‖fderiv ℝ f (y + s • v) v - fderiv ℝ f y v‖
        = ‖(fderiv ℝ f (y + s • v) - fderiv ℝ f y) v‖ := rfl
      _ ≤ ‖fderiv ℝ f (y + s • v) - fderiv ℝ f y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (M₂ * ‖v‖ * s) * ‖v‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg v)
      _ ≤ (M₂ * ‖v‖ * 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM₂ (norm_nonneg v))) (norm_nonneg v)
      _ = M₂ * ‖v‖ ^ 2 := by ring
  let g : ℝ → ℝ := fun s ↦ f (y + s • v) - f y - s * fderiv ℝ f y v
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (fderiv ℝ f (y + s • v) v - fderiv ℝ f y v) s := fun s ↦ by
    convert ((hdf_path s).sub_const (f y)).sub ((hasDerivAt_id s).mul_const (fderiv ℝ f y v))
      using 1
    · ext; simp [g]
    · simp
  have hmvg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun s ↦ fderiv ℝ f (y + s • v) v - fderiv ℝ f y v) (s := Icc 0 1)
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) hd_lip (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [g, Real.norm_eq_abs] using hmvg

private lemma integral_clm_diffSqrt_eq_zero {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin d) ℝ)
    {h : ℝ} (hh : 0 ≤ h) (L : Euc(d) →L[ℝ] ℝ) :
    ∫ a, L (Matrix.toEuclideanLin B (W h a)) ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hexp : ∀ a, L (Matrix.toEuclideanLin B (W h a)) =
      ∑ i : Fin d, L (EuclideanSpace.single i 1) *
        (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ) (Matrix.toEuclideanLin B (W h a)) := fun a ↦ by
    set v := Matrix.toEuclideanLin B (W h a)
    conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  simp_rw [hexp]
  have hZ_int : Integrable (fun a ↦ Matrix.toEuclideanLin B (W h a)) P := by
    have hm := hW.memLp_toEuclideanLin_sub B le_rfl hh one_pos
    simpa [hW.init_zero] using hm.integrable (by simp)
  rw [integral_finsetSum _ fun i _ ↦
    ((EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).integrable_comp hZ_int).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  let v : ℝ≥0 := ⟨h * ∑ j : Fin d, B i j ^ 2,
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hlaw : HasLaw (fun a ↦ Matrix.toEuclideanLin B (W h a) i) (gaussianReal 0 v) P := by
    simpa only [hW.init_zero, sub_zero, v] using hW.hasLaw_toEuclideanLin_sub_coord B le_rfl hh i
  change L (EuclideanSpace.single i 1) * ∫ a, Matrix.toEuclideanLin B (W h a) i ∂P = 0
  rw [hlaw.integral_eq, integral_id_gaussianReal, mul_zero]

private lemma l2_flow_bound {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C_fl ≥ 0, ∀ y : Euc(d), ∀ s ∈ Icc 0 T,
      Integrable (fun a ↦ ‖pathwiseFlow φ₁
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s‖ ^ 2) P ∧
      ∫ a, ‖pathwiseFlow φ₁
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s‖ ^ 2 ∂P ≤
        C_fl ^ 2 * (1 + ‖y‖) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  have htr : Matrix.trace (Bᵀ * B) = 2 * Matrix.trace A := trace_transpose_mul_diffSqrt hA
  have hgrowth : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.norm_sub_le z 0; have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
    simp only [sub_zero] at h1; linarith
  let C_fl : ℝ := (1 + ‖φ₁ 0‖ * T + √(max 1 (2 - 1)) * √(2 * Matrix.trace A) * √T) *
    Real.exp (K * T)
  refine ⟨C_fl, by dsimp only [C_fl]; positivity, fun y s hs ↦ ?_⟩
  let Φ : ℝ → Ω → Euc(d) := fun r a ↦
    pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (W u a)) y r
  have hΦ_proc : IsAdditiveNoiseProcess T (fun _ ↦ y) φ₁ id B W (fun r a ↦ Φ (max 0 r) a) := by
    rw [isAdditiveNoiseProcess_iff]
    refine ⟨fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) y).continuousOn.comp
        (continuous_const.max continuous_id).continuousOn (mapsTo_univ _ _), fun r hr a ↦ ?_⟩
    have hBw : Continuous (fun u ↦ Matrix.toEuclideanLin B (W u a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    rw [max_eq_right hr.1]
    have heq := pathwiseFlow_eq_integral hφ₁ hBw y r
    simp only [hW.init_zero, map_zero, sub_zero] at heq
    refine heq.trans ?_; congr 2
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.1] at hu
      exact congrArg φ₁ (congrArg (Φ · a) (max_eq_right hu.1)).symm
  have hΦ_meas : Measurable (Function.uncurry fun r a ↦ Φ (max 0 r) a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) y).comp (continuous_const.max continuous_id))
      (fun r ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y (le_max_left 0 r))
  have hm2 : MemLp (fun a ↦ ‖Φ s a‖) (ENNReal.ofReal 2) P := by
    simpa [max_eq_right hs.1] using memLp_norm_of_isAdditiveNoiseProcess hT (norm_nonneg _)
      K.coe_nonneg (by norm_num : (1 : ℝ) ≤ 2) (memLp_const ‖y‖) hφ₁.continuous.measurable
      hgrowth measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas hs
  have hint2 : Integrable (fun a ↦ ‖Φ s a‖ ^ 2) P := by
    have h1 := hm2.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal zero_le_two] at h1
    simpa only [norm_norm, Real.rpow_two] using h1
  have hbd := rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess hT (norm_nonneg _)
    K.coe_nonneg (by norm_num : (1 : ℝ) ≤ 2) (memLp_const ‖y‖) hφ₁.continuous.measurable
    hgrowth measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas hs
  simp only [max_eq_right hs.1, integral_const, probReal_univ, one_smul, htr] at hbd
  rw [← Real.rpow_mul (norm_nonneg y), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hbd
  have hle_c : (∫ a, ‖Φ s a‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ C_fl * (1 + ‖y‖) := by
    have hpre : ‖y‖ + ‖φ₁ 0‖ * s +
        √(max 1 (2 - 1)) * √(2 * Matrix.trace A) * √s ≤
        (1 + ‖φ₁ 0‖ * T + √(max 1 (2 - 1)) * √(2 * Matrix.trace A) * √T) * (1 + ‖y‖) := by
      have h1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg (φ₁ 0))
      have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2)
        (by positivity : 0 ≤ √(max 1 (2 - 1)) * √(2 * Matrix.trace A))
      nlinarith [norm_nonneg y, mul_nonneg (norm_nonneg (φ₁ 0)) hT,
        mul_nonneg (by positivity : 0 ≤ √(max 1 (2 - 1)) * √(2 * Matrix.trace A))
          (Real.sqrt_nonneg T)]
    exact hbd.trans ((mul_le_mul hpre
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg))
      (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp only [C_fl]; ring))
  refine ⟨hint2, ?_⟩
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hle_c 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    show 1 / (2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow] at hsq
  simpa only [Real.rpow_two] using hsq

private lemma measurable_intervalIntegral_flow_at {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q : Euc(d) → ℝ} (hq : Measurable q) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    Measurable (fun a : Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x r)) := by
  have heq : ((fun p : Euc(d) × Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) p.1 r)) ∘
      fun a : Ω ↦ (x, a)) = fun a : Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x r) := rfl
  rw [← heq]
  exact (measurable_intervalIntegral_pathwiseFlow hW B hφ₁ hq ht).comp
    (measurable_const.prodMk measurable_id)

private lemma tendsto_inv_mul_exp_sub_one_comp {u : ℝ → ℝ} {c : ℝ}
    (hu : HasDerivAt u c 0) (hu0 : u 0 = 0) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-u h) - 1)) (𝓝[>] 0) (𝓝 (-c)) := by
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) (u 0) := by
    have h0 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
      have hcomp := (Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa only [Function.comp_def, neg_zero, Real.exp_zero, one_mul] using hcomp
    rwa [hu0]
  have hd_comp : HasDerivAt (fun h : ℝ ↦ Real.exp (-u h)) (-c) 0 := by
    simpa only [Function.comp_def, neg_one_mul] using hd_exp.comp (0 : ℝ) hu
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_comp).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  refine hsl.congr fun h ↦ ?_
  simp [slope_def_field, hu0, div_eq_inv_mul]

private lemma tendsto_generator_killedFeynmanKac_aux {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {q : Euc(d) → ℝ} (hq_cont : Continuous q) {M_q : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q)
    (x : Euc(d)) :
    Tendsto (fun h ↦ h⁻¹ * ((∫ a, f (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x h) *
      Real.exp (-∫ r in (0 : ℝ)..h, q (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x r)) ∂P) - f x)) (𝓝[>] 0)
      (𝓝 (kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x) - q x * f x)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Ω → Euc(d) := fun h a ↦
    pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x h
  let Iq : ℝ → Ω → ℝ := fun h a ↦ ∫ r in (0 : ℝ)..h, q (Φ r a)
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hf_bd 0)
  have hMq_nn : 0 ≤ M_q := (abs_nonneg (q 0)).trans (hq_bd 0)
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)
  have hiq_bound : ∀ {h₁ : ℝ}, h₁ ∈ Ioc (0 : ℝ) 1 → ∀ a, |Iq h₁ a| ≤ M_q * h₁ :=
    fun {h₁} hh a ↦ by
      have h1 : ‖∫ r in (0 : ℝ)..h₁, q (Φ r a)‖ ≤ ∫ _ in (0 : ℝ)..h₁, M_q :=
        intervalIntegral.norm_integral_le_of_norm_le hh.1.le
          (.of_forall fun _ _ ↦ (Real.norm_eq_abs _).trans_le (hq_bd _))
          (intervalIntegrable_const (μ := volume))
      rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans_eq (by ring)
  have hexp_bound : ∀ {h₁ : ℝ}, h₁ ∈ Ioc (0 : ℝ) 1 → ∀ a,
      |Real.exp (-Iq h₁ a) - 1| ≤ M_q * h₁ * Real.exp M_q := fun {h₁} hh a ↦ by
    have h1 := abs_exp_sub_one_le (-Iq h₁ a); rw [abs_neg] at h1
    exact h1.trans (mul_le_mul (hiq_bound hh a)
      (Real.exp_le_exp.mpr ((hiq_bound hh a).trans
        ((mul_le_mul_of_nonneg_left hh.2 hMq_nn).trans_eq (mul_one M_q))))
      (Real.exp_pos _).le (mul_nonneg hMq_nn hh.1.le))
  have hgen0 := hW.tendsto_generator_of_contDiff_two hA hφ₁ hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2 x
  have hdom : Tendsto (fun h ↦ ∫ a, h⁻¹ * (f (Φ h a) * (Real.exp (-Iq h a) - 1)) ∂P)
      (𝓝[>] 0) (𝓝 (∫ _a, (-q x * f x) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ M₀ * M_q * Real.exp M_q) ?_ ?_ (integrable_const _) (.of_forall fun a ↦ ?_)
    · filter_upwards [hnhds] with h hh
      have hm_f : Measurable (fun a ↦ f (Φ h a)) := hf_c2.continuous.measurable.comp
        (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hh.1.le)
      have hm_iq : Measurable (fun a ↦ Iq h a) :=
        measurable_intervalIntegral_flow_at hW B hφ₁ hq_cont.measurable hh.1.le x
      have hm_e : Measurable (fun a ↦ Real.exp (-Iq h a) - 1) :=
        (Real.continuous_exp.measurable.comp hm_iq.neg).sub measurable_const
      exact (measurable_const.mul (hm_f.mul hm_e)).aestronglyMeasurable
    · filter_upwards [hnhds] with h hh
      refine .of_forall fun a ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh.1), abs_mul]
      calc h⁻¹ * (|f (Φ h a)| * |Real.exp (-Iq h a) - 1|)
          ≤ h⁻¹ * (M₀ * (M_q * h * Real.exp M_q)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hf_bd _) (hexp_bound ⟨hh.1, hh.2.le⟩ a) (abs_nonneg _) hM₀_nn)
              (inv_nonneg.mpr hh.1.le)
        _ = M₀ * M_q * Real.exp M_q := by field_simp [hh.1.ne']
    · have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      have hΦ_cont : Continuous (fun r ↦ Φ r a) := continuous_pathwiseFlow φ₁ hBw x
      have hΦ0 : Φ 0 a = x := pathwiseFlow_zero φ₁ _ x
      have hqΦ_cont : Continuous (fun r ↦ q (Φ r a)) := hq_cont.comp hΦ_cont
      have hderiv_iq : HasDerivAt (fun h ↦ Iq h a) (q x) 0 := by
        simpa [Iq, hΦ0] using intervalIntegral.integral_hasDerivAt_right
          (hqΦ_cont.intervalIntegrable 0 0) (hqΦ_cont.stronglyMeasurableAtFilter _ _)
          hqΦ_cont.continuousAt
      have hf_lim : Tendsto (fun h ↦ f (Φ h a)) (𝓝[>] 0) (𝓝 (f x)) := by
        have h1 : Tendsto (fun h ↦ f (Φ h a)) (𝓝 0) (𝓝 (f (Φ 0 a))) :=
          (hf_c2.continuous.comp hΦ_cont).continuousAt.tendsto
        rw [hΦ0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hmul := hf_lim.mul (tendsto_inv_mul_exp_sub_one_comp hderiv_iq (by simp [Iq]))
      rw [show f x * -q x = -q x * f x by ring] at hmul
      exact hmul.congr fun h ↦ by ring
  simp only [integral_const, probReal_univ, one_smul] at hdom
  have hlim_eq : kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x) + (-q x * f x) =
      kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x) - q x * f x := by ring
  rw [← hlim_eq]
  refine (hgen0.add hdom).congr' ?_
  filter_upwards [hnhds] with h hh
  have hm_f : Measurable (fun a ↦ f (Φ h a)) := hf_c2.continuous.measurable.comp
    (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hh.1.le)
  have hm_iq : Measurable (fun a ↦ Iq h a) :=
    measurable_intervalIntegral_flow_at hW B hφ₁ hq_cont.measurable hh.1.le x
  have hint1 : Integrable (fun a ↦ f (Φ h a) - f x) P :=
    Integrable.of_bound (hm_f.sub measurable_const).aestronglyMeasurable (2 * M₀)
      (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]; linarith [abs_sub (f (Φ h a)) (f x), hf_bd (Φ h a), hf_bd x])
  have hint2 : Integrable (fun a ↦ f (Φ h a) * (Real.exp (-Iq h a) - 1)) P :=
    Integrable.of_bound
      (hm_f.mul ((Real.continuous_exp.measurable.comp hm_iq.neg).sub
        measurable_const)).aestronglyMeasurable
      (M₀ * (M_q * h * Real.exp M_q)) (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bd _) (hexp_bound ⟨hh.1, hh.2.le⟩ a) (abs_nonneg _) hM₀_nn)
  have hint_main : Integrable (fun a ↦ f (Φ h a) * Real.exp (-Iq h a)) P := by
    have heq : (fun a ↦ f (Φ h a) * Real.exp (-Iq h a)) =
        fun a ↦ ((f (Φ h a) - f x) + f (Φ h a) * (Real.exp (-Iq h a) - 1)) + f x :=
      funext fun a ↦ by ring
    rw [heq]; exact (hint1.add hint2).add (integrable_const (f x))
  have hsub_int : (∫ a, f (Φ h a) * Real.exp (-Iq h a) ∂P) - f x =
      (∫ a, (f (Φ h a) - f x) ∂P) + ∫ a, f (Φ h a) * (Real.exp (-Iq h a) - 1) ∂P := by
    have h1 : (∫ a, f (Φ h a) * Real.exp (-Iq h a) ∂P) - f x =
        ∫ a, (f (Φ h a) * Real.exp (-Iq h a) - f x) ∂P := by
      rw [integral_sub hint_main (integrable_const (f x)), integral_const, probReal_univ, one_smul]
    rw [h1, ← integral_add hint1 hint2]
    refine integral_congr_ae (.of_forall fun a ↦ ?_); dsimp only [Φ, Iq]; ring
  rw [hsub_int, mul_add, integral_const_mul]

/-- **Infinitesimal generator of the killed Feynman–Kac semigroup**: for positive semidefinite
`A`, `K`-Lipschitz drift `φ₁`, `C²` test function `f` with uniformly bounded `f`, `Df`, and `D²f`,
and bounded continuous killing rate `q`,
`h⁻¹ * (killedFeynmanKac A φ₁ q f h x - f x) → L f(x) - q(x) f(x)` as `h → 0⁺`. -/
theorem tendsto_generator_killedFeynmanKac {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {q : Euc(d) → ℝ} (hq_cont : Continuous q) {M_q : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q)
    (x : Euc(d)) :
    Tendsto (fun h ↦ h⁻¹ * (killedFeynmanKac A φ₁ q f h x - f x)) (𝓝[>] 0)
      (𝓝 (kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x) - q x * f x)) := by
  simpa only [killedFeynmanKac_apply] using
    tendsto_generator_killedFeynmanKac_aux (isStandardBrownianVec_canonical d) hA hφ₁ hf_c2
      hf_bd hM₁ hM₂ hf_d1 hf_d2 hq_cont hq_bd x

private lemma l2_drift_remainder_bound {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {C_fl : ℝ} (_hCfl_nn : 0 ≤ C_fl)
    (hfl_l2 : ∀ y : Euc(d), ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun a ↦ ‖pathwiseFlow φ₁
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s‖ ^ 2) P ∧
      ∫ a, ‖pathwiseFlow φ₁
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s‖ ^ 2 ∂P ≤
        C_fl ^ 2 * (1 + ‖y‖) ^ 2)
    (y : Euc(d)) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
    let R : Ω → Euc(d) := fun a ↦
      pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y h - y -
        Matrix.toEuclideanLin B (W h a)
    let C_R2 : ℝ := 4 * (‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * C_fl ^ 2)
    Integrable (fun a ↦ ‖R a‖ ^ 2) P ∧
      ∫ a, ‖R a‖ ^ 2 ∂P ≤ C_R2 * h ^ 2 * (1 + ‖y‖ ^ 2) ∧
      MemLp R 2 P ∧
      ∫ a, ‖R a‖ ∂P ≤ √C_R2 * h * (1 + ‖y‖) := by
  intro B R C_R2
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hh0 : 0 ≤ h := hh.1.le
  have hCR2_nn : 0 ≤ C_R2 := by dsimp only [C_R2]; positivity
  have hgrowth : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.norm_sub_le z 0; have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
    simp only [sub_zero] at h1; linarith
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y s
  have hR_eq : ∀ a, R a = ∫ s in (0 : ℝ)..h, φ₁ (Φ s a) := fun a ↦ by
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have heq := pathwiseFlow_eq_integral hφ₁ hBw y h
    simp only [hW.init_zero, map_zero, sub_zero] at heq
    dsimp only [R, Φ]; rw [heq]; abel
  have hR_meas : Measurable R :=
    ((IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y hh0).sub measurable_const).sub
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        (hW.measurable_eval h))
  have hΦ_meas : Measurable (Function.uncurry fun s a ↦ Φ (max 0 s) a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) y).comp (continuous_const.max continuous_id))
      (fun s ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y (le_max_left 0 s))
  have hR_sq_pt : ∀ a, ‖R a‖ ^ 2 ≤
      2 * h * (‖φ₁ 0‖ ^ 2 * h + (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) := fun a ↦ by
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have hcont : Continuous (fun s ↦ ‖Φ s a‖) := (continuous_pathwiseFlow φ₁ hBw y).norm
    have hint1 : IntervalIntegrable (fun s ↦ ‖Φ s a‖) volume 0 h := hcont.intervalIntegrable 0 h
    have hint2 : IntervalIntegrable (fun s ↦ ‖Φ s a‖ ^ 2) volume 0 h :=
      (hcont.pow 2).intervalIntegrable 0 h
    have hR_pt : ‖R a‖ ≤ ‖φ₁ 0‖ * h + K * ∫ s in (0 : ℝ)..h, ‖Φ s a‖ := by
      rw [hR_eq a]
      refine (intervalIntegral.norm_integral_le_integral_norm hh0).trans ?_
      have hm := intervalIntegral.integral_mono_on hh0
        ((hφ₁.continuous.comp (continuous_pathwiseFlow φ₁ hBw y)).norm.intervalIntegrable 0 h)
        (intervalIntegrable_const.add (hint1.const_mul K)) (fun _ _ ↦ hgrowth _)
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint1.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
        smul_eq_mul, mul_comm h] at hm
      exact hm
    have hcs : (∫ s in (0 : ℝ)..h, ‖Φ s a‖) ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2 := by
      let c := (∫ s in (0 : ℝ)..h, ‖Φ s a‖) / h
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..h, (‖Φ s a‖ - c) ^ 2 :=
        intervalIntegral.integral_nonneg hh0 fun _ _ ↦ sq_nonneg _
      have hrew : (fun s ↦ (‖Φ s a‖ - c) ^ 2) =
          fun s ↦ (‖Φ s a‖ ^ 2 - 2 * c * ‖Φ s a‖) + c ^ 2 := funext fun _ ↦ by ring
      rw [hrew, intervalIntegral.integral_add (hint2.sub (hint1.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn hh0
      have halg : h * ((∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) -
            2 * c * (∫ s in (0 : ℝ)..h, ‖Φ s a‖) + h * c ^ 2) =
          h * (∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) - (∫ s in (0 : ℝ)..h, ‖Φ s a‖) ^ 2 := by
        dsimp only [c]; field_simp [hh.1.ne']; ring
      linarith
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hR_pt 2
    have h2 : (‖φ₁ 0‖ * h + K * ∫ s in (0 : ℝ)..h, ‖Φ s a‖) ^ 2 ≤
        2 * ((‖φ₁ 0‖ * h) ^ 2 + (K * ∫ s in (0 : ℝ)..h, ‖Φ s a‖) ^ 2) := by
      nlinarith [sq_nonneg (‖φ₁ 0‖ * h - K * ∫ s in (0 : ℝ)..h, ‖Φ s a‖)]
    have h3 : (K * ∫ s in (0 : ℝ)..h, ‖Φ s a‖) ^ 2 ≤
        (K : ℝ) ^ 2 * (h * ∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    calc ‖R a‖ ^ 2 ≤ 2 * ((‖φ₁ 0‖ * h) ^ 2 + (K * ∫ s in (0 : ℝ)..h, ‖Φ s a‖) ^ 2) := h1.trans h2
      _ ≤ 2 * ((‖φ₁ 0‖ * h) ^ 2 + (K : ℝ) ^ 2 * (h * ∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2)) := by
          linarith
      _ = 2 * h * (‖φ₁ 0‖ ^ 2 * h + (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) := by ring
  let ν : Measure ℝ := volume.restrict (Ioc 0 h)
  have hsq_eq : ∀ a, ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) =
      ∫⁻ s, ENNReal.ofReal (‖Φ (max 0 s) a‖ ^ 2) ∂ν := fun a ↦ by
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    rw [intervalIntegral.integral_of_le hh0,
      ofReal_integral_eq_lintegral_ofReal (f := fun s ↦ ‖Φ s a‖ ^ 2)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh0).mp
          (((continuous_pathwiseFlow φ₁ hBw y).norm.pow 2).intervalIntegrable 0 h))
        (.of_forall fun _ ↦ sq_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      congrArg (fun z ↦ ENNReal.ofReal (‖Φ z a‖ ^ 2)) (max_eq_right hs.1.le).symm
  have htonelli_sq : ∫⁻ a, ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) ∂P ≤
      ENNReal.ofReal (C_fl ^ 2 * (1 + ‖y‖) ^ 2 * h) := by
    rw [lintegral_congr hsq_eq,
      lintegral_lintegral_swap
        ((hΦ_meas.norm.pow_const 2).comp measurable_swap).ennreal_ofReal.aemeasurable]
    have hslice : ∀ s ∈ Ioc 0 h,
        ∫⁻ a, ENNReal.ofReal (‖Φ (max 0 s) a‖ ^ 2) ∂P ≤
          ENNReal.ofReal (C_fl ^ 2 * (1 + ‖y‖) ^ 2) := fun s hs ↦ by
      obtain ⟨hint_s, hbd_s⟩ := hfl_l2 y s ⟨hs.1.le, hs.2.trans hh.2⟩
      rw [lintegral_congr fun a ↦ congrArg (fun z ↦ ENNReal.ofReal (‖Φ z a‖ ^ 2))
            (max_eq_right hs.1.le),
        ← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hbd_s
    simpa [ν, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hh0,
      mul_comm, mul_assoc] using setLIntegral_mono' (μ := volume) measurableSet_Ioc hslice
  have hm_rhs : Measurable (fun a ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2)) := by
    rw [funext hsq_eq]
    exact ((hΦ_meas.norm.pow_const 2).comp measurable_swap).ennreal_ofReal.lintegral_prod_right'
      (ν := ν)
  have ha_nn : 0 ≤ 2 * h * ‖φ₁ 0‖ ^ 2 * h := by positivity
  have hb_nn : 0 ≤ 2 * h * (K : ℝ) ^ 2 := by positivity
  have hc_nn : 0 ≤ C_fl ^ 2 * (1 + ‖y‖) ^ 2 * h := by positivity
  have hR_lint : ∫⁻ a, ENNReal.ofReal (‖R a‖ ^ 2) ∂P ≤
      ENNReal.ofReal (C_R2 * h ^ 2 * (1 + ‖y‖ ^ 2)) := by
    calc ∫⁻ a, ENNReal.ofReal (‖R a‖ ^ 2) ∂P
        ≤ ∫⁻ a, ENNReal.ofReal (2 * h * ‖φ₁ 0‖ ^ 2 * h) +
            ENNReal.ofReal (2 * h * (K : ℝ) ^ 2) *
              ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) ∂P :=
          lintegral_mono fun a ↦ by
            have hsq_nn : 0 ≤ ∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2 :=
              intervalIntegral.integral_nonneg hh0 fun _ _ ↦ sq_nonneg _
            rw [← ENNReal.ofReal_mul hb_nn, ← ENNReal.ofReal_add ha_nn (mul_nonneg hb_nn hsq_nn)]
            exact ENNReal.ofReal_le_ofReal ((hR_sq_pt a).trans_eq (by ring))
      _ = ENNReal.ofReal (2 * h * ‖φ₁ 0‖ ^ 2 * h) * P univ +
            ENNReal.ofReal (2 * h * (K : ℝ) ^ 2) *
              ∫⁻ a, ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a‖ ^ 2) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hm_rhs]
      _ ≤ ENNReal.ofReal (2 * h * ‖φ₁ 0‖ ^ 2 * h) * 1 +
            ENNReal.ofReal (2 * h * (K : ℝ) ^ 2) *
              ENNReal.ofReal (C_fl ^ 2 * (1 + ‖y‖) ^ 2 * h) := by
          rw [measure_univ]; gcongr
      _ = ENNReal.ofReal (2 * h * ‖φ₁ 0‖ ^ 2 * h +
            2 * h * (K : ℝ) ^ 2 * (C_fl ^ 2 * (1 + ‖y‖) ^ 2 * h)) := by
          rw [mul_one, ← ENNReal.ofReal_mul hb_nn,
            ← ENNReal.ofReal_add ha_nn (mul_nonneg hb_nn hc_nn)]
      _ ≤ ENNReal.ofReal (C_R2 * h ^ 2 * (1 + ‖y‖ ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hy1 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
          have hy_nn : 0 ≤ 2 * h ^ 2 * ‖φ₁ 0‖ ^ 2 * ‖y‖ ^ 2 := by positivity
          have hk_le : 2 * h ^ 2 * ((K : ℝ) ^ 2 * C_fl ^ 2) * (1 + ‖y‖) ^ 2 ≤
              2 * h ^ 2 * ((K : ℝ) ^ 2 * C_fl ^ 2) * (2 * (1 + ‖y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hy1 (by positivity)
          dsimp only [C_R2]
          nlinarith [sq_nonneg h, sq_nonneg ‖φ₁ 0‖]
  have hR_int_sq : Integrable (fun a ↦ ‖R a‖ ^ 2) P := by
    refine ⟨(hR_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hR_lint.trans_lt ENNReal.ofReal_lt_top
  have hR_l2 : ∫ a, ‖R a‖ ^ 2 ∂P ≤ C_R2 * h ^ 2 * (1 + ‖y‖ ^ 2) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hCR2_nn (sq_nonneg h))
      (by positivity)),
      ofReal_integral_eq_lintegral_ofReal hR_int_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact hR_lint
  have hR_mem2 : MemLp R 2 P :=
    (memLp_norm_iff hR_meas.aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq hR_meas.norm.aestronglyMeasurable).mpr hR_int_sq)
  have hR_l1 : ∫ a, ‖R a‖ ∂P ≤ √C_R2 * h * (1 + ‖y‖) := by
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (.of_forall fun a ↦ norm_nonneg (R a))
      (.of_forall fun _ ↦ zero_le_one)
      (by simpa [ENNReal.ofReal_ofNat] using hR_mem2.norm) (memLp_const 1)
    simp only [mul_one, one_pow, Real.sqrt_one, integral_const, probReal_univ, one_smul,
      Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
    have hy1 : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    have hR_l2' : ∫ a, ‖R a‖ ^ 2 ∂P ≤ (√C_R2 * h * (1 + ‖y‖)) ^ 2 :=
      hR_l2.trans ((mul_le_mul_of_nonneg_left hy1 (mul_nonneg hCR2_nn (sq_nonneg h))).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt hCR2_nn]))
    exact hcs.trans ((Real.sqrt_le_sqrt hR_l2').trans_eq (Real.sqrt_sq (by positivity)))
  exact ⟨hR_int_sq, hR_l2, hR_mem2, hR_l1⟩

private lemma exists_bound_killedFeynmanKac_sub_div_le_aux {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {q : Euc(d) → ℝ} (hq_cont : Continuous q) {M_q : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) :
    ∃ C ≥ 0, ∀ y : Euc(d), ∀ h ∈ Ioc (0 : ℝ) 1,
      |h⁻¹ * ((∫ a, f (pathwiseFlow φ₁
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y h) *
        Real.exp (-∫ r in (0 : ℝ)..h, q (pathwiseFlow φ₁
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y r)) ∂P) - f y)| ≤
        C * (1 + ‖y‖ ^ 2) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  have htr : Matrix.trace (Bᵀ * B) = 2 * Matrix.trace A := trace_transpose_mul_diffSqrt hA
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hf_bd 0)
  have hMq_nn : 0 ≤ M_q := (abs_nonneg (q 0)).trans (hq_bd 0)
  obtain ⟨C_fl, hCfl_nn, hfl_l2⟩ := l2_flow_bound hW hA hφ₁ zero_le_one
  let C_R2 : ℝ := 4 * (‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * C_fl ^ 2)
  have hCR2_nn : 0 ≤ C_R2 := by dsimp only [C_R2]; positivity
  let C_D2 : ℝ := 2 * (2 * Matrix.trace A + C_R2)
  have htrA_nn : 0 ≤ 2 * Matrix.trace A := mul_nonneg zero_le_two hA.trace_nonneg
  let C_tot : ℝ := M₂ * C_D2 + 2 * M₁ * √C_R2 + M₀ * M_q * Real.exp M_q
  refine ⟨C_tot, by dsimp only [C_tot, C_D2]; positivity, fun y h hh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1.le
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y s
  let Z : Ω → Euc(d) := fun a ↦ Matrix.toEuclideanLin B (W h a)
  let D : Ω → Euc(d) := fun a ↦ Φ h a - y
  let R : Ω → Euc(d) := fun a ↦ D a - Z a
  let Iq : Ω → ℝ := fun a ↦ ∫ r in (0 : ℝ)..h, q (Φ r a)
  have hiq_le : ∀ a, |Iq a| ≤ M_q * h := fun a ↦ by
    have h1 : ‖∫ r in (0 : ℝ)..h, q (Φ r a)‖ ≤ ∫ _ in (0 : ℝ)..h, M_q :=
      intervalIntegral.norm_integral_le_of_norm_le hh0
        (.of_forall fun _ _ ↦ (Real.norm_eq_abs _).trans_le (hq_bd _))
        (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans_eq (by ring)
  have hexp_le : ∀ a, |Real.exp (-Iq a) - 1| ≤ M_q * h * Real.exp M_q := fun a ↦ by
    have h1 := abs_exp_sub_one_le (-Iq a); rw [abs_neg] at h1
    exact h1.trans (mul_le_mul (hiq_le a)
      (Real.exp_le_exp.mpr ((hiq_le a).trans
        ((mul_le_mul_of_nonneg_left hh.2 hMq_nn).trans_eq (mul_one M_q))))
      (Real.exp_pos _).le (mul_nonneg hMq_nn hh0))
  have hZ_mem2 : MemLp Z 2 P := by
    have hm := hW.memLp_toEuclideanLin_sub B le_rfl hh0 two_pos
    simpa [Z, hW.init_zero, ENNReal.ofReal_ofNat] using hm
  have hZ_l2 : ∫ a, ‖Z a‖ ^ 2 ∂P = 2 * Matrix.trace A * h := by
    simpa [Z, hW.init_zero, htr, mul_comm, mul_assoc, mul_left_comm] using
      hW.integral_norm_toEuclideanLin_sub_sq B le_rfl hh0
  obtain ⟨hR_int_sq, hR_l2, hR_mem2, hR_l1⟩ :=
    l2_drift_remainder_bound hW A hφ₁ hCfl_nn hfl_l2 y hh
  have hD_mem2 : MemLp D 2 P := by
    have heq : D = fun a ↦ R a + Z a := funext fun a ↦ by dsimp only [R, D, Z]; abel
    rw [heq]; exact hR_mem2.add hZ_mem2
  have hD_l2 : ∫ a, ‖D a‖ ^ 2 ∂P ≤ C_D2 * h * (1 + ‖y‖ ^ 2) := by
    have hpt : ∀ a, ‖D a‖ ^ 2 ≤ 2 * (‖Z a‖ ^ 2 + ‖R a‖ ^ 2) := fun a ↦ by
      have hDZ : D a = Z a + R a := by dsimp only [D, R]; abel
      have htri : ‖D a‖ ≤ ‖Z a‖ + ‖R a‖ := hDZ ▸ norm_add_le (Z a) (R a)
      have hsq : ‖D a‖ ^ 2 ≤ (‖Z a‖ + ‖R a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖Z a‖ - ‖R a‖)]
    have hh2 : h ^ 2 ≤ h := by nlinarith [hh0, hh.2]
    have hm1 : 2 * Matrix.trace A * h ≤ 2 * Matrix.trace A * h * (1 + ‖y‖ ^ 2) :=
      le_mul_of_one_le_right (mul_nonneg htrA_nn hh0) (by nlinarith [sq_nonneg ‖y‖])
    have hm2 : C_R2 * h ^ 2 * (1 + ‖y‖ ^ 2) ≤ C_R2 * h * (1 + ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 hCR2_nn) (by positivity)
    calc ∫ a, ‖D a‖ ^ 2 ∂P
        ≤ ∫ a, 2 * (‖Z a‖ ^ 2 + ‖R a‖ ^ 2) ∂P :=
          integral_mono hD_mem2.norm.integrable_sq
            ((hZ_mem2.norm.integrable_sq.add hR_int_sq).const_mul 2) hpt
      _ = 2 * (∫ a, ‖Z a‖ ^ 2 ∂P + ∫ a, ‖R a‖ ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add hZ_mem2.norm.integrable_sq hR_int_sq]
      _ ≤ 2 * (2 * Matrix.trace A * h + C_R2 * h ^ 2 * (1 + ‖y‖ ^ 2)) := by linarith
      _ ≤ 2 * (2 * Matrix.trace A * h * (1 + ‖y‖ ^ 2) + C_R2 * h * (1 + ‖y‖ ^ 2)) := by linarith
      _ = C_D2 * h * (1 + ‖y‖ ^ 2) := by dsimp only [C_D2]; ring
  have hint_f : Integrable (fun a ↦ f (Φ h a) * Real.exp (-Iq a) - f y) P := by
    have hm_iq : Measurable (fun a ↦ Iq a) :=
      measurable_intervalIntegral_flow_at hW B hφ₁ hq_cont.measurable hh0 y
    have hm_f : Measurable (fun a ↦ f (Φ h a)) := hf_c2.continuous.measurable.comp
      (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y hh0)
    refine Integrable.of_bound
      ((hm_f.mul (Real.continuous_exp.measurable.comp hm_iq.neg)).sub
        measurable_const).aestronglyMeasurable
      (M₀ * Real.exp M_q + M₀) (.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs]
    have hexp_b : Real.exp (-Iq a) ≤ Real.exp M_q :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans ((hiq_le a).trans
        ((mul_le_mul_of_nonneg_left hh.2 hMq_nn).trans_eq (mul_one M_q))))
    exact (abs_sub _ _).trans (by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using
        add_le_add (mul_le_mul (hf_bd _) hexp_b (Real.exp_pos _).le hM₀_nn) (hf_bd _))
  have hint_lin : Integrable (fun a ↦ fderiv ℝ f y (D a)) P :=
    (fderiv ℝ f y).integrable_comp (hD_mem2.integrable one_le_two)
  have hint_lin_R : Integrable (fun a ↦ fderiv ℝ f y (R a)) P :=
    (fderiv ℝ f y).integrable_comp (hR_mem2.integrable one_le_two)
  have hlin_eq : ∫ a, fderiv ℝ f y (D a) ∂P = ∫ a, fderiv ℝ f y (R a) ∂P := by
    have hZ_clm := (fderiv ℝ f y).integrable_comp (hZ_mem2.integrable one_le_two)
    have hsp : ∀ a, fderiv ℝ f y (D a) = fderiv ℝ f y (Z a) + fderiv ℝ f y (R a) := fun a ↦ by
      have : D a = Z a + R a := by dsimp only [D, R]; abel
      rw [this, map_add]
    simp_rw [hsp]
    rw [integral_add hZ_clm hint_lin_R,
      integral_clm_diffSqrt_eq_zero hW B hh0 (fderiv ℝ f y), zero_add]
  have hdiff_id : (∫ a, f (Φ h a) * Real.exp (-Iq a) ∂P) - f y =
      (∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P) +
      (∫ a, fderiv ℝ f y (R a) ∂P) +
      (∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P) := by
    have h1 : Integrable (fun a ↦ f (y + D a) - f y) P := by
      have heq : (fun a ↦ f (y + D a) - f y) = fun a ↦ f (Φ h a) - f y :=
        funext fun a ↦ by simp only [D, add_sub_cancel]
      rw [heq]
      exact Integrable.of_bound (((hf_c2.continuous.measurable.comp
        (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y hh0)).sub
        measurable_const).aestronglyMeasurable) (2 * M₀) (.of_forall fun a ↦ by
          rw [Real.norm_eq_abs]; linarith [abs_sub (f (Φ h a)) (f y), hf_bd (Φ h a), hf_bd y])
    have hrem2_int : Integrable (fun a ↦ f (Φ h a) * (Real.exp (-Iq a) - 1)) P := by
      have hcongr : (fun a ↦ f (Φ h a) * (Real.exp (-Iq a) - 1)) =
          fun a ↦ (f (Φ h a) * Real.exp (-Iq a) - f y) - (f (y + D a) - f y) := funext fun a ↦ by
        simp only [D, add_sub_cancel]; ring
      rw [hcongr]; exact hint_f.sub h1
    have hstep : (∫ a, f (Φ h a) * Real.exp (-Iq a) ∂P) - f y =
        ∫ a, (f (Φ h a) * Real.exp (-Iq a) - f y) ∂P := by
      have hint_main : Integrable (fun a ↦ f (Φ h a) * Real.exp (-Iq a)) P := by
        have heq : (fun a ↦ f (Φ h a) * Real.exp (-Iq a)) =
            fun a ↦ (f (Φ h a) * Real.exp (-Iq a) - f y) + f y := funext fun a ↦ by ring
        rw [heq]; exact hint_f.add (integrable_const (f y))
      rw [integral_sub hint_main (integrable_const (f y)), integral_const, probReal_univ, one_smul]
    have hadd1 : ∫ a, ((f (y + D a) - f y - fderiv ℝ f y (D a)) + fderiv ℝ f y (D a)) ∂P =
        (∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P) + ∫ a, fderiv ℝ f y (D a) ∂P :=
      integral_add (h1.sub hint_lin) hint_lin
    have hadd2 : ∫ a, (((f (y + D a) - f y - fderiv ℝ f y (D a)) + fderiv ℝ f y (D a)) +
          f (Φ h a) * (Real.exp (-Iq a) - 1)) ∂P =
        (∫ a, ((f (y + D a) - f y - fderiv ℝ f y (D a)) + fderiv ℝ f y (D a)) ∂P) +
          ∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P :=
      integral_add ((h1.sub hint_lin).add hint_lin) hrem2_int
    rw [hstep, ← hlin_eq, ← hadd1, ← hadd2]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp only [D, Φ, Iq, add_sub_cancel]; ring
  have hb1 : |∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P| ≤
      M₂ * C_D2 * h * (1 + ‖y‖ ^ 2) := by
    have h1 : ‖∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P‖ ≤ ∫ a, M₂ * ‖D a‖ ^ 2 ∂P :=
      norm_integral_le_of_norm_le (hD_mem2.norm.integrable_sq.const_mul M₂)
        (.of_forall fun a ↦ second_order_first_taylor_bound hf_c2 hM₂ hf_d2 y (D a))
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hD_l2 hM₂).trans_eq (by ring))
  have hb2 : |∫ a, fderiv ℝ f y (R a) ∂P| ≤ 2 * M₁ * √C_R2 * h * (1 + ‖y‖ ^ 2) := by
    have hy1 : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
    refine ((norm_integral_le_of_norm_le ((hR_mem2.integrable one_le_two).norm.const_mul M₁)
      (.of_forall fun a ↦ ((fderiv ℝ f y).le_opNorm (R a)).trans
        (mul_le_mul_of_nonneg_right (hf_d1 y) (norm_nonneg _)))).trans_eq
      (integral_const_mul _ _)).trans ?_
    calc M₁ * ∫ a, ‖R a‖ ∂P ≤ M₁ * (√C_R2 * h * (1 + ‖y‖)) :=
          mul_le_mul_of_nonneg_left hR_l1 hM₁
      _ ≤ M₁ * (√C_R2 * h * (2 * (1 + ‖y‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy1 (mul_nonneg (Real.sqrt_nonneg _) hh0)) hM₁
      _ = 2 * M₁ * √C_R2 * h * (1 + ‖y‖ ^ 2) := by ring
  have hb3 : |∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P| ≤
      M₀ * M_q * Real.exp M_q * h * (1 + ‖y‖ ^ 2) := by
    have h1 : ‖∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P‖ ≤
        ∫ _a, M₀ * M_q * Real.exp M_q * h ∂P :=
      norm_integral_le_of_norm_le (integrable_const (M₀ * M_q * Real.exp M_q * h))
        (.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hf_bd _) (hexp_le a) (abs_nonneg _) hM₀_nn).trans_eq (by ring))
    simp only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at h1
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖y‖]))
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh.1), hdiff_id]
  have habs3 : |(∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P) +
        (∫ a, fderiv ℝ f y (R a) ∂P) +
        (∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P)| ≤
      |∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P| +
        |∫ a, fderiv ℝ f y (R a) ∂P| +
        |∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have htri : |(∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P) +
      (∫ a, fderiv ℝ f y (R a) ∂P) +
      (∫ a, f (Φ h a) * (Real.exp (-Iq a) - 1) ∂P)| ≤ C_tot * h * (1 + ‖y‖ ^ 2) := by
    dsimp only [C_tot]; linarith
  calc h⁻¹ * _ ≤ h⁻¹ * (C_tot * h * (1 + ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hh0)
    _ = C_tot * (1 + ‖y‖ ^ 2) := by field_simp [hh.1.ne']

/-- **Uniform quadratic spatial growth bound** for the difference quotient
`h⁻¹ * (killedFeynmanKac A φ₁ q f h y - f y)` over `y : Euc(d)` and `h ∈ (0, 1]`. -/
theorem exists_bound_killedFeynmanKac_sub_div_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {q : Euc(d) → ℝ} (hq_cont : Continuous q) {M_q : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) :
    ∃ C ≥ 0, ∀ y : Euc(d), ∀ h ∈ Ioc (0 : ℝ) 1,
      |h⁻¹ * (killedFeynmanKac A φ₁ q f h y - f y)| ≤ C * (1 + ‖y‖ ^ 2) := by
  simpa only [killedFeynmanKac_apply] using
    exists_bound_killedFeynmanKac_sub_div_le_aux (isStandardBrownianVec_canonical d) hA hφ₁ hf_c2
      hf_bd hM₁ hM₂ hf_d1 hf_d2 hq_cont hq_bd

end GeneratorAndGrowth

end PaperLib.ProbabilityTheory
