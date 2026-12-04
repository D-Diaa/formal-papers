module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.DiskSubharmonic

/-!
# Fractional Derivative Representation and Discrete Hardy Estimates on the Disc

This file establishes the analytic foundations and discrete Hardy-type inequalities used to prove
the equivalence between fractional-derivative and iterated-derivative analytic Besov norms in
`PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BesovSubharmonic`, under the standard Lean
axioms.

## Main results

- `diskFractionalDeriv_differentiableOn`, `diskFractionalDeriv_comp`, `diskFractionalDeriv_zero`,
  `diskFractionalDeriv_one`, `eq_add_mul_diskFractionalDeriv_neg_one_deriv`: holomorphic and
  semigroup properties of `Complex.diskFractionalDeriv`.
- `diskFractionalDeriv_neg_eq_integral`: Gamma-kernel radial integral representation of
  `Complex.diskFractionalDeriv (-δ) h` for `δ > 0`.
- `exists_diskFractionalDeriv_nat_eq_sum`, `exists_pow_mul_iteratedDeriv_eq_sum`: Stirling-type
  algebraic identities relating `Complex.diskFractionalDeriv m` and `z ^ m * iteratedDeriv m`.
- `discrete_hardy_dyadic_le`, `lintegral_dyadic_series_rpow_le`: discrete Hardy and weighted
  dyadic series $L^p$ estimates valid for all $0 < p, q < \infty$.

## References

- G. H. Hardy and J. E. Littlewood, *Some properties of fractional integrals. II*, Math. Z. **34**
  (1932), 403–439.
- T. M. Flett, *The dual of an inequality of Hardy and Littlewood and some related inequalities*,
  J. Math. Anal. Appl. **38** (1972), 746–765.
- K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, Graduate Texts in Mathematics
  **226**, Springer, New York, 2005.
- M. Pavlović, *Function Classes on the Unit Disc*, De Gruyter Studies in Mathematics **52**,
  De Gruyter, Berlin, 2014.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### 1. Analytic Properties and Gamma-Kernel Representation of `diskFractionalDeriv` -/

/-- The `k`-th iterated complex derivative of a holomorphic function on the open unit disc is
holomorphic on the open unit disc. -/
lemma differentiableOn_iteratedDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) 1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

/-- The product `z ↦ z ^ k * iteratedDeriv k f z` is holomorphic on the open unit disc. -/
lemma differentiableOn_pow_mul_iteratedDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ w ^ k * iteratedDeriv k f w) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_id.pow k).mul (differentiableOn_iteratedDeriv hf k)

private lemma summable_nat_add_one_rpow_mul_pow (γ : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ γ) * q ^ n) := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (show n ≠ 0 by simpa using hn)]
  refine summable_of_ratio_test_tendsto_lt_one hq1
    (Eventually.of_forall fun n ↦ (by positivity : 0 < ((n + 1 : ℝ) ^ γ) * q ^ n).ne') ?_
  have heq : (fun n : ℕ ↦ ‖(((n + 1 : ℕ) + 1 : ℝ) ^ γ) * q ^ (n + 1)‖ /
      ‖((n + 1 : ℝ) ^ γ) * q ^ n‖) = fun n : ℕ ↦ ((1 + ((n + 1 : ℝ))⁻¹) ^ γ) * q := by
    ext n
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) + 1 : ℝ) ^ γ * q ^ (n + 1) := by positivity
    have hpos2 : (0 : ℝ) < (n + 1 : ℝ) ^ γ * q ^ n := by positivity
    rw [Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le, pow_succ]
    have hq_ne : q ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
    have h1 : (((n + 1 : ℕ) + 1 : ℝ) ^ γ * (q ^ n * q)) / ((n + 1 : ℝ) ^ γ * q ^ n) =
        (((n + 1 : ℕ) + 1 : ℝ) ^ γ / (n + 1 : ℝ) ^ γ) * q := by field_simp [hq_ne]
    rw [h1, ← Real.div_rpow (by positivity) (by positivity)]
    congr 2
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hn1]
  rw [heq]
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n + 1 : ℝ))⁻¹) atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hrpow : Tendsto (fun n : ℕ ↦ (1 + ((n + 1 : ℝ))⁻¹) ^ γ) atTop (nhds 1) := by
    simpa only [Real.one_rpow] using hbase.rpow_const (p := γ) (Or.inl one_ne_zero)
  simpa only [one_mul] using hrpow.mul tendsto_const_nhds

private lemma norm_diskTaylorCoeff_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M ≥ (0 : ℝ), ∀ n : ℕ, ‖Complex.diskTaylorCoeff f n‖ ≤ M / r ^ n := by
  have hclo := Metric.closedBall_subset_ball (x := (0 : ℂ)) hr1
  obtain ⟨w, _, hw⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr0.le)
    (continuous_norm.comp_continuousOn (hf.continuousOn.mono (sphere_subset_closedBall.trans hclo)))
  refine ⟨‖f w‖, norm_nonneg _, fun n ↦ ?_⟩
  rw [Complex.diskTaylorCoeff_def, norm_div, Complex.norm_natCast]
  exact norm_iteratedDeriv_le_of_sphere_bound (hf.mono hclo) hr0 fun z hz ↦ hw hz

private lemma diskFractionalDeriv_hasFPowerSeriesOnBall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (γ : ℝ) :
    HasFPowerSeriesOnBall (Complex.diskFractionalDeriv γ f)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ (((n + 1 : ℝ) ^ γ : ℝ) : ℂ) * Complex.diskTaylorCoeff f n)) 0 1 := by
  let c : ℕ → ℂ := fun n ↦ (((n + 1 : ℝ) ^ γ : ℝ) : ℂ) * Complex.diskTaylorCoeff f n
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have hr1 : (r' : ℝ) < 1 := by exact_mod_cast hr'
    let r₁ : ℝ := (1 + (r' : ℝ)) / 2
    have hr₁0 : 0 < r₁ := by simp only [r₁]; linarith [r'.coe_nonneg]
    have hr₁1 : r₁ < 1 := by simp only [r₁]; linarith
    obtain ⟨M, hM, hMbd⟩ := norm_diskTaylorCoeff_le hf hr₁0 hr₁1
    refine p.le_radius_of_summable_norm ?_
    have hsum : Summable (fun n : ℕ ↦ M * (((n + 1 : ℝ) ^ γ) * ((r' : ℝ) / r₁) ^ n)) :=
      (summable_nat_add_one_rpow_mul_pow γ (div_nonneg r'.coe_nonneg hr₁0.le)
        ((div_lt_one hr₁0).mpr (by simp only [r₁]; linarith))).mul_left M
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hcn : ‖c n‖ = ((n + 1 : ℝ) ^ γ) * ‖Complex.diskTaylorCoeff f n‖ := by
      simp only [c, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_add_one_pos n).le _)]
    rw [hcn, div_pow]
    calc
      ((n + 1 : ℝ) ^ γ) * ‖Complex.diskTaylorCoeff f n‖ * (r' : ℝ) ^ n
          ≤ ((n + 1 : ℝ) ^ γ) * (M / r₁ ^ n) * (r' : ℝ) ^ n := by gcongr; exact hMbd n
      _ = M * (((n + 1 : ℝ) ^ γ) * ((r' : ℝ) ^ n / r₁ ^ n)) := by ring
  have hfps := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)).mono one_pos hrad
  refine ⟨hfps.r_le, hfps.r_pos, fun {y} hy ↦ ?_⟩
  have hsum := hfps.hasSum hy
  have heq : p.sum (0 + y) = Complex.diskFractionalDeriv γ f (0 + y) := by
    change FormalMultilinearSeries.ofScalarsSum c (0 + y) = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [Complex.diskFractionalDeriv_def, smul_eq_mul, c]
  rwa [heq] at hsum

/-- The radial fractional derivative `Complex.diskFractionalDeriv γ f` of a holomorphic function on
the open unit disc is holomorphic on the open unit disc for every real order `γ`. -/
lemma diskFractionalDeriv_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (γ : ℝ) :
    DifferentiableOn ℂ (Complex.diskFractionalDeriv γ f) (Metric.ball (0 : ℂ) 1) := by
  have hball : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
    ext z
    rw [Metric.mem_ball, Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
  rw [hball]
  exact (diskFractionalDeriv_hasFPowerSeriesOnBall hf γ).analyticOnNhd.differentiableOn

private lemma diskTaylorCoeff_diskFractionalDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (γ : ℝ) (n : ℕ) :
    Complex.diskTaylorCoeff (Complex.diskFractionalDeriv γ f) n =
      (((n + 1 : ℝ) ^ γ : ℝ) : ℂ) * Complex.diskTaylorCoeff f n := by
  have hfac := (diskFractionalDeriv_hasFPowerSeriesOnBall hf γ).factorial_smul (1 : ℂ) n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hfac
  rw [Complex.diskTaylorCoeff_def, ← hfac, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Semigroup property of `Complex.diskFractionalDeriv`: composing orders `γ₁` and `γ₂` gives
order `γ₁ + γ₂`. -/
lemma diskFractionalDeriv_comp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (γ₁ γ₂ : ℝ) (z : ℂ) :
    Complex.diskFractionalDeriv γ₁ (Complex.diskFractionalDeriv γ₂ f) z =
      Complex.diskFractionalDeriv (γ₁ + γ₂) f z := by
  simp only [Complex.diskFractionalDeriv_def]
  refine tsum_congr fun n ↦ ?_
  rw [diskTaylorCoeff_diskFractionalDeriv hf γ₂ n, ← mul_assoc]
  congr 2
  rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_add_one_pos n)]

/-- The order-`0` radial fractional derivative coincides with `f` on the open unit disc. -/
lemma diskFractionalDeriv_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.diskFractionalDeriv 0 f z = f z := by
  have ht := Complex.taylorSeries_eq_on_ball' hz hf
  simpa only [Complex.diskFractionalDeriv_def, Complex.diskTaylorCoeff_def, Real.rpow_zero,
    Complex.ofReal_one, one_mul, div_eq_inv_mul, sub_zero] using ht

private lemma iteratedDeriv_id_mul_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z : ℂ ↦ z * g z) 0 =
      ((n + 1 : ℕ) : ℂ) * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_one, one_mul]
    have hdg := (hg 0 (Metric.mem_ball_self zero_lt_one)).differentiableAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hmul := (hasDerivAt_id (0 : ℂ)).fun_mul hdg.hasDerivAt
    simpa [mul_comm] using hmul.deriv
  | succ n ih =>
    have hderiv_eq : deriv (fun z : ℂ ↦ z * g z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z + z * deriv g z := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
      have hdg := (hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      have hmul := (hasDerivAt_id z).fun_mul hdg.hasDerivAt
      simpa [add_comm] using hmul.deriv
    have hcd_g : ContDiffAt ℂ (n + 1) g 0 :=
      ((hg.analyticOnNhd isOpen_ball) 0 (Metric.mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    have hcd_z : ContDiffAt ℂ (n + 1) (fun z : ℂ ↦ z * deriv g z) 0 :=
      contDiffAt_id.mul ((((hg.deriv isOpen_ball).analyticOnNhd isOpen_ball) 0
        (Metric.mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq (n + 1),
      iteratedDeriv_fun_add hcd_g hcd_z, ih (hg.deriv isOpen_ball), ← iteratedDeriv_succ']
    push_cast; ring

/-- The order-`1` radial fractional derivative satisfies `D^1 g z = z * g' z + g z` on the open
unit disc. -/
lemma diskFractionalDeriv_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.diskFractionalDeriv 1 g z = z * deriv g z + g z := by
  let h : ℂ → ℂ := fun w ↦ w * deriv g w + g w
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_id.fun_mul (hg.deriv isOpen_ball)).fun_add hg
  have hcoeff : ∀ n : ℕ, Complex.diskTaylorCoeff h n =
      (((n + 1 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) * Complex.diskTaylorCoeff g n := fun n ↦ by
    rw [Real.rpow_one, Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def]
    have hcd1 : ContDiffAt ℂ n (fun w : ℂ ↦ w * deriv g w) 0 :=
      contDiffAt_id.mul ((((hg.deriv isOpen_ball).analyticOnNhd isOpen_ball) 0
        (Metric.mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
    have hcd2 : ContDiffAt ℂ n g 0 :=
      ((hg.analyticOnNhd isOpen_ball) 0 (Metric.mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    rw [show iteratedDeriv n h 0 = iteratedDeriv n (fun w ↦ w * deriv g w) 0 +
        iteratedDeriv n g 0 from iteratedDeriv_fun_add hcd1 hcd2]
    cases n with
    | zero => simp [iteratedDeriv_zero]
    | succ k =>
      rw [iteratedDeriv_id_mul_zero (hg.deriv isOpen_ball) k, ← iteratedDeriv_succ']
      push_cast; ring
  change Complex.diskFractionalDeriv 1 g z = h z
  rw [← Complex.taylorSeries_eq_on_ball' hz hh_diff]
  simp only [Complex.diskFractionalDeriv_def, sub_zero]
  refine tsum_congr fun n ↦ ?_
  rw [← hcoeff n, Complex.diskTaylorCoeff_def, div_eq_inv_mul]

/-- Recovery of `g` from `deriv g` via the order-`(-1)` fractional derivative:
`g z = g 0 + z * D^{-1}(g') z` on the open unit disc. -/
lemma eq_add_mul_diskFractionalDeriv_neg_one_deriv {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    g z = g 0 + z * Complex.diskFractionalDeriv (-1) (deriv g) z := by
  have hsum_d : HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff g (n + 1) * z ^ (n + 1))
      (z * Complex.diskFractionalDeriv (-1) (deriv g) z) := by
    have hfps := diskFractionalDeriv_hasFPowerSeriesOnBall (hg.deriv isOpen_ball) (-1)
    have hball : z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
      exact mem_ball_zero_iff.mp hz
    have hhs := (hfps.hasSum hball).mul_left z
    rw [zero_add] at hhs
    refine hhs.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.diskTaylorCoeff_def,
      Complex.diskTaylorCoeff_def, ← iteratedDeriv_succ', Nat.factorial_succ, Real.rpow_neg_one,
      Complex.ofReal_inv]
    have hne1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hne2 : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    push_cast; rw [pow_succ']; field_simp [hne1, hne2]
  have hsum_g : HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff g n * z ^ n) (g z) := by
    have h := Complex.hasSum_taylorSeries_on_ball hg hz
    refine h.congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, sub_zero, Complex.diskTaylorCoeff_def, div_eq_inv_mul]; ring
  have h0 : HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff g n * z ^ n)
      (g 0 + z * Complex.diskFractionalDeriv (-1) (deriv g) z) := by
    have h0' : Complex.diskTaylorCoeff g 0 * z ^ 0 = g 0 := by
      simp [Complex.diskTaylorCoeff_def, iteratedDeriv_zero]
    refine (hasSum_nat_add_iff' 1 (f := fun n ↦ Complex.diskTaylorCoeff g n * z ^ n)).mp ?_
    simpa [Finset.sum_range_one, h0'] using hsum_d
  exact hsum_g.unique h0

private lemma exp_neg_image_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
    fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by
      rw [neg_neg, Real.exp_log hu0]⟩⟩

/-- Gamma-integral evaluation of `∫ u in (0, 1), (log u⁻¹)^(δ - 1) * u^n` for `δ > 0`. -/
lemma integral_Ioo_log_inv_rpow_mul_pow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (Real.log u⁻¹) ^ (δ - 1) * u ^ n =
      ((n + 1 : ℝ) ^ (-δ)) * Real.Gamma δ := by
  have hinj : Set.InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) (Set.Ioi 0) t := fun t _ ↦ by
    simpa using (hasDerivAt_id t).neg.exp.hasDerivWithinAt
  rw [← exp_neg_image_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      |-Real.exp (-t)| • ((Real.log (Real.exp (-t))⁻¹) ^ (δ - 1) * (Real.exp (-t)) ^ n) =
        t ^ (δ - 1) * Real.exp (-((n + 1 : ℝ) * t)) := fun t _ ↦ by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_neg, neg_neg,
      Real.log_exp, ← Real.exp_nat_mul]
    calc
      Real.exp (-t) * (t ^ (δ - 1) * Real.exp ((n : ℝ) * -t))
          = t ^ (δ - 1) * (Real.exp (-t) * Real.exp ((n : ℝ) * -t)) := by ring
      _ = t ^ (δ - 1) * Real.exp (-((n + 1 : ℝ) * t)) := by
            rw [← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := δ - 1) (b := (n + 1 : ℝ))
    one_pos (by linarith) (by positivity)
  simpa only [Real.rpow_one, sub_add_cancel, div_one, one_div, inv_one, mul_one, neg_mul] using hgam

/-- Integrability of `u ↦ (log u⁻¹)^(δ - 1) * u^n` on `(0, 1)` for `δ > 0`. -/
lemma integrableOn_Ioo_log_inv_rpow_mul_pow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (Real.log u⁻¹) ^ (δ - 1) * u ^ n) (Set.Ioo (0 : ℝ) 1) volume := by
  have hinj : Set.InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) (Set.Ioi 0) t := fun t _ ↦ by
    simpa using (hasDerivAt_id t).neg.exp.hasDerivWithinAt
  rw [← exp_neg_image_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine (Real.GammaIntegral_convergent hδ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Real.continuous_exp.comp continuous_neg).neg.abs.continuousOn.smul ?_
    refine ContinuousOn.mul ?_ ((Real.continuous_exp.comp continuous_neg).continuousOn.pow n)
    refine ContinuousOn.rpow_const (ContinuousOn.log
      ((Real.continuous_exp.comp continuous_neg).continuousOn.inv₀
        fun t _ ↦ (Real.exp_pos _).ne') fun t _ ↦ ?_) fun t ht ↦ Or.inl ?_
    · exact inv_ne_zero (Real.exp_pos _).ne'
    · rw [← Real.exp_neg, neg_neg, Real.log_exp]; exact (Set.mem_Ioi.mp ht).ne'
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hpow_le : (Real.exp (-t)) ^ n ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    have ht_nonneg : 0 ≤ t ^ (δ - 1) := Real.rpow_nonneg ht.le _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg ht_nonneg (pow_nonneg (Real.exp_pos _).le n)))]
    nlinarith [mul_nonneg (Real.exp_pos (-t)).le ht_nonneg]

/-- Gamma-kernel radial integral representation for negative-order radial fractional derivatives:
for `δ > 0`, `D^{-δ} h z = Γ(δ)⁻¹ * ∫_0^1 (log u⁻¹)^(δ - 1) h(u z) du`. -/
lemma diskFractionalDeriv_neg_eq_integral {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.diskFractionalDeriv (-δ) h z =
      ((Real.Gamma δ)⁻¹ : ℂ) *
        ∫ u in Set.Ioo (0 : ℝ) 1, ((Real.log u⁻¹) ^ (δ - 1) : ℝ) • h ((u : ℂ) * z) := by
  have hgam_pos : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
  have hgam_ne : (Real.Gamma δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgam_pos.ne'
  let F : ℕ → ℝ → ℂ := fun n u ↦
    ((Real.log u⁻¹) ^ (δ - 1) * u ^ n : ℝ) • (Complex.diskTaylorCoeff h n * z ^ n)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
    (integrableOn_Ioo_log_inv_rpow_mul_pow hδ n).smul_const _
  have hF_norm : ∀ n : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, ‖F n u‖ =
      ((n + 1 : ℝ) ^ (-δ) * Real.Gamma δ) * (‖Complex.diskTaylorCoeff h n‖ * ‖z‖ ^ n) := fun n ↦ by
    have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖F n u‖ =
        ((Real.log u⁻¹) ^ (δ - 1) * u ^ n) * (‖Complex.diskTaylorCoeff h n‖ * ‖z‖ ^ n) := by
      intro u hu
      have hlog : 0 ≤ Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu.1).mpr hu.2.le)
      simp only [F, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hlog _)
        (pow_nonneg hu.1.le n)), norm_mul, norm_pow]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
      integral_Ioo_log_inv_rpow_mul_pow hδ n]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F n u‖) := by
    simp_rw [hF_norm]
    let r₁ : ℝ := (1 + ‖z‖) / 2
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hr₁0 : 0 < r₁ := by simp only [r₁]; linarith [norm_nonneg z]
    obtain ⟨M, hM, hMbd⟩ := norm_diskTaylorCoeff_le hh hr₁0 (by simp only [r₁]; linarith)
    have hmaj : Summable (fun n : ℕ ↦ (Real.Gamma δ * M) *
        (((n + 1 : ℝ) ^ (-δ)) * (‖z‖ / r₁) ^ n)) :=
      (summable_nat_add_one_rpow_mul_pow (-δ) (div_nonneg (norm_nonneg z) hr₁0.le)
        ((div_lt_one hr₁0).mpr (by simp only [r₁]; linarith))).mul_left (Real.Gamma δ * M)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
    rw [div_pow]
    calc
      ((n + 1 : ℝ) ^ (-δ) * Real.Gamma δ) * (‖Complex.diskTaylorCoeff h n‖ * ‖z‖ ^ n)
          ≤ ((n + 1 : ℝ) ^ (-δ) * Real.Gamma δ) * ((M / r₁ ^ n) * ‖z‖ ^ n) := by
            gcongr; exact hMbd n
      _ = (Real.Gamma δ * M) * (((n + 1 : ℝ) ^ (-δ)) * (‖z‖ ^ n / r₁ ^ n)) := by ring
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n u) = ((Real.log u⁻¹) ^ (δ - 1) : ℝ) • h ((u : ℂ) * z) := fun u hu ↦ by
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz, hu.1, hu.2]
    rw [← Complex.taylorSeries_eq_on_ball' huz hh, ← tsum_const_smul'' ((Real.log u⁻¹) ^ (δ - 1))]
    refine tsum_congr fun n ↦ ?_
    simp only [F, Complex.diskTaylorCoeff_def, Complex.real_smul, sub_zero, div_eq_inv_mul,
      mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint] at htsum
  rw [← htsum, ← tsum_mul_left]
  simp only [Complex.diskFractionalDeriv_def]
  refine tsum_congr fun n ↦ ?_
  have hint_n : ∫ u in Set.Ioo (0 : ℝ) 1, F n u =
      ((((n + 1 : ℝ) ^ (-δ) * Real.Gamma δ : ℝ) : ℂ)) * (Complex.diskTaylorCoeff h n * z ^ n) := by
    simp only [F]
    rw [integral_smul_const, integral_Ioo_log_inv_rpow_mul_pow hδ n, Complex.real_smul]
  rw [hint_n, Complex.ofReal_mul, ← mul_assoc, ← mul_assoc]
  congr 1; field_simp [hgam_ne]

/-! ### 2. Stirling Identities Relating `diskFractionalDeriv m` and `iteratedDeriv m` -/

private lemma diskFractionalDeriv_one_pow_mul_iteratedDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.diskFractionalDeriv 1 (fun w ↦ w ^ k * iteratedDeriv k f w) z =
      ((k + 1 : ℕ) : ℂ) * (z ^ k * iteratedDeriv k f z) +
        z ^ (k + 1) * iteratedDeriv (k + 1) f z := by
  have hdiff_k := differentiableOn_iteratedDeriv hf k
  rw [diskFractionalDeriv_one (differentiableOn_pow_mul_iteratedDeriv hf k) hz]
  have hda := (hdiff_k z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  rw [((hasDerivAt_pow k z).fun_mul hda.hasDerivAt).deriv]
  change z * (↑k * z ^ (k - 1) * iteratedDeriv k f z + z ^ k * deriv (iteratedDeriv k f) z) +
      z ^ k * iteratedDeriv k f z = _
  rw [← iteratedDeriv_succ]
  cases k with
  | zero => simp; ring
  | succ m =>
    have hpow : z * z ^ m = z ^ (m + 1) := (pow_succ' z m).symm
    have hpow2 : z * z ^ (m + 1) = z ^ (m + 2) := (pow_succ' z (m + 1)).symm
    push_cast
    linear_combination (m + 1 : ℂ) * iteratedDeriv (m + 1) f z * hpow +
      iteratedDeriv (m + 2) f z * hpow2

/-- Every integer-order radial fractional derivative `D^m f` is a universal linear combination of
`z ^ k * iteratedDeriv k f z` for `0 ≤ k ≤ m`. -/
lemma exists_diskFractionalDeriv_nat_eq_sum (m : ℕ) :
    ∃ a : ℕ → ℂ, ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.diskFractionalDeriv (m : ℝ) f z =
          ∑ k ∈ Finset.range (m + 1), a k * (z ^ k * iteratedDeriv k f z) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, fun {f} hf z hz ↦ ?_⟩
    simpa [iteratedDeriv_zero] using diskFractionalDeriv_zero hf hz
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun k ↦ (if k ≤ m then a k * ((k + 1 : ℕ) : ℂ) else 0) +
        (if 1 ≤ k ∧ k ≤ m + 1 then a (k - 1) else 0), fun {f} hf z hz ↦ ?_⟩
    rw [show Complex.diskFractionalDeriv ((m + 1 : ℕ) : ℝ) f z =
        Complex.diskFractionalDeriv 1 (Complex.diskFractionalDeriv (m : ℝ) f) z by
      rw [diskFractionalDeriv_comp hf 1 (m : ℝ) z, Nat.cast_add, Nat.cast_one, add_comm]]
    let g : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (m + 1), a k * (w ^ k * iteratedDeriv k f w)
    have heq_on : Set.EqOn (Complex.diskFractionalDeriv (m : ℝ) f) g (Metric.ball (0 : ℂ) 1) :=
      fun w hw ↦ ha hf w hw
    have hderiv_eq : deriv (Complex.diskFractionalDeriv (m : ℝ) f) z = deriv g z :=
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq_on⟩).deriv_eq
    rw [diskFractionalDeriv_one (diskFractionalDeriv_differentiableOn hf _) hz, hderiv_eq,
      heq_on hz]
    have hdg : deriv g z = ∑ k ∈ Finset.range (m + 1),
        a k * deriv (fun w : ℂ ↦ w ^ k * iteratedDeriv k f w) z := by
      change deriv (fun w ↦ ∑ k ∈ Finset.range (m + 1), a k * (w ^ k * iteratedDeriv k f w)) z = _
      have hda : ∀ k ∈ Finset.range (m + 1),
          DifferentiableAt ℂ (fun w : ℂ ↦ a k * (w ^ k * iteratedDeriv k f w)) z := fun k _ ↦
        (((differentiableOn_const _).fun_mul (differentiableOn_pow_mul_iteratedDeriv hf k)) z hz)
          |>.differentiableAt (isOpen_ball.mem_nhds hz)
      rw [deriv_fun_sum hda]
      refine Finset.sum_congr rfl fun k _ ↦ deriv_const_mul _
        (((differentiableOn_pow_mul_iteratedDeriv hf k) z hz).differentiableAt
          (isOpen_ball.mem_nhds hz))
    rw [hdg]; dsimp only [g]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        z * (a k * deriv (fun w : ℂ ↦ w ^ k * iteratedDeriv k f w) z) +
          a k * (z ^ k * iteratedDeriv k f z) =
        a k * ((k + 1 : ℕ) : ℂ) * (z ^ k * iteratedDeriv k f z) +
          a k * (z ^ (k + 1) * iteratedDeriv (k + 1) f z) := fun k _ ↦ by
      have h1 := diskFractionalDeriv_one_pow_mul_iteratedDeriv hf k hz
      rw [diskFractionalDeriv_one (differentiableOn_pow_mul_iteratedDeriv hf k) hz] at h1
      linear_combination a k * h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (m + 1), a k * ((k + 1 : ℕ) : ℂ) * (z ^ k * iteratedDeriv k f z) =
        ∑ k ∈ Finset.range (m + 2),
          (if k ≤ m then a k * ((k + 1 : ℕ) : ℂ) else 0) * (z ^ k * iteratedDeriv k f z) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]
    have h2 : ∑ k ∈ Finset.range (m + 1), a k * (z ^ (k + 1) * iteratedDeriv (k + 1) f z) =
        ∑ k ∈ Finset.range (m + 2),
          (if 1 ≤ k ∧ k ≤ m + 1 then a (k - 1) else 0) * (z ^ k * iteratedDeriv k f z) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0 ∧ 0 ≤ m + 1) by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [show 1 ≤ k + 1 ∧ k + 1 ≤ m + 1 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conversely, `z ^ m * iteratedDeriv m f z` is a universal linear combination of
`D^k f z` for `0 ≤ k ≤ m`. -/
lemma exists_pow_mul_iteratedDeriv_eq_sum (m : ℕ) :
    ∃ b : ℕ → ℂ, ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        z ^ m * iteratedDeriv m f z =
          ∑ k ∈ Finset.range (m + 1), b k * Complex.diskFractionalDeriv (k : ℝ) f z := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, fun {f} hf z hz ↦ ?_⟩
    simpa [iteratedDeriv_zero] using (diskFractionalDeriv_zero hf hz).symm
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨fun k ↦ (if 1 ≤ k ∧ k ≤ m + 1 then b (k - 1) else 0) -
        (if k ≤ m then ((m + 1 : ℕ) : ℂ) * b k else 0), fun {f} hf z hz ↦ ?_⟩
    have hsolve : z ^ (m + 1) * iteratedDeriv (m + 1) f z =
        Complex.diskFractionalDeriv 1 (fun w ↦ w ^ m * iteratedDeriv m f w) z -
          ((m + 1 : ℕ) : ℂ) * (z ^ m * iteratedDeriv m f z) := by
      linear_combination -(diskFractionalDeriv_one_pow_mul_iteratedDeriv hf m hz)
    rw [hsolve]
    let g : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (m + 1),
      b k * Complex.diskFractionalDeriv (k : ℝ) f w
    have heq_on : Set.EqOn (fun w ↦ w ^ m * iteratedDeriv m f w) g (Metric.ball (0 : ℂ) 1) :=
      fun w hw ↦ hb hf w hw
    have hderiv_eq : deriv (fun w ↦ w ^ m * iteratedDeriv m f w) z = deriv g z :=
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq_on⟩).deriv_eq
    have hD1_eq : Complex.diskFractionalDeriv 1 (fun w ↦ w ^ m * iteratedDeriv m f w) z =
        ∑ k ∈ Finset.range (m + 1), b k * Complex.diskFractionalDeriv ((k + 1 : ℕ) : ℝ) f z := by
      rw [diskFractionalDeriv_one (differentiableOn_pow_mul_iteratedDeriv hf m) hz, hderiv_eq]
      have hgz : z ^ m * iteratedDeriv m f z = g z := heq_on hz
      rw [hgz]
      have hdg : deriv g z = ∑ k ∈ Finset.range (m + 1),
          b k * deriv (Complex.diskFractionalDeriv (k : ℝ) f) z := by
        change deriv (fun w ↦ ∑ k ∈ Finset.range (m + 1),
          b k * Complex.diskFractionalDeriv (k : ℝ) f w) z = _
        have hda : ∀ k ∈ Finset.range (m + 1),
            DifferentiableAt ℂ (fun w ↦ b k * Complex.diskFractionalDeriv (k : ℝ) f w) z :=
          fun k _ ↦ (((differentiableOn_const _).fun_mul
            (diskFractionalDeriv_differentiableOn hf _)) z hz).differentiableAt
            (isOpen_ball.mem_nhds hz)
        rw [deriv_fun_sum hda]
        refine Finset.sum_congr rfl fun k _ ↦ deriv_const_mul _
          (((diskFractionalDeriv_differentiableOn hf _) z hz).differentiableAt
            (isOpen_ball.mem_nhds hz))
      rw [hdg]; dsimp only [g]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Complex.diskFractionalDeriv ((k + 1 : ℕ) : ℝ) f z =
          Complex.diskFractionalDeriv 1 (Complex.diskFractionalDeriv (k : ℝ) f) z by
            rw [diskFractionalDeriv_comp hf 1 (k : ℝ) z, Nat.cast_add, Nat.cast_one, add_comm],
        diskFractionalDeriv_one (diskFractionalDeriv_differentiableOn hf _) hz]
      ring
    rw [hD1_eq, hb hf z hz, Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range (m + 1), b k * Complex.diskFractionalDeriv ((k + 1 : ℕ) : ℝ) f z =
        ∑ k ∈ Finset.range (m + 2),
          (if 1 ≤ k ∧ k ≤ m + 1 then b (k - 1) else 0) *
            Complex.diskFractionalDeriv (k : ℝ) f z := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0 ∧ 0 ≤ m + 1) by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [show 1 ≤ k + 1 ∧ k + 1 ≤ m + 1 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel]
    have h2 : ∑ k ∈ Finset.range (m + 1),
        ((m + 1 : ℕ) : ℂ) * (b k * Complex.diskFractionalDeriv (k : ℝ) f z) =
        ∑ k ∈ Finset.range (m + 2),
          (if k ≤ m then ((m + 1 : ℕ) : ℂ) * b k else 0) *
            Complex.diskFractionalDeriv (k : ℝ) f z := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte, mul_assoc]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Elementary `ENNReal` Inequalities, Discrete Hardy, and Dyadic Series Estimates -/

/-- Quasi-triangle `rpow` bound `(x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p)` in `ℝ≥0∞`. -/
lemma ennreal_add_rpow_le {p : ℝ} (hp : 0 < p) (x y : ℝ≥0∞) :
    (x + y) ^ p ≤ ENNReal.ofReal (2 ^ p) * (x ^ p + y ^ p) := by
  rw [← show (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos zero_lt_two]]
  rcases le_total x y with hxy | hyx
  · calc (x + y) ^ p ≤ (y + y) ^ p := ENNReal.rpow_le_rpow (add_le_add_left hxy y) hp.le
      _ = 2 ^ p * y ^ p := by rw [← two_mul, ENNReal.mul_rpow_of_nonneg 2 y hp.le]
      _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_right le_add_self _
  · calc (x + y) ^ p ≤ (x + x) ^ p := ENNReal.rpow_le_rpow (add_le_add_right hyx x) hp.le
      _ = 2 ^ p * x ^ p := by rw [← two_mul, ENNReal.mul_rpow_of_nonneg 2 x hp.le]
      _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_right le_self_add _

private lemma ennreal_add_rpow_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ≥0∞) :
    (x + y) ^ p ≤ x ^ p + y ^ p := by
  by_cases hx : x = ⊤; · subst hx; simp [ENNReal.top_rpow_of_pos hp0]
  by_cases hy : y = ⊤; · subst hy; simp [ENNReal.top_rpow_of_pos hp0]
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_add_le_add_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp0.le hp1)

private lemma ennreal_sum_rpow_le_of_le_one {ι : Type*} (s : Finset ι) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ennreal_add_rpow_le_of_le_one hp0 hp1 _ _).trans (add_le_add_right ih _)

/-- For `p > 0`, `x ↦ x ^ p` is an order isomorphism of `ℝ≥0∞`. -/
lemma ennreal_rpow_orderIso {p : ℝ} (hp : 0 < p) :
    ∃ iso : ℝ≥0∞ ≃o ℝ≥0∞, ∀ x, iso x = x ^ p := by
  refine ⟨⟨⟨fun t ↦ t ^ p, fun t ↦ t ^ p⁻¹, fun t ↦ ?_, fun t ↦ ?_⟩, fun {a b} ↦ ?_⟩,
    fun _ ↦ rfl⟩
  · dsimp only; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  · dsimp only; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  · exact ⟨fun h ↦ by
      have h' := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp.le)
      simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne'] using h',
      fun h ↦ ENNReal.rpow_le_rpow h hp.le⟩

/-- Splitting an `ENNReal` series at index `k`: `∑ i < k, f i + ∑' i, f (i + k) = ∑' i, f i`. -/
lemma ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + ∑' i : ℕ, f (i + k) = ∑' i : ℕ, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun i ↦ by rw [Nat.add_assoc, Nat.add_comm 1 k]

private lemma ennreal_tsum_rpow_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) ^ p ≤ ∑' k : ℕ, (f k) ^ p := by
  obtain ⟨iso, hiso⟩ := ennreal_rpow_orderIso hp0
  rw [tsum_eq_iSup_sum, ← hiso, OrderIso.map_iSup]
  refine iSup_le fun s ↦ by
    rw [hiso]
    exact (ennreal_sum_rpow_le_of_le_one s hp0 hp1 f).trans (sum_le_tsum s)

private lemma ennreal_finset_holder_rpow {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 < p)
    (a b : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i * b i) ^ p ≤
      (∑ i ∈ s, (a i) ^ (p / (p - 1))) ^ (p - 1) * (∑ i ∈ s, (b i) ^ p) := by
  have hconj : Real.HolderConjugate (p / (p - 1)) p := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div (by linarith)]; linarith, by
      have hp0 : p ≠ 0 := by linarith
      have hp1 : p - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]; ring⟩
  have hpow := ENNReal.rpow_le_rpow (ENNReal.inner_le_Lp_mul_Lq s a b hconj) (by linarith : 0 ≤ p)
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / (p / (p - 1)) * p = p - 1 by field_simp [hp0, hp1],
    show 1 / p * p = 1 by field_simp [hp0], ENNReal.rpow_one] at hpow
  exact hpow

private lemma ennreal_tsum_holder_rpow {p : ℝ} (hp : 1 < p) (a b : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, a k * b k) ^ p ≤
      (∑' k : ℕ, (a k) ^ (p / (p - 1))) ^ (p - 1) * (∑' k : ℕ, (b k) ^ p) := by
  obtain ⟨iso, hiso⟩ := ennreal_rpow_orderIso (by linarith : 0 < p)
  rw [tsum_eq_iSup_sum, ← hiso, OrderIso.map_iSup]
  refine iSup_le fun s ↦ ?_
  rw [hiso]
  exact (ennreal_finset_holder_rpow s hp a b).trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (by linarith)) (sum_le_tsum s))

private lemma geom_sum_two_pow_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (((2 : ℝ) ^ k) ^ c) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-c))⁻¹ * ((2 : ℝ) ^ n) ^ c) := by
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have hreal : ∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ k) ^ c ≤
      (1 - r)⁻¹ * ((2 : ℝ) ^ n) ^ c := by
    have hrew : ∀ k ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ k) ^ c = ((2 : ℝ) ^ n) ^ c * r ^ (n - k) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      rw [← Real.rpow_add zero_lt_two, Nat.cast_sub hkn]; congr 1; ring
    have href : ∑ k ∈ Finset.range (n + 1), r ^ (n - k) = ∑ i ∈ Finset.range (n + 1), r ^ i :=
      Finset.sum_range_reflect (fun i ↦ r ^ i) (n + 1)
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, href, geom_sum_eq hr1.ne, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) * (1 - r)⁻¹ by
      rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
      (by linarith [pow_nonneg (by positivity : 0 ≤ r) (n + 1)])
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Closed-form geometric sum for dyadic tails `∑' j, (2⁻¹ ^ (j + k)) ^ c` in `ℝ≥0∞`. -/
lemma tsum_two_inv_pow_ge {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ c) =
      ENNReal.ofReal ((1 - (2 : ℝ)⁻¹ ^ c)⁻¹ * ((2 : ℝ)⁻¹ ^ k) ^ c) := by
  let q : ℝ := (2 : ℝ)⁻¹ ^ c
  have hq1 : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hc
  have hterm : ∀ j : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ c) =
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ c) * ENNReal.ofReal (q ^ j) := fun j ↦ by
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_comm]
    congr 2
    rw [← Real.rpow_natCast (2 : ℝ)⁻¹, ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) c,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (summable_geometric_of_lt_one (by positivity) hq1),
    tsum_geometric_of_lt_one (by positivity) hq1, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma tsum_dyadic_prefix_swap {c : ℝ} (hc : 0 < c) (y : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) * ∑ k ∈ Finset.range (j + 1), y k =
      ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ c)⁻¹ *
        ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ c) * y k := by
  let g : ℕ → ℕ → ℝ≥0∞ := fun j k ↦
    if k ≤ j then ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) * y k else 0
  have hlhs : ∀ j : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) * ∑ k ∈ Finset.range (j + 1), y k =
      ∑' k : ℕ, g j k := fun j ↦ by
    rw [Finset.mul_sum, tsum_eq_sum (s := Finset.range (j + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [g, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    · intro k hk; simp only [g, Finset.mem_range, Nat.lt_succ_iff] at hk ⊢; simp [hk]
  simp_rw [hlhs]
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← ennreal_sum_add_tsum_nat_add (fun j ↦ g j k) k,
    Finset.sum_eq_zero fun j hj ↦ by
      simp [g, show ¬ k ≤ j by have := Finset.mem_range.mp hj; omega],
    zero_add]
  have hge : ∀ j : ℕ, g (j + k) k =
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + k)) ^ c) * y k := fun j ↦ by simp [g]
  simp_rw [hge, ENNReal.tsum_mul_right, tsum_two_inv_pow_ge hc k]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_le_one (by positivity) (by norm_num) hc.le))), mul_assoc]

/-- Discrete Hardy inequality on dyadic partial sums for arbitrary `s, c, d > 0`. -/
lemma discrete_hardy_dyadic_le {s c d : ℝ} (hs : 0 < s) (hc : 0 < c) (_hd : 0 < d) :
    ∃ C > (0 : ℝ), ∀ x : ℕ → ℝ≥0∞,
      (∑' j : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) *
        (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ d) * x k) ^ s) ≤
      ENNReal.ofReal C *
        ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (c + d * s)) * (x k) ^ s := by
  by_cases hs1 : s ≤ 1
  · refine ⟨(1 - (2 : ℝ)⁻¹ ^ c)⁻¹, inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one (by positivity) (by norm_num) hc)), fun x ↦ ?_⟩
    have hstep : ∀ j : ℕ,
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) *
          (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ d) * x k) ^ s ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) * ∑ k ∈ Finset.range (j + 1),
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d * s)) * (x k) ^ s := fun j ↦
      mul_le_mul_right ((ennreal_sum_rpow_le_of_le_one _ hs hs1 _).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
            ← Real.rpow_mul (by positivity)])) _
    refine (tsum_le_tsum hstep).trans_eq ?_
    rw [tsum_dyadic_prefix_swap hc]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity)]
  · push Not at hs1
    let ε : ℝ := c / (2 * s)
    have hε0 : 0 < ε := by positivity
    have hεs : ε * s = c / 2 := by simp only [ε]; field_simp [hs.ne']
    let C₁ : ℝ := (1 - (2 : ℝ) ^ (-(ε * (s / (s - 1)))))⁻¹ ^ (s - 1)
    let C₂ : ℝ := (1 - (2 : ℝ)⁻¹ ^ (c / 2))⁻¹
    have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr
        (mul_pos hε0 (div_pos hs (by linarith))))))) _
    have hC₂ : 0 < C₂ := inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith)))
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun x ↦ ?_⟩
    have hstep : ∀ j : ℕ,
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) *
          (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ d) * x k) ^ s ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (c / 2)) *
          ∑ k ∈ Finset.range (j + 1),
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d * s + c / 2)) * (x k) ^ s) := fun j ↦ by
      let a : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ ε)
      let b : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d + ε)) * x k
      have hab : ∀ k ∈ Finset.range (j + 1),
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ d) * x k = a k * b k := fun k _ ↦ by
        simp only [a, b, ← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [inv_pow, Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_add (by positivity)]
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) ε).ne']
      have hhold : (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ d) * x k) ^ s ≤
          ENNReal.ofReal C₁ * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (c / 2)) *
            ∑ k ∈ Finset.range (j + 1),
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d * s + c / 2)) * (x k) ^ s := by
        rw [Finset.sum_congr rfl hab]
        refine (ennreal_finset_holder_rpow (Finset.range (j + 1)) hs1 a b).trans ?_
        have hgeom : (∑ k ∈ Finset.range (j + 1), (a k) ^ (s / (s - 1))) ^ (s - 1) ≤
            ENNReal.ofReal C₁ * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (c / 2)) := by
          have ha_eq : ∀ k : ℕ, (a k) ^ (s / (s - 1)) =
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (ε * (s / (s - 1)))) := fun k ↦ by
            simp only [a]
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hs.le (by linarith)),
              ← Real.rpow_mul (by positivity)]
          simp_rw [ha_eq]
          have h1_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(ε * (s / (s - 1)))))⁻¹ :=
            inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (neg_nonpos.mpr (mul_nonneg hε0.le (div_nonneg hs.le (by linarith))))))
          refine (ENNReal.rpow_le_rpow (geom_sum_two_pow_le
            (mul_pos hε0 (div_pos hs (by linarith))) j) (by linarith)).trans_eq ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h1_nn (by positivity)) (by linarith),
            Real.mul_rpow h1_nn (by positivity), ← Real.rpow_mul (by positivity),
            ENNReal.ofReal_mul (Real.rpow_nonneg h1_nn _)]
          congr 2; rw [mul_assoc, div_mul_cancel₀ _ (by linarith : s - 1 ≠ 0), hεs]
        have hb_eq : ∀ k : ℕ, (b k) ^ s =
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d * s + c / 2)) * (x k) ^ s := fun k ↦ by
          simp only [b]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
            ← Real.rpow_mul (by positivity), add_mul, hεs]
        simp_rw [hb_eq]
        exact mul_le_mul_left hgeom _
      refine (mul_le_mul_right hhold _).trans_eq ?_
      have hcancel : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) *
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ (c / 2)) =
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (c / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hc2 : ((2 : ℝ) ^ j) ^ c = ((2 : ℝ) ^ j) ^ (c / 2) * ((2 : ℝ) ^ j) ^ (c / 2) := by
          rw [← Real.rpow_add (by positivity), add_halves]
        rw [inv_pow, Real.inv_rpow (by positivity), Real.inv_rpow (by positivity), hc2]
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ j) ^ (c / 2) := by positivity
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      calc
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) *
            (ENNReal.ofReal C₁ * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (c / 2)) *
              ∑ k ∈ Finset.range (j + 1),
                ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d * s + c / 2)) * x k ^ s)
            = ENNReal.ofReal C₁ * ((ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ c) *
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (c / 2))) *
                  ∑ k ∈ Finset.range (j + 1),
                    ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d * s + c / 2)) * x k ^ s) := by ring
        _ = _ := by rw [hcancel]
    refine (tsum_le_tsum hstep).trans_eq ?_
    rw [ENNReal.tsum_mul_left, tsum_dyadic_prefix_swap (by linarith : 0 < c / 2),
      ← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 3; ring

/-- Unified `L^p` bound for a weighted dyadic series `∑' k, (Cδ * 2^{-kδ}) * X k θ` whose terms
satisfy `∫⁻ θ, (X k θ)^p ≤ CX * A (min (j+1) (k+3))`. -/
lemma lintegral_dyadic_series_rpow_le {p a δ Cδ CX : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hδ : 0 < δ) (hCδ : 0 < Cδ) (hCX : 0 < CX) :
    let η : ℝ := if p ≤ 1 then 0 else a / 2
    ∃ K > (0 : ℝ), ∀ (j : ℕ) (A : ℕ → ℝ≥0∞) (X : ℕ → ℝ → ℝ≥0∞),
      Monotone A → (∀ k, Measurable (X k)) →
      (∀ k, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (X k θ) ^ p ≤
        ENNReal.ofReal CX * A (min (j + 1) (k + 3))) →
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X k θ) ^ p ≤
        ENNReal.ofReal K * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
          ∑ k ∈ Finset.range (j + 1),
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3) := by
  intro η
  by_cases hp1 : p ≤ 1
  · have hη0 : η = 0 := by simp only [η, hp1, ↓reduceIte]
    let Ctail : ℝ := (1 - (2 : ℝ)⁻¹ ^ (δ * p))⁻¹
    have hCtail : 0 < Ctail :=
      inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) (mul_pos hδ hp)))
    refine ⟨Cδ ^ p * CX * (1 + Ctail), by positivity, fun j A X hA hXm hXint ↦ ?_⟩
    have hpt : ∀ θ : ℝ, (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X k θ) ^ p ≤
        ∑' k : ℕ, ENNReal.ofReal (Cδ ^ p * ((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * (X k θ) ^ p := fun θ ↦
      (ennreal_tsum_rpow_le_of_le_one hp hp1 _).trans_eq (tsum_congr fun k ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          Real.mul_rpow hCδ.le (by positivity), ← Real.rpow_mul (by positivity)])
    have hstep1 : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X k θ) ^ p ≤
        ENNReal.ofReal (Cδ ^ p * CX) *
          ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * A (min (j + 1) (k + 3)) := by
      calc
        _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ∑' k : ℕ, ENNReal.ofReal (Cδ ^ p * ((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * (X k θ) ^ p :=
            setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt θ
        _ = ∑' k : ℕ, ENNReal.ofReal (Cδ ^ p * ((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (X k θ) ^ p := by
            rw [lintegral_tsum (f := fun k θ ↦
                ENNReal.ofReal (Cδ ^ p * ((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * (X k θ) ^ p)
              (fun k ↦ (measurable_const.mul ((hXm k).pow_const p)).aemeasurable)]
            exact tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (Cδ ^ p * ((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) *
              (ENNReal.ofReal CX * A (min (j + 1) (k + 3))) :=
            tsum_le_tsum fun k ↦ mul_le_mul_right (hXint k) _
        _ = _ := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k ↦ by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    refine hstep1.trans ?_
    rw [hη0, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one, add_zero,
      ← ennreal_sum_add_tsum_nat_add _ j, Finset.sum_range_succ]
    have hhead : ∑ k ∈ Finset.range j,
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * A (min (j + 1) (k + 3)) ≤
        ∑ k ∈ Finset.range j, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * A (k + 3) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hA (min_le_right _ _)) _
    have htail : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + j)) ^ (δ * p)) *
        A (min (j + 1) (k + j + 3)) ≤
        ENNReal.ofReal Ctail * (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (δ * p)) * A (j + 3)) := by
      calc
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + j)) ^ (δ * p)) * A (j + 3) :=
            tsum_le_tsum fun k ↦ mul_le_mul_right (hA (by omega)) _
        _ = (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + j)) ^ (δ * p))) * A (j + 3) :=
            ENNReal.tsum_mul_right
        _ = _ := by
            rw [tsum_two_inv_pow_ge (mul_pos hδ hp) j, ENNReal.ofReal_mul hCtail.le, mul_assoc]
    have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + Ctail) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hle2 : ENNReal.ofReal Ctail ≤ ENNReal.ofReal (1 + Ctail) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    rw [show ENNReal.ofReal (Cδ ^ p * CX * (1 + Ctail)) =
        ENNReal.ofReal (Cδ ^ p * CX) * ENNReal.ofReal (1 + Ctail) from ENNReal.ofReal_mul
          (by positivity), mul_assoc]
    refine mul_le_mul_right ?_ (ENNReal.ofReal (Cδ ^ p * CX))
    calc
      _ ≤ (∑ k ∈ Finset.range j, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * A (k + 3)) +
            ENNReal.ofReal Ctail * (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (δ * p)) * A (j + 3)) :=
          add_le_add hhead htail
      _ ≤ ENNReal.ofReal (1 + Ctail) *
            (∑ k ∈ Finset.range j, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (δ * p)) * A (k + 3)) +
          ENNReal.ofReal (1 + Ctail) *
            (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (δ * p)) * A (j + 3)) :=
          add_le_add (by simpa only [one_mul] using mul_le_mul_left hle1 _) (mul_le_mul_left hle2 _)
      _ = _ := (mul_add _ _ _).symm
  · push Not at hp1
    have hη_val : η = a / 2 := by simp only [η, not_le.mpr hp1, ↓reduceIte]
    have hη_pos : 0 < η := by rw [hη_val]; linarith
    let e_h : ℝ := η * (p / (p - 1))
    let e_t : ℝ := (δ / 2) * (p / (p - 1))
    have he_h : 0 < e_h := mul_pos hη_pos (div_pos hp (by linarith))
    have he_t : 0 < e_t := mul_pos (by linarith) (div_pos hp (by linarith))
    have h1_eh : 0 < (1 - (2 : ℝ) ^ (-e_h))⁻¹ := inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr he_h)))
    have h1_et : 0 < (1 - (2 : ℝ)⁻¹ ^ e_t)⁻¹ := inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one (by positivity) (by norm_num) he_t))
    let C_a : ℝ := ((1 - (2 : ℝ) ^ (-e_h))⁻¹ + (1 - (2 : ℝ)⁻¹ ^ e_t)⁻¹) ^ (p - 1)
    let C_b : ℝ := (1 - (2 : ℝ)⁻¹ ^ (δ / 2 * p))⁻¹
    have hC_a : 0 < C_a := Real.rpow_pos_of_pos (add_pos h1_eh h1_et) _
    have hC_b : 0 < C_b :=
      inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)))
    refine ⟨Cδ ^ p * C_a * CX * (1 + C_b), by positivity, fun j A X hA hXm hXint ↦ ?_⟩
    let w_a : ℕ → ℝ≥0∞ := fun k ↦
      if k < j then ENNReal.ofReal (((2 : ℝ) ^ k) ^ η)
      else ENNReal.ofReal (((2 : ℝ) ^ j) ^ η * ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2))
    let w_b : ℕ → ℝ≥0∞ := fun k ↦
      if k < j then ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (δ + η))
      else ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (δ + η) * ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2))
    have hprod : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ δ) = w_a k * w_b k := fun k ↦ by
      by_cases hkj : k < j
      · simp only [w_a, w_b, hkj, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [inv_pow, Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_add (by positivity)]
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) η).ne']
      · push Not at hkj
        simp only [w_a, w_b, show ¬ k < j by omega, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsplit : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le hkj]
        rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
        have h1 : ((2 : ℝ) ^ j) ^ η * ((2 : ℝ)⁻¹ ^ j) ^ (δ + η) = ((2 : ℝ)⁻¹ ^ j) ^ δ := by
          rw [inv_pow, Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
            Real.rpow_add (by positivity)]
          field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) η).ne']
        have h3 : ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2) * ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2) =
            ((2 : ℝ)⁻¹ ^ (k - j)) ^ δ := by
          rw [← Real.rpow_add (by positivity), add_halves]
        calc
          ((2 : ℝ)⁻¹ ^ j) ^ δ * ((2 : ℝ)⁻¹ ^ (k - j)) ^ δ
              = (((2 : ℝ) ^ j) ^ η * ((2 : ℝ)⁻¹ ^ j) ^ (δ + η)) *
                  (((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2) * ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2)) := by
                rw [h1, h3]
          _ = ((2 : ℝ) ^ j) ^ η * ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2) *
                (((2 : ℝ)⁻¹ ^ j) ^ (δ + η) * ((2 : ℝ)⁻¹ ^ (k - j)) ^ (δ / 2)) := by ring
    have hsum_a : (∑' k : ℕ, (w_a k) ^ (p / (p - 1))) ^ (p - 1) ≤
        ENNReal.ofReal C_a * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) := by
      rw [← ennreal_sum_add_tsum_nat_add _ j]
      have hh : ∑ k ∈ Finset.range j, (w_a k) ^ (p / (p - 1)) ≤
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-e_h))⁻¹ * ((2 : ℝ) ^ j) ^ e_h) := by
        have hrew : ∀ k ∈ Finset.range j, (w_a k) ^ (p / (p - 1)) =
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ e_h) := fun k hk ↦ by
          simp only [w_a, Finset.mem_range.mp hk, ↓reduceIte, e_h]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hp.le (by linarith)),
            ← Real.rpow_mul (by positivity)]
        rw [Finset.sum_congr rfl hrew]
        exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ j))).trans
          (geom_sum_two_pow_le he_h j)
      have ht : ∑' m : ℕ, (w_a (m + j)) ^ (p / (p - 1)) =
          ENNReal.ofReal ((1 - (2 : ℝ)⁻¹ ^ e_t)⁻¹ * ((2 : ℝ) ^ j) ^ e_h) := by
        have hrew : ∀ m : ℕ, (w_a (m + j)) ^ (p / (p - 1)) =
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ e_h) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m + 0)) ^ e_t) := by
          intro m
          simp only [w_a, show ¬ (m + j < j) by omega, ↓reduceIte, Nat.add_sub_cancel, add_zero,
            e_h, e_t]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hp.le (by linarith)),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp_rw [hrew, ENNReal.tsum_mul_left, tsum_two_inv_pow_ge he_t 0, pow_zero, Real.one_rpow,
          mul_one]
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
      have htot : (∑ k ∈ Finset.range j, (w_a k) ^ (p / (p - 1))) +
          ∑' m : ℕ, (w_a (m + j)) ^ (p / (p - 1)) ≤
          ENNReal.ofReal (((1 - (2 : ℝ) ^ (-e_h))⁻¹ + (1 - (2 : ℝ)⁻¹ ^ e_t)⁻¹) *
            ((2 : ℝ) ^ j) ^ e_h) := by
        refine (add_le_add hh ht.le).trans_eq ?_
        rw [← ENNReal.ofReal_add (mul_nonneg h1_eh.le (by positivity))
          (mul_nonneg h1_et.le (by positivity))]
        congr 1; ring
      refine (ENNReal.rpow_le_rpow htot (by linarith)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (add_pos h1_eh h1_et).le (by positivity))
          (by linarith),
        Real.mul_rpow (add_pos h1_eh h1_et).le (by positivity), ← Real.rpow_mul (by positivity),
        ENNReal.ofReal_mul hC_a.le]
      congr 2; simp only [e_h]; field_simp [show p - 1 ≠ 0 by linarith]
    have hpt : ∀ θ : ℝ, (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X k θ) ^ p ≤
        ENNReal.ofReal (Cδ ^ p * C_a) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
          ∑' k : ℕ, (w_b k) ^ p * (X k θ) ^ p := fun θ ↦ by
      have hrew : ∀ k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X k θ =
          w_a k * (ENNReal.ofReal Cδ * w_b k * X k θ) := fun k ↦ by
        rw [ENNReal.ofReal_mul hCδ.le, hprod k]; ring
      simp_rw [hrew]
      refine (ennreal_tsum_holder_rpow hp1 w_a _).trans ?_
      have hbp : ∑' k : ℕ, (ENNReal.ofReal Cδ * w_b k * X k θ) ^ p =
          ENNReal.ofReal (Cδ ^ p) * ∑' k : ℕ, (w_b k) ^ p * (X k θ) ^ p := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_nonneg hCδ.le hp.le, mul_assoc]
      refine (mul_le_mul_left hsum_a _).trans_eq ?_
      rw [hbp, ENNReal.ofReal_mul (by positivity)]; ring
    have hstep1 : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (∑' k : ℕ, ENNReal.ofReal (Cδ * ((2 : ℝ)⁻¹ ^ k) ^ δ) * X k θ) ^ p ≤
        ENNReal.ofReal (Cδ ^ p * C_a * CX) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
          ∑' k : ℕ, (w_b k) ^ p * A (min (j + 1) (k + 3)) := by
      calc
        _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (Cδ ^ p * C_a) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
                ∑' k : ℕ, (w_b k) ^ p * (X k θ) ^ p :=
            setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt θ
        _ = ENNReal.ofReal (Cδ ^ p * C_a) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
              ∑' k : ℕ, (w_b k) ^ p * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (X k θ) ^ p := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top),
              lintegral_tsum (f := fun k θ ↦ (w_b k) ^ p * (X k θ) ^ p)
                (fun k ↦ (measurable_const.mul ((hXm k).pow_const p)).aemeasurable)]
            congr 1; refine tsum_congr fun k ↦ lintegral_const_mul' _ _ ?_
            have hne : w_b k ≠ ⊤ := by simp only [w_b]; split_ifs <;> exact ENNReal.ofReal_ne_top
            exact (ENNReal.rpow_lt_top_of_nonneg hp.le hne).ne
        _ ≤ ENNReal.ofReal (Cδ ^ p * C_a) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
              ∑' k : ℕ, (w_b k) ^ p * (ENNReal.ofReal CX * A (min (j + 1) (k + 3))) :=
            mul_le_mul_right (tsum_le_tsum fun k ↦ mul_le_mul_right (hXint k) _) _
        _ = _ := by
            have hcx : ∑' k : ℕ, (w_b k) ^ p * (ENNReal.ofReal CX * A (min (j + 1) (k + 3))) =
                ENNReal.ofReal CX * ∑' k : ℕ, (w_b k) ^ p * A (min (j + 1) (k + 3)) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by ring
            rw [hcx, ENNReal.ofReal_mul (mul_nonneg (by positivity) hC_a.le)]; ring
    refine hstep1.trans ?_
    rw [← ennreal_sum_add_tsum_nat_add _ j, Finset.sum_range_succ,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hC_a.le) hCX.le)]
    have hh : ∑ k ∈ Finset.range j, (w_b k) ^ p * A (min (j + 1) (k + 3)) ≤
        ∑ k ∈ Finset.range j, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3) :=
      Finset.sum_le_sum fun k hk ↦ by
        simp only [w_b, Finset.mem_range.mp hk, ↓reduceIte]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul (by positivity)]
        exact mul_le_mul_right (hA (min_le_right _ _)) _
    have ht : ∑' m : ℕ, (w_b (m + j)) ^ p * A (min (j + 1) (m + j + 3)) ≤
        ENNReal.ofReal C_b * (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((δ + η) * p)) * A (j + 3)) := by
      have hrew : ∀ m : ℕ, (w_b (m + j)) ^ p =
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((δ + η) * p)) *
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m + 0)) ^ (δ / 2 * p)) := fun m ↦ by
        simp only [w_b, show ¬ (m + j < j) by omega, ↓reduceIte, Nat.add_sub_cancel, add_zero]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      calc
        _ ≤ ∑' m : ℕ, (w_b (m + j)) ^ p * A (j + 3) :=
            tsum_le_tsum fun m ↦ mul_le_mul_right (hA (by omega)) _
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((δ + η) * p)) *
              (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m + 0)) ^ (δ / 2 * p))) * A (j + 3) := by
            simp_rw [hrew, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        _ = _ := by
            rw [tsum_two_inv_pow_ge (by positivity) 0, pow_zero, Real.one_rpow, mul_one]; ring
    have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + C_b) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hle2 : ENNReal.ofReal C_b ≤ ENNReal.ofReal (1 + C_b) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hcomb : (∑ k ∈ Finset.range j, (w_b k) ^ p * A (min (j + 1) (k + 3))) +
        ∑' m : ℕ, (w_b (m + j)) ^ p * A (min (j + 1) (m + j + 3)) ≤
        ENNReal.ofReal (1 + C_b) *
          ((∑ k ∈ Finset.range j, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3)) +
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((δ + η) * p)) * A (j + 3)) := by
      rw [mul_add]
      exact (add_le_add hh ht).trans (add_le_add
        (by simpa only [one_mul] using mul_le_mul_left hle1 _) (mul_le_mul_left hle2 _))
    calc
      _ ≤ ENNReal.ofReal (Cδ ^ p * C_a * CX) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (η * p)) *
            (ENNReal.ofReal (1 + C_b) *
              ((∑ k ∈ Finset.range j,
                  ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ ((δ + η) * p)) * A (k + 3)) +
                ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((δ + η) * p)) * A (j + 3))) :=
          mul_le_mul_right hcomb _
      _ = _ := by ring

end PaperLib.Analysis.InnerFunctionRegularity
