module

public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Sudakov's Thin-Shell Central Limit Theorem

Coordinate-free and high-dimensional theory of Sudakov's thin-shell central limit theorem for
probabilistically isotropic Borel probability measures, proved in Lean under standard Lean axioms.
Under radial concentration of $\|Y\| / \sqrt{n}$ near $1$ in probability, almost all one-dimensional
marginals $\langle v, Y\rangle$ ($v \in S^{n-1}$) converge uniformly in cumulative distribution
function (Kolmogorov–Smirnov distance) to the standard normal law $\mathcal{N}(0, 1)$.

## Main declarations

- **Directional characteristic function estimates**:
  `MeasureTheory.charFun_map_inner_eq`,
  `MeasureTheory.IsProbIsotropicMeasure.norm_charFun_map_inner_sub_le`,
  `MeasureTheory.IsProbIsotropicMeasure.norm_charFun_map_inner_sub_one_le`,
  `MeasureTheory.IsProbIsotropicMeasure.norm_charFun_map_inner_sub_cexp_le`.
- **Gaussian-averaged characteristic function identities**:
  `MeasureTheory.integral_charFun_smul_stdGaussian`,
  `MeasureTheory.integral_norm_sq_charFun_smul_stdGaussian`,
  `MeasureTheory.IsProbIsotropicMeasure.integral_inner_sq_prod`.
- **Gaussian-to-sphere transfer and non-asymptotic Sudakov inequality**:
  `MeasureTheory.integral_abs_one_sub_norm_div_sqrt_stdGaussian_le`,
  `MeasureTheory.IsProbIsotropicMeasure.integral_sphere_norm_charFun_sub_cexp_le`,
  `MeasureTheory.measurable_kolmogorovSmirnovDist_map_inner`,
  `MeasureTheory.IsProbIsotropicMeasure.sphereAverage_kolmogorovSmirnovDist_le`.
- **Asymptotic Sudakov thin-shell central limit theorems**:
  `MeasureTheory.tendsto_sphereAverage_kolmogorovSmirnovDist_stdNormal`,
  `MeasureTheory.exists_sudakov_thinShell_directions`,
  `MeasureTheory.sudakov_thinShell_kolmogorovSmirnovDist`.
- **Positive Gaussian witness and scale-mixture sharpness counterexample**:
  `MeasureTheory.measureReal_thinShell_stdGaussian_le`,
  `MeasureTheory.tendsto_thinShell_stdGaussian`,
  `MeasureTheory.isotropicScaleMixture`, `MeasureTheory.isotropicScaleMixture_def`,
  `MeasureTheory.isotropicScaleMixture_apply`,
  `MeasureTheory.isProbabilityMeasure_isotropicScaleMixture`,
  `MeasureTheory.isProbIsotropicMeasure_isotropicScaleMixture`,
  `MeasureTheory.half_le_measureReal_thinShell_isotropicScaleMixture`,
  `MeasureTheory.not_tendsto_thinShell_isotropicScaleMixture`,
  `MeasureTheory.one_fourth_le_kolmogorovSmirnovDist_isotropicScaleMixture`,
  `MeasureTheory.not_tendsto_sphereAverage_isotropicScaleMixture`.

##(Sudakov (1978), *Dokl. Akad.
Nauk SSSR* 243:1402–1405; Anttila, Ball & Perissinaki (2003), *Trans. Amer. Math. Soc.*
355(12):4723–4738; Brazitikos, Giannopoulos, Valettas & Vritsiou (2014), *Geometry of Isotropic
Convex Bodies*, AMS Math. Surveys Monogr. 196, Ch. 12):
- `\label{lem:sts-charfun-bounds}`: Lipschitz and quadratic Taylor bounds for directional
  characteristic functions
- `\label{prop:sts-gaussian-average}`: Gaussian-averaged characteristic function $L^2$ identities
- `\label{lem:sts-sphere-transfer}`: radial Gaussian-to-sphere transfer bound
- `\label{thm:sts-nonasymptotic}`: non-asymptotic sphere-averaged Kolmogorov–Smirnov bound
- `\label{thm:sts-sudakov-clt}`: Sudakov's thin-shell central limit theorem and high-probability
  normal directions
- `\label{prop:sts-witnesses}`: standard Gaussian thin-shell witness and Dirac–Gaussian
  scale-mixture counterexample

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Elementary Analytic and Moment Inequalities -/

private lemma cexp_neg_half_sq (t : ℝ) :
    Complex.exp (-((t : ℂ) ^ 2 / 2)) = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [show -((t : ℂ) ^ 2 / 2) = (((-(t ^ 2 / 2)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]

private lemma norm_cexp_neg_half_sq_le_one (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ 1 := by
  rw [cexp_neg_half_sq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h ↦ by
    simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h⟩

private lemma abs_one_sub_norm_div_sqrt_le {E : Type*} [SeminormedAddCommGroup E] {d : ℝ}
    (hd : 0 < d) (z : E) : |1 - ‖z‖ / Real.sqrt d| ≤ |‖z‖ ^ 2 - d| / d := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsum : 0 < Real.sqrt d + ‖z‖ := add_pos_of_pos_of_nonneg hsqrt (norm_nonneg z)
  have hden : d ≤ Real.sqrt d * (Real.sqrt d + ‖z‖) := by
    calc d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd.le).symm
      _ ≤ Real.sqrt d * (Real.sqrt d + ‖z‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hsqrt.le
  have hid : 1 - ‖z‖ / Real.sqrt d = (d - ‖z‖ ^ 2) / (Real.sqrt d * (Real.sqrt d + ‖z‖)) := by
    have h1 : d - ‖z‖ ^ 2 = (Real.sqrt d - ‖z‖) * (Real.sqrt d + ‖z‖) := by
      have hsq := Real.sq_sqrt hd.le; nlinarith
    rw [one_sub_div hsqrt.ne', h1, mul_div_mul_right _ _ hsum.ne']
  rw [hid, abs_div, abs_of_pos (mul_pos hsqrt hsum), abs_sub_comm]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd hden

private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {h : α → ℝ} (hnn : ∀ x, 0 ≤ h x) (hi1 : Integrable h P)
    (hi2 : Integrable (fun x ↦ h x ^ 2) P) :
    ∫ x, h x ∂P ≤ Real.sqrt (∫ x, h x ^ 2 ∂P) := by
  set m := ∫ x, h x ∂P
  have hsub : Integrable (fun x ↦ h x ^ 2 - 2 * m * h x) P := hi2.sub (hi1.const_mul (2 * m))
  have h0 : 0 ≤ ∫ x, (h x - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x, (h x - m) ^ 2 ∂P = (∫ x, h x ^ 2 ∂P) - m ^ 2 := by
    calc ∫ x, (h x - m) ^ 2 ∂P
        = ∫ x, (h x ^ 2 - 2 * m * h x) + m ^ 2 ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
      _ = (∫ x, (h x ^ 2 - 2 * m * h x) ∂P) + m ^ 2 := by
          rw [integral_add hsub (integrable_const _), integral_const, probReal_univ, one_smul]
      _ = (∫ x, h x ^ 2 ∂P) - m ^ 2 := by
          rw [integral_sub hi2 (hi1.const_mul (2 * m)), integral_const_mul]; ring
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq (integral_nonneg hnn)).symm
    _ ≤ Real.sqrt (∫ x, h x ^ 2 ∂P) := Real.sqrt_le_sqrt (by linarith)

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hle1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hle2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  rw [abs_of_nonneg (sub_nonneg.mpr hle2), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  calc Real.exp (-a) - Real.exp (-b)
      = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * (b - a) := mul_le_mul hle1 h1
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hab))))
        zero_le_one
    _ = b - a := one_mul _

private lemma abs_integral_exp_neg_sub_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    |(∫ x, Real.exp (-c * f x) ∂P) - Real.exp (-c)| ≤
      c * η + P.real {x | η ≤ |f x - 1|} := by
  have hms : MeasurableSet {x : α | η ≤ |f x - 1|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.sub measurable_const))
  have hint : Integrable (fun x ↦ Real.exp (-c * f x)) P :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hnn x]))
  have hp (x : α) : |Real.exp (-c * f x) - Real.exp (-c)| ≤
      c * η + ({y : α | η ≤ |f y - 1|}).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : η ≤ |f x - 1|
    · rw [Set.indicator_of_mem hx, abs_le]
      have hcη : 0 ≤ c * η := mul_nonneg hc hη.le
      have h2 : Real.exp (-c * f x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hnn x])
      have h4 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)
      exact ⟨by linarith [Real.exp_pos (-c * f x)], by linarith [Real.exp_pos (-c)]⟩
    · rw [Set.indicator_of_notMem hx, add_zero, neg_mul]
      calc |Real.exp (-(c * f x)) - Real.exp (-c)|
          ≤ |c * f x - c| := abs_exp_neg_sub_exp_neg_le (mul_nonneg hc (hnn x)) hc
        _ = c * |f x - 1| := by
            rw [show c * f x - c = c * (f x - 1) by ring, abs_mul, abs_of_nonneg hc]
        _ ≤ c * η := mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le hc
  have hsub_eq : (∫ x, Real.exp (-c * f x) ∂P) - Real.exp (-c) =
      ∫ x, (Real.exp (-c * f x) - Real.exp (-c)) ∂P := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  calc |(∫ x, Real.exp (-c * f x) ∂P) - Real.exp (-c)|
      ≤ ∫ x, |Real.exp (-c * f x) - Real.exp (-c)| ∂P := by
        rw [hsub_eq]; exact abs_integral_le_integral_abs
    _ ≤ ∫ x, (c * η + ({y : α | η ≤ |f y - 1|}).indicator (fun _ ↦ (1 : ℝ)) x) ∂P :=
        integral_mono (hint.sub (integrable_const _)).abs
          ((integrable_const _).add ((integrable_const (1 : ℝ)).indicator hms)) hp
    _ = c * η + P.real {x | η ≤ |f x - 1|} := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hms),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hms,
          smul_eq_mul, mul_one]

/-! ### 2. Directional Characteristic Function Bounds for Isotropic Measures -/

section DirectionalCharFun
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
/-- The characteristic function of a linear marginal $y \mapsto \langle w, y\rangle$ at frequency
$t \in \mathbb{R}$ coincides with the ambient characteristic function at $t w$. -/
theorem charFun_map_inner_eq (ν : Measure E) (w : E) (t : ℝ) :
    charFun (ν.map (fun y : E ↦ ⟪w, y⟫)) t = charFun ν (t • w) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1; ext y; congr 1; congr 1; rw [inner_smul_right, real_inner_comm]; push_cast; ring

private lemma norm_cexp_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h0 : ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ ≤ |a - b| := by
    simpa using ProbabilityTheory.norm_exp_I_mul_sub_sum_range_le 0 (a - b)
  have hmul : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h0

omit [CompleteSpace E] in
/-- **Lipschitz continuity of directional characteristic functions**: for any probabilistically
isotropic measure $\nu$ on $E$, $w \mapsto \widehat{(\langle w, \cdot\rangle_{\#}\nu)}(t)$ is
$|t|$-Lipschitz on $E$. -/
theorem IsProbIsotropicMeasure.norm_charFun_map_inner_sub_le {ν : Measure E}
    (hν : IsProbIsotropicMeasure ν) (u w : E) (t : ℝ) :
    ‖charFun (ν.map (fun y : E ↦ ⟪u, y⟫)) t -
      charFun (ν.map (fun y : E ↦ ⟪w, y⟫)) t‖ ≤ |t| * ‖u - w‖ := by
  have := hν.isProbabilityMeasure
  rw [charFun_map_inner_eq, charFun_map_inner_eq, charFun_apply, charFun_apply]
  have hint (z : E) : Integrable (fun y : E ↦ Complex.exp ((⟪y, z⟫ : ℝ) * Complex.I)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hi1 : Integrable (fun y : E ↦ |⟪y, u - w⟫|) ν :=
    ((innerSL ℝ (u - w)).integrable_comp hν.isCenteredMeasure.integrable_id).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [id_eq, innerSL_apply_apply, real_inner_comm])
  have hi2 : Integrable (fun y : E ↦ ⟪y, u - w⟫ ^ 2) ν :=
    (hν.memLp_two_id.continuousLinearMap_comp (innerSL ℝ (u - w))).integrable_sq.congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [id_eq, innerSL_apply_apply, real_inner_comm])
  have hl1 : ∫ y, |⟪y, u - w⟫| ∂ν ≤ ‖u - w‖ := by
    calc ∫ y, |⟪y, u - w⟫| ∂ν
        ≤ Real.sqrt (∫ y, |⟪y, u - w⟫| ^ 2 ∂ν) :=
          integral_le_sqrt_integral_sq (fun _ ↦ abs_nonneg _) hi1
            (hi2.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp; rw [sq_abs]))
      _ = ‖u - w‖ := by simp_rw [sq_abs, hν.2.2 (u - w), Real.sqrt_sq (norm_nonneg _)]
  rw [← integral_sub (hint (t • u)) (hint (t • w))]
  calc ‖∫ y, (Complex.exp ((⟪y, t • u⟫ : ℝ) * Complex.I) -
          Complex.exp ((⟪y, t • w⟫ : ℝ) * Complex.I)) ∂ν‖
      ≤ ∫ y, ‖Complex.exp ((⟪y, t • u⟫ : ℝ) * Complex.I) -
          Complex.exp ((⟪y, t • w⟫ : ℝ) * Complex.I)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, |t| * |⟪y, u - w⟫| ∂ν :=
        integral_mono ((hint (t • u)).sub (hint (t • w))).norm (hi1.const_mul |t|) fun y ↦
          (norm_cexp_mul_I_sub_le _ _).trans_eq
            (by rw [inner_smul_right, inner_smul_right, ← mul_sub, ← inner_sub_right, abs_mul])
    _ ≤ |t| * ‖u - w‖ := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hl1 (abs_nonneg t)

/-- **Second-order Taylor bound near zero**: for any probabilistically isotropic measure $\nu$ on
$E$ and unit vector $v \in E$,
$|\widehat{(\langle v, \cdot\rangle_{\#}\nu)}(t) - 1| \le t^2 / 2$. -/
theorem IsProbIsotropicMeasure.norm_charFun_map_inner_sub_one_le {ν : Measure E}
    (hν : IsProbIsotropicMeasure ν) {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    ‖charFun (ν.map (fun y : E ↦ ⟪v, y⟫)) t - 1‖ ≤ t ^ 2 / 2 := by
  have := hν.isProbabilityMeasure
  rw [charFun_map_inner_eq, charFun_apply]
  have hint_exp : Integrable (fun y : E ↦ Complex.exp ((⟪y, t • v⟫ : ℝ) * Complex.I)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hint_r : Integrable (fun y : E ↦ ⟪y, v⟫) ν :=
    ((innerSL ℝ v).integrable_comp hν.isCenteredMeasure.integrable_id).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [id_eq, innerSL_apply_apply, real_inner_comm])
  have hmean : ∫ y : E, ⟪y, v⟫ ∂ν = 0 := by
    simpa [innerSL_apply_apply, real_inner_comm, hν.isCenteredMeasure.integral_id] using
      (innerSL ℝ v).integral_comp_comm hν.isCenteredMeasure.integrable_id
  have hint_lin : Integrable (fun y : E ↦ Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ)) ν :=
    ((Complex.ofRealCLM.integrable_comp hint_r).const_mul (Complex.I * t)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; push_cast; ring)
  have hint_poly : Integrable (fun y : E ↦ (1 : ℂ) + Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ)) ν :=
    (integrable_const _).add hint_lin
  have hpoly_int : ∫ y : E, ((1 : ℂ) + Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ)) ∂ν = 1 := by
    rw [integral_add (integrable_const _) hint_lin, integral_const, probReal_univ, one_smul]
    have h0 : ∫ y : E, Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ) ∂ν = 0 := by
      calc ∫ y : E, Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ) ∂ν
          = (Complex.I * t) * ∫ y : E, Complex.ofRealCLM ⟪y, v⟫ ∂ν := by
            rw [← integral_const_mul]; congr 1; ext y; dsimp; push_cast; ring
        _ = (Complex.I * t) * Complex.ofRealCLM (∫ y : E, ⟪y, v⟫ ∂ν) := by
            rw [Complex.ofRealCLM.integral_comp_comm hint_r]
        _ = 0 := by simp [hmean]
    rw [h0, add_zero]
  have hint_sq : Integrable (fun y : E ↦ ⟪y, v⟫ ^ 2) ν :=
    (hν.memLp_two_id.continuousLinearMap_comp (innerSL ℝ v)).integrable_sq.congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [id_eq, innerSL_apply_apply, real_inner_comm])
  rw [← hpoly_int, ← integral_sub hint_exp hint_poly]
  calc ‖∫ y, (Complex.exp ((⟪y, t • v⟫ : ℝ) * Complex.I) -
          (1 + Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ))) ∂ν‖
      ≤ ∫ y, ‖Complex.exp ((⟪y, t • v⟫ : ℝ) * Complex.I) -
          (1 + Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ))‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (t ^ 2 / 2) * ⟪y, v⟫ ^ 2 ∂ν := by
        refine integral_mono (hint_exp.sub hint_poly).norm (hint_sq.const_mul (t ^ 2 / 2))
          fun y ↦ ?_
        have h1 := ProbabilityTheory.norm_exp_I_mul_sub_sum_range_le 1 (t * ⟪y, v⟫)
        rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h1
        norm_num [Nat.factorial] at h1
        rw [show Complex.exp ((⟪y, t • v⟫ : ℝ) * Complex.I) =
          Complex.exp (Complex.I * ((t : ℂ) * ⟪y, v⟫)) by
          rw [inner_smul_right]; congr 1; push_cast; ring]
        exact (by simpa [push_cast] using h1 :
          ‖Complex.exp (Complex.I * ((t : ℂ) * ⟪y, v⟫)) -
              (1 + Complex.I * ((t * ⟪y, v⟫ : ℝ) : ℂ))‖ ≤
            (|t| * |⟪y, v⟫|) ^ 2 / 2).trans_eq (by rw [mul_pow, sq_abs, sq_abs]; ring)
    _ = t ^ 2 / 2 := by rw [integral_const_mul, hν.2.2 v, hv, one_pow, mul_one]

/-- **Deterministic Gaussian comparison at small frequencies**: for any probabilistically isotropic
measure $\nu$ on $E$, unit vector $v \in E$, and $t \in \mathbb{R}$,
$|\widehat{(\langle v, \cdot\rangle_{\#}\nu)}(t) - e^{-t^2/2}| \le t^2$. -/
theorem IsProbIsotropicMeasure.norm_charFun_map_inner_sub_cexp_le {ν : Measure E}
    (hν : IsProbIsotropicMeasure ν) {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    ‖charFun (ν.map (fun y : E ↦ ⟪v, y⟫)) t - Complex.exp (-(t ^ 2 / 2))‖ ≤ t ^ 2 := by
  have h2 : ‖(1 : ℂ) - Complex.exp (-(t ^ 2 / 2))‖ ≤ t ^ 2 / 2 := by
    rw [cexp_neg_half_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
    linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
  calc ‖charFun (ν.map (fun y : E ↦ ⟪v, y⟫)) t - Complex.exp (-(t ^ 2 / 2))‖
      ≤ ‖charFun (ν.map (fun y : E ↦ ⟪v, y⟫)) t - 1‖ +
          ‖(1 : ℂ) - Complex.exp (-(t ^ 2 / 2))‖ := norm_sub_le_norm_sub_add_norm_sub _ 1 _
    _ ≤ t ^ 2 / 2 + t ^ 2 / 2 := add_le_add (hν.norm_charFun_map_inner_sub_one_le hv t) h2
    _ = t ^ 2 := by ring

end DirectionalCharFun

/-! ### 3. Gaussian-Averaged Characteristic Function Identities and $L^2$ Bound -/

section GaussianAverage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **First Gaussian-averaged characteristic function identity**: integrating
$z \mapsto \hat{\nu}((t s) z)$ against $\mathrm{stdGaussian}(E)$ evaluates by Fubini's theorem to
$\int_E e^{-t^2 s^2 \|y\|^2 / 2}\,d\nu(y)$. -/
theorem integral_charFun_smul_stdGaussian (ν : Measure E) [IsProbabilityMeasure ν] (t s : ℝ) :
    ∫ z : E, charFun ν ((t * s) • z) ∂(stdGaussian E) =
      ∫ y : E, (Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) : ℂ) ∂ν := by
  let F : E → E → ℂ := fun z y ↦ Complex.exp (((t * s) * ⟪y, z⟫ : ℝ) * Complex.I)
  have hF_int : Integrable (Function.uncurry F) ((stdGaussian E).prod ν) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Function.uncurry, F]; rw [Complex.norm_exp_ofReal_mul_I])
  calc ∫ z : E, charFun ν ((t * s) • z) ∂(stdGaussian E)
      = ∫ z : E, (∫ y : E, F z y ∂ν) ∂(stdGaussian E) := by
        congr 1; ext z; rw [charFun_apply]; congr 1; ext y; simp [F, inner_smul_right]
    _ = ∫ y : E, (∫ z : E, F z y ∂(stdGaussian E)) ∂ν := integral_integral_swap hF_int
    _ = ∫ y : E, charFun (stdGaussian E) ((t * s) • y) ∂ν := by
        congr 1; ext y; rw [charFun_apply]; congr 1; ext z
        simp [F, inner_smul_right, real_inner_comm]
    _ = ∫ y : E, (Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) : ℂ) ∂ν := by
        congr 1; ext y; rw [ProbabilityTheory.charFun_stdGaussian]
        have hn : ‖(t * s) • y‖ ^ 2 = t ^ 2 * s ^ 2 * ‖y‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
        rw [show (-((‖(t * s) • y‖ : ℂ) ^ 2) / 2 : ℂ) =
          (((-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) : ℝ) : ℂ) by
          rw [← Complex.ofReal_pow, hn]; push_cast; ring, ← Complex.ofReal_exp]

/-- **Second Gaussian-averaged characteristic function identity**: integrating
$z \mapsto \|\hat{\nu}((t s) z)\|^2$ against $\mathrm{stdGaussian}(E)$ evaluates by Fubini's
theorem to $\int_{E \times E} e^{-t^2 s^2 \|y_1 - y_2\|^2 / 2}\,d(\nu \otimes \nu)(y_1, y_2)$. -/
theorem integral_norm_sq_charFun_smul_stdGaussian (ν : Measure E) [IsProbabilityMeasure ν]
    (t s : ℝ) :
    ∫ z : E, ‖charFun ν ((t * s) • z)‖ ^ 2 ∂(stdGaussian E) =
      ∫ p : E × E, Real.exp (-(t ^ 2 * s ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(ν.prod ν) := by
  have hg2_int : Integrable (fun z : E ↦ ‖charFun ν ((t * s) • z)‖ ^ 2) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).mono'
      ((continuous_charFun.comp (by fun_prop)).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
  have hrhs_int : Integrable
      (fun p : E × E ↦ Real.exp (-(t ^ 2 * s ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2))) (ν.prod ν) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  apply Complex.ofReal_injective
  change Complex.ofRealCLM (∫ z : E, ‖charFun ν ((t * s) • z)‖ ^ 2 ∂(stdGaussian E)) =
    Complex.ofRealCLM (∫ p : E × E, Real.exp (-(t ^ 2 * s ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(ν.prod ν))
  rw [← Complex.ofRealCLM.integral_comp_comm hg2_int,
    ← Complex.ofRealCLM.integral_comp_comm hrhs_int]
  let H : E → E × E → ℂ := fun z p ↦ Complex.exp (((t * s) * ⟪p.1 - p.2, z⟫ : ℝ) * Complex.I)
  have hH_int : Integrable (Function.uncurry H) ((stdGaussian E).prod (ν.prod ν)) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Function.uncurry, H]; rw [Complex.norm_exp_ofReal_mul_I])
  have hpoint (z : E) :
      Complex.ofRealCLM (‖charFun ν ((t * s) • z)‖ ^ 2) = ∫ p : E × E, H z p ∂(ν.prod ν) := by
    let f : E → ℂ := fun y ↦ Complex.exp ((⟪y, (t * s) • z⟫ : ℝ) * Complex.I)
    calc ((‖charFun ν ((t * s) • z)‖ ^ 2 : ℝ) : ℂ)
        = (charFun ν ((t * s) • z)) * starRingEnd ℂ (charFun ν ((t * s) • z)) := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj']
      _ = (∫ y, f y ∂ν) * (∫ y', starRingEnd ℂ (f y') ∂ν) := by
          rw [charFun_apply, ← integral_conj]
      _ = ∫ p : E × E, f p.1 * starRingEnd ℂ (f p.2) ∂(ν.prod ν) := (integral_prod_mul _ _).symm
      _ = ∫ p : E × E, H z p ∂(ν.prod ν) := by
          congr 1; ext p
          simp only [f, H, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
            mul_neg, ← Complex.exp_add]
          congr 1; rw [inner_smul_right, inner_smul_right, inner_sub_left]; push_cast; ring
  calc ∫ z : E, Complex.ofRealCLM (‖charFun ν ((t * s) • z)‖ ^ 2) ∂(stdGaussian E)
      = ∫ z : E, (∫ p : E × E, H z p ∂(ν.prod ν)) ∂(stdGaussian E) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∫ p : E × E, (∫ z : E, H z p ∂(stdGaussian E)) ∂(ν.prod ν) :=
        integral_integral_swap hH_int
    _ = ∫ p : E × E, charFun (stdGaussian E) ((t * s) • (p.1 - p.2)) ∂(ν.prod ν) := by
        congr 1; ext p; rw [charFun_apply]; congr 1; ext z
        simp [H, inner_smul_right, real_inner_comm]
    _ = ∫ p : E × E,
          Complex.ofRealCLM (Real.exp (-(t ^ 2 * s ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2))) ∂(ν.prod ν) := by
        congr 1; ext p; rw [ProbabilityTheory.charFun_stdGaussian]
        have hn : ‖(t * s) • (p.1 - p.2)‖ ^ 2 = t ^ 2 * s ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
        rw [show (-((‖(t * s) • (p.1 - p.2)‖ : ℂ) ^ 2) / 2 : ℂ) =
          (((-(t ^ 2 * s ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) : ℝ) : ℂ) by
          rw [← Complex.ofReal_pow, hn]; push_cast; ring, ← Complex.ofReal_exp]; rfl

/-- For any probabilistically isotropic measure $\nu$ on $E$, two independent draws $Y, Y' \sim \nu$
satisfy $\mathbb{E}[\langle Y, Y'\rangle^2] = \dim_{\mathbb{R}} E$. -/
theorem IsProbIsotropicMeasure.integral_inner_sq_prod {ν : Measure E}
    (hν : IsProbIsotropicMeasure ν) :
    ∫ p : E × E, ⟪p.1, p.2⟫ ^ 2 ∂(ν.prod ν) = (Module.finrank ℝ E : ℝ) := by
  have := hν.isProbabilityMeasure
  have hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    simpa [ENNReal.toReal_ofNat] using
      (integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top).mpr
        hν.memLp_two_id
  have hprod : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫ ^ 2) (ν.prod ν) :=
    (hsq.mul_prod hsq).mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p.1 p.2) 2).trans_eq
        (mul_pow _ _ _))
  rw [integral_prod _ hprod]
  calc ∫ y : E, (∫ y' : E, ⟪y, y'⟫ ^ 2 ∂ν) ∂ν
      = ∫ y : E, (∫ y' : E, ⟪y', y⟫ ^ 2 ∂ν) ∂ν := by
        congr 1; ext y; congr 1; ext y'; rw [real_inner_comm]
    _ = (Module.finrank ℝ E : ℝ) := by simp_rw [hν.2.2, hν.integral_norm_sq]

omit [BorelSpace E] in
private lemma integral_norm_sq_charFun_sub_cexp_stdGaussian_le [BorelSpace E] [Nontrivial E]
    {ν : Measure E} (hν : IsProbIsotropicMeasure ν) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : ℝ) :
    ∫ z : E,
      ‖charFun ν ((t * (Real.sqrt (Module.finrank ℝ E))⁻¹) • z) -
        Complex.exp (-(t ^ 2 / 2))‖ ^ 2 ∂(stdGaussian E) ≤
      9 * t ^ 2 * ε +
        4 * ν.real {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|} +
        1 / (9 * (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
  have := hν.isProbabilityMeasure
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set s : ℝ := (Real.sqrt d)⁻¹
  have hs_sq : s ^ 2 = d⁻¹ := by rw [inv_pow, Real.sq_sqrt hd_pos.le]
  set p := ν.real {y : E | ε ≤ |‖y‖ / Real.sqrt d - 1|}
  set c := Real.exp (-(t ^ 2 / 2))
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsub_prob : ν.real {y : E | 3 * ε ≤ |‖y‖ ^ 2 / d - 1|} ≤ p := by
    refine measureReal_mono (fun y hy ↦ ?_) (measure_ne_top ν _)
    by_contra hlt
    have hlt' : |‖y‖ / Real.sqrt d - 1| < ε := lt_of_not_ge hlt
    set r := ‖y‖ / Real.sqrt d
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hr2 : r ^ 2 = ‖y‖ ^ 2 / d := by dsimp [r]; rw [div_pow, Real.sq_sqrt hd_pos.le]
    have hr3 : |r + 1| < 3 := by rw [abs_of_nonneg (by linarith)]; linarith [(abs_lt.mp hlt').2]
    have hprod : |‖y‖ ^ 2 / d - 1| < 3 * ε := by
      calc |‖y‖ ^ 2 / d - 1|
          = |r - 1| * |r + 1| := by rw [← hr2, ← abs_mul]; congr 1; ring
        _ < ε * 3 := mul_lt_mul'' hlt' hr3 (abs_nonneg _) (abs_nonneg _)
        _ = 3 * ε := mul_comm _ _
    linarith [show 3 * ε ≤ |‖y‖ ^ 2 / d - 1| from hy]
  have hI1 : |(∫ y : E, Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) ∂ν) - c| ≤
      (t ^ 2 / 2) * (3 * ε) + p := by
    rw [show (fun y : E ↦ Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2))) =
      fun y : E ↦ Real.exp (-(t ^ 2 / 2) * (‖y‖ ^ 2 / d)) by ext y; congr 1; rw [hs_sq]; ring]
    exact (abs_integral_exp_neg_sub_le (η := 3 * ε) (by fun_prop) (fun _ ↦ by positivity)
      (by positivity) (by positivity)).trans (add_le_add le_rfl hsub_prob)
  have hI2 : |(∫ q : E × E, Real.exp (-(t ^ 2 * s ^ 2 * ‖q.1 - q.2‖ ^ 2 / 2)) ∂(ν.prod ν)) -
      c ^ 2| ≤ 6 * t ^ 2 * ε + 2 * p + 1 / (9 * d * ε ^ 2) := by
    rw [show c ^ 2 = Real.exp (-t ^ 2) by rw [sq, ← Real.exp_add]; congr 1; ring,
      show (fun q : E × E ↦ Real.exp (-(t ^ 2 * s ^ 2 * ‖q.1 - q.2‖ ^ 2 / 2))) =
        fun q : E × E ↦ Real.exp (-t ^ 2 * (‖q.1 - q.2‖ ^ 2 / (2 * d))) by
        ext q; congr 1; rw [hs_sq]; ring]
    have hb1 := abs_integral_exp_neg_sub_le (P := ν.prod ν)
      (f := fun q : E × E ↦ ‖q.1 - q.2‖ ^ 2 / (2 * d)) (by fun_prop) (fun _ ↦ by positivity)
      (c := t ^ 2) (η := 6 * ε) (sq_nonneg t) (by positivity)
    set A : Set E := {y : E | 3 * ε ≤ |‖y‖ ^ 2 / d - 1|}
    set B : Set (E × E) := {q : E × E | 3 * ε ≤ |⟪q.1, q.2⟫ / d|}
    have hinc : {q : E × E | 6 * ε ≤ |‖q.1 - q.2‖ ^ 2 / (2 * d) - 1|} ⊆
        (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ A) ∪ B := fun q hq ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or, A, B,
        Set.mem_ofPred_eq, not_le] at hnot
      rcases hnot with ⟨⟨h1, h2⟩, h3⟩
      have htri : |‖q.1 - q.2‖ ^ 2 / (2 * d) - 1| < 6 * ε := by
        rw [show ‖q.1 - q.2‖ ^ 2 / (2 * d) - 1 =
          (‖q.1‖ ^ 2 / d - 1) / 2 + (‖q.2‖ ^ 2 / d - 1) / 2 - ⟪q.1, q.2⟫ / d by
          rw [norm_sub_sq_real]; field_simp; ring]
        calc |(‖q.1‖ ^ 2 / d - 1) / 2 + (‖q.2‖ ^ 2 / d - 1) / 2 - ⟪q.1, q.2⟫ / d|
            ≤ |(‖q.1‖ ^ 2 / d - 1) / 2 + (‖q.2‖ ^ 2 / d - 1) / 2| + |⟪q.1, q.2⟫ / d| :=
              abs_sub _ _
          _ ≤ |(‖q.1‖ ^ 2 / d - 1) / 2| + |(‖q.2‖ ^ 2 / d - 1) / 2| + |⟪q.1, q.2⟫ / d| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |‖q.1‖ ^ 2 / d - 1| / 2 + |‖q.2‖ ^ 2 / d - 1| / 2 + |⟪q.1, q.2⟫ / d| := by
              simp [abs_div, abs_of_pos hd_pos]
          _ < 6 * ε := by linarith
      linarith [show 6 * ε ≤ |‖q.1 - q.2‖ ^ 2 / (2 * d) - 1| from hq]
    have hB_le : (ν.prod ν).real B ≤ 1 / (9 * d * ε ^ 2) := by
      have hB_eq : B = {q : E × E | (3 * ε) ^ 2 ≤ (⟪q.1, q.2⟫ / d) ^ 2} := by
        ext q; simp only [B, Set.mem_ofPred_eq]
        exact (sq_le_sq.trans (by rw [abs_of_pos (by positivity)])).symm
      have hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
        simpa [ENNReal.toReal_ofNat] using
          (integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero
            ENNReal.ofNat_ne_top).mpr hν.memLp_two_id
      have hint_ip : Integrable (fun q : E × E ↦ (⟪q.1, q.2⟫ / d) ^ 2) (ν.prod ν) :=
        ((hsq.mul_prod hsq).const_mul (d ^ 2)⁻¹).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun q ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, div_eq_inv_mul, ← sq_abs ⟪q.1, q.2⟫]
            exact mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
                (mul_pow _ _ _)) (by positivity))
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun q : E × E ↦ sq_nonneg (⟪q.1, q.2⟫ / d))
        hint_ip ((3 * ε) ^ 2)
      have hint_val : ∫ q : E × E, (⟪q.1, q.2⟫ / d) ^ 2 ∂(ν.prod ν) = 1 / d := by
        simp_rw [div_pow, div_eq_mul_inv, integral_mul_const, hν.integral_inner_sq_prod,
          show (Module.finrank ℝ E : ℝ) = d from rfl]
        field_simp
      rw [hB_eq]; rw [hint_val] at hmarkov; rw [le_div_iff₀ (by positivity)]
      calc (ν.prod ν).real {q : E × E | (3 * ε) ^ 2 ≤ (⟪q.1, q.2⟫ / d) ^ 2} * (9 * d * ε ^ 2)
          = d * ((3 * ε) ^ 2 *
              (ν.prod ν).real {q : E × E | (3 * ε) ^ 2 ≤ (⟪q.1, q.2⟫ / d) ^ 2}) := by ring
        _ ≤ d * (1 / d) := mul_le_mul_of_nonneg_left hmarkov hd_pos.le
        _ = 1 := mul_one_div_cancel hd_pos.ne'
    have hm1 := measureReal_mono hinc (measure_ne_top (ν.prod ν) _)
    have hm2 := measureReal_union_le (μ := ν.prod ν) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ A)) B
    have hm3 := measureReal_union_le (μ := ν.prod ν) (A ×ˢ Set.univ) (Set.univ ×ˢ A)
    have hp1 : (ν.prod ν).real (A ×ˢ Set.univ) = ν.real A := by
      simp [Measure.real, Measure.prod_prod, measure_univ]
    have hp2 : (ν.prod ν).real (Set.univ ×ˢ A) = ν.real A := by
      simp [Measure.real, Measure.prod_prod, measure_univ]
    linarith
  have hexpand :
      ∫ z : E, ‖charFun ν ((t * s) • z) - (c : ℂ)‖ ^ 2 ∂(stdGaussian E) =
        (∫ q : E × E, Real.exp (-(t ^ 2 * s ^ 2 * ‖q.1 - q.2‖ ^ 2 / 2)) ∂(ν.prod ν)) -
          2 * c * (∫ y : E, Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) ∂ν) + c ^ 2 := by
    let g : E → ℂ := fun z ↦ charFun ν ((t * s) • z)
    have hg_cont : Continuous g := continuous_charFun.comp (by fun_prop)
    have hg_int : Integrable g (stdGaussian E) :=
      (integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ norm_charFun_le_one _)
    have hg2_int : Integrable (fun z ↦ ‖g z‖ ^ 2) (stdGaussian E) :=
      (integrable_const (1 : ℝ)).mono' (hg_cont.norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
    have hre_int : Integrable (fun z ↦ (g z).re) (stdGaussian E) :=
      Complex.reCLM.integrable_comp hg_int
    have hdiff_int : Integrable (fun z ↦ ‖g z‖ ^ 2 - 2 * c * (g z).re) (stdGaussian E) :=
      hg2_int.sub (hre_int.const_mul (2 * c))
    have hexp_int : Integrable (fun y ↦ Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2))) ν :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hre_val : ∫ z : E, (g z).re ∂(stdGaussian E) =
        ∫ y : E, Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) ∂ν := by
      have h1 : Complex.reCLM (∫ z : E, g z ∂(stdGaussian E)) =
          ∫ z : E, Complex.reCLM (g z) ∂(stdGaussian E) :=
        (Complex.reCLM.integral_comp_comm hg_int).symm
      change ∫ z : E, Complex.reCLM (g z) ∂(stdGaussian E) = _
      rw [← h1, show g = fun z ↦ charFun ν ((t * s) • z) from rfl,
        integral_charFun_smul_stdGaussian]
      change (∫ y : E, Complex.ofRealCLM (Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2))) ∂ν).re = _
      rw [Complex.ofRealCLM.integral_comp_comm hexp_int]; rfl
    have hpt (z : E) : ‖g z - (c : ℂ)‖ ^ 2 = (‖g z‖ ^ 2 - 2 * c * (g z).re) + c ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    calc ∫ z : E, ‖g z - (c : ℂ)‖ ^ 2 ∂(stdGaussian E)
        = ∫ z : E, ((‖g z‖ ^ 2 - 2 * c * (g z).re) + c ^ 2) ∂(stdGaussian E) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (∫ z : E, (‖g z‖ ^ 2 - 2 * c * (g z).re) ∂(stdGaussian E)) + c ^ 2 := by
          rw [integral_add hdiff_int (integrable_const (c ^ 2)), integral_const, probReal_univ,
            one_smul]
      _ = (∫ q : E × E, Real.exp (-(t ^ 2 * s ^ 2 * ‖q.1 - q.2‖ ^ 2 / 2)) ∂(ν.prod ν)) -
            2 * c * (∫ y : E, Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) ∂ν) + c ^ 2 := by
          rw [integral_sub hg2_int (hre_int.const_mul (2 * c)), integral_const_mul,
            integral_norm_sq_charFun_smul_stdGaussian, hre_val]
  rw [cexp_neg_half_sq, show ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) = (c : ℂ) from rfl, hexpand]
  set J1 := ∫ y : E, Real.exp (-(t ^ 2 * s ^ 2 * ‖y‖ ^ 2 / 2)) ∂ν
  set J2 := ∫ q : E × E, Real.exp (-(t ^ 2 * s ^ 2 * ‖q.1 - q.2‖ ^ 2 / 2)) ∂(ν.prod ν)
  have h2' : J2 - c ^ 2 ≤ 6 * t ^ 2 * ε + 2 * p + 1 / (9 * d * ε ^ 2) := (abs_le.mp hI2).2
  have h1'' : -2 * c * (J1 - c) ≤ 2 * ((t ^ 2 / 2) * (3 * ε) + p) := by
    calc -2 * c * (J1 - c) ≤ |-2 * c * (J1 - c)| := le_abs_self _
      _ = (2 * c) * |J1 - c| := by
          rw [show -2 * c * (J1 - c) = -(2 * c) * (J1 - c) by ring, abs_mul, abs_neg,
            abs_of_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))]
      _ ≤ 2 * ((t ^ 2 / 2) * (3 * ε) + p) :=
          mul_le_mul (by linarith) hI1 (abs_nonneg _) zero_le_two
  linarith

end GaussianAverage

/-! ### 4. Transfer to the Uniform Sphere Measure and Non-Asymptotic Sudakov Bound -/

section SphereTransfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_sq_norm_sq_sub_dim_stdGaussian :
    Integrable (fun z : E ↦ (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2) (stdGaussian E) ∧
      ∫ z : E, (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 ∂(stdGaussian E) =
        2 * (Module.finrank ℝ E : ℝ) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hmean : ∫ z : E, ‖z‖ ^ 2 ∂(stdGaussian E) = d :=
    (isProbIsotropicMeasure_stdGaussian E).integral_norm_sq
  have hmem2_sq : MemLp (fun z : E ↦ ‖z‖ ^ 2) 2 (stdGaussian E) := by
    rw [← integrable_norm_rpow_iff (by fun_prop) two_ne_zero ENNReal.ofNat_ne_top]
    refine ((isLogConcaveMeasure_stdGaussian E).integrable_norm_pow 4).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [ENNReal.toReal_ofNat, show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring]
  refine ⟨(hmem2_sq.sub (memLp_const d)).integrable_sq, ?_⟩
  have hv := ProbabilityTheory.variance_norm_sq_linearMap_stdGaussian (LinearMap.id : E →ₗ[ℝ] E)
  rw [variance_eq_integral (by fun_prop)] at hv
  simpa [LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.hsNormSq_id, hmean] using hv

/-- Radial concentration of $\mathrm{stdGaussian}(E)$ around $\sqrt{\dim E}$:
$\mathbb{E}|1 - \|G\| / \sqrt{\dim E}| \le \sqrt{2 / \dim E}$. -/
theorem integral_abs_one_sub_norm_div_sqrt_stdGaussian_le [Nontrivial E] :
    ∫ z : E, |1 - ‖z‖ / Real.sqrt (Module.finrank ℝ E)| ∂(stdGaussian E) ≤
      Real.sqrt (2 / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  rcases integral_sq_norm_sq_sub_dim_stdGaussian (E := E) with ⟨hsub2, hvar⟩
  rw [show (Module.finrank ℝ E : ℝ) = d from rfl] at hsub2 hvar
  have hint_diff_sq : Integrable (fun z : E ↦ (|‖z‖ ^ 2 - d| / d) ^ 2) (stdGaussian E) :=
    (hsub2.const_mul (d ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp; rw [div_pow, sq_abs, div_eq_inv_mul])
  have hint_diff : Integrable (fun z : E ↦ |‖z‖ ^ 2 - d| / d) (stdGaussian E) :=
    (((isLogConcaveMeasure_stdGaussian E).integrable_norm_pow 2).sub
      (integrable_const d)).abs.div_const d
  have hint_lhs : Integrable (fun z : E ↦ |1 - ‖z‖ / Real.sqrt d|) (stdGaussian E) :=
    hint_diff.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_one_sub_norm_div_sqrt_le hd_pos z)
  calc ∫ z : E, |1 - ‖z‖ / Real.sqrt d| ∂(stdGaussian E)
      ≤ ∫ z : E, |‖z‖ ^ 2 - d| / d ∂(stdGaussian E) :=
        integral_mono hint_lhs hint_diff (abs_one_sub_norm_div_sqrt_le hd_pos)
    _ ≤ Real.sqrt (∫ z : E, (|‖z‖ ^ 2 - d| / d) ^ 2 ∂(stdGaussian E)) :=
        integral_le_sqrt_integral_sq (fun _ ↦ by positivity) hint_diff hint_diff_sq
    _ = Real.sqrt (2 / d) := by
        congr 1
        calc ∫ z : E, (|‖z‖ ^ 2 - d| / d) ^ 2 ∂(stdGaussian E)
            = (d ^ 2)⁻¹ * ∫ z : E, (‖z‖ ^ 2 - d) ^ 2 ∂(stdGaussian E) := by
              rw [← integral_const_mul]; congr 1; ext z; rw [div_pow, sq_abs, div_eq_inv_mul]
          _ = 2 / d := by rw [hvar]; field_simp

/-- **Sphere-averaged characteristic function bound**: for a probabilistically isotropic measure
$\nu$ on a nontrivial space $E$ of dimension $d = \dim_{\mathbb{R}} E$, the $L^1(S(E), \sigma)$
distance of $\widehat{(\langle v, \cdot\rangle_{\#}\nu)}(t)$ from $e^{-t^2/2}$ is controlled by the
thin-shell tail probability. -/
theorem IsProbIsotropicMeasure.integral_sphere_norm_charFun_sub_cexp_le [Nontrivial E]
    {ν : Measure E} (hν : IsProbIsotropicMeasure ν) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : ℝ) :
    ∫ v : Metric.sphere (0 : E) 1,
      ‖charFun (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) t - Complex.exp (-(t ^ 2 / 2))‖
      ∂TauCeti.Probability.uniformSphereMeasure E ≤
      |t| * Real.sqrt (2 / (Module.finrank ℝ E : ℝ)) +
        Real.sqrt (9 * t ^ 2 * ε +
          4 * ν.real {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|} +
          1 / (9 * (Module.finrank ℝ E : ℝ) * ε ^ 2)) := by
  have := hν.isProbabilityMeasure
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : E)
  let e₀ : Metric.sphere (0 : E) 1 :=
    ⟨‖w₀‖⁻¹ • w₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]⟩
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set s : ℝ := (Real.sqrt d)⁻¹
  rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e₀,
    integral_map (TauCeti.measurable_sphereDirection e₀).aemeasurable (by
      have hc : Continuous (fun v : Metric.sphere (0 : E) 1 ↦
          ‖charFun ν (t • (v : E)) - Complex.exp (-(t ^ 2 / 2))‖) :=
        ((continuous_charFun.comp (continuous_const.smul continuous_subtype_val)).sub
          continuous_const).norm
      simpa only [charFun_map_inner_eq] using hc.aestronglyMeasurable)]
  have hnorm_dir (z : E) :
      ‖(TauCeti.sphereDirection e₀ z : E) - s • z‖ = |1 - ‖z‖ / Real.sqrt d| := by
    have hz := (TauCeti.norm_smul_sphereDirection e₀ z).symm
    have hsmul : (TauCeti.sphereDirection e₀ z : E) - s • z =
        (1 - s * ‖z‖) • (TauCeti.sphereDirection e₀ z : E) := by
      calc (TauCeti.sphereDirection e₀ z : E) - s • z
          = (1 : ℝ) • (TauCeti.sphereDirection e₀ z : E) -
              s • (‖z‖ • (TauCeti.sphereDirection e₀ z : E)) := by rw [one_smul, ← hz]
        _ = (1 - s * ‖z‖) • (TauCeti.sphereDirection e₀ z : E) := by rw [smul_smul, sub_smul]
    rw [hsmul, norm_smul, norm_eq_of_mem_sphere (TauCeti.sphereDirection e₀ z), mul_one,
      Real.norm_eq_abs, div_eq_inv_mul]
  let f₁ : E → ℝ := fun z ↦ |t| * |1 - ‖z‖ / Real.sqrt d|
  let f₂ : E → ℝ := fun z ↦ ‖charFun ν ((t * s) • z) - Complex.exp (-(t ^ 2 / 2))‖
  have hf₂_le2 (z : E) : f₂ z ≤ 2 :=
    ((norm_sub_le _ _).trans
      (add_le_add (norm_charFun_le_one _) (norm_cexp_neg_half_sq_le_one t))).trans_eq
      (by norm_num)
  have hf₁_int : Integrable f₁ (stdGaussian E) :=
    ((integrable_const (1 : ℝ)).sub
      ((isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure.integrable_id.norm.div_const
        (Real.sqrt d))).abs.const_mul |t|
  have hf₂_cont : Continuous f₂ :=
    ((continuous_charFun.comp (by fun_prop)).sub continuous_const).norm
  have hf₂_int : Integrable f₂ (stdGaussian E) :=
    (integrable_const (2 : ℝ)).mono' hf₂_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf₂_le2 z)
  have hf₂_sq_int : Integrable (fun z ↦ f₂ z ^ 2) (stdGaussian E) :=
    (integrable_const (4 : ℝ)).mono' (hf₂_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hf₂_le2 z, norm_nonneg (charFun ν ((t * s) • z) - Complex.exp (-(t ^ 2 / 2)))])
  have hpt_le (z : E) :
      ‖charFun (ν.map (fun y : E ↦ ⟪(TauCeti.sphereDirection e₀ z : E), y⟫)) t -
        Complex.exp (-(t ^ 2 / 2))‖ ≤ f₁ z + f₂ z := by
    calc ‖charFun (ν.map (fun y : E ↦ ⟪(TauCeti.sphereDirection e₀ z : E), y⟫)) t -
            Complex.exp (-(t ^ 2 / 2))‖
        ≤ ‖charFun (ν.map (fun y : E ↦ ⟪(TauCeti.sphereDirection e₀ z : E), y⟫)) t -
            charFun (ν.map (fun y : E ↦ ⟪s • z, y⟫)) t‖ +
          ‖charFun (ν.map (fun y : E ↦ ⟪s • z, y⟫)) t - Complex.exp (-(t ^ 2 / 2))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |t| * ‖(TauCeti.sphereDirection e₀ z : E) - s • z‖ + f₂ z :=
          add_le_add (hν.norm_charFun_map_inner_sub_le _ _ t)
            (by rw [charFun_map_inner_eq, smul_smul])
      _ = f₁ z + f₂ z := by dsimp [f₁]; rw [hnorm_dir]
  have hlhs_int : Integrable
      (fun z : E ↦
        ‖charFun (ν.map (fun y : E ↦ ⟪(TauCeti.sphereDirection e₀ z : E), y⟫)) t -
          Complex.exp (-(t ^ 2 / 2))‖) (stdGaussian E) := by
    refine (hf₁_int.add hf₂_int).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hm : Measurable (fun z : E ↦
          ‖charFun ν (t • (TauCeti.sphereDirection e₀ z : E)) - Complex.exp (-(t ^ 2 / 2))‖) :=
        (((continuous_charFun.comp (continuous_const.smul continuous_id)).sub
          continuous_const).norm.measurable).comp
          (measurable_subtype_coe.comp (TauCeti.measurable_sphereDirection e₀))
      simpa only [charFun_map_inner_eq] using hm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_le z
  calc ∫ z : E,
        ‖charFun (ν.map (fun y : E ↦ ⟪(TauCeti.sphereDirection e₀ z : E), y⟫)) t -
          Complex.exp (-(t ^ 2 / 2))‖ ∂(stdGaussian E)
      ≤ ∫ z : E, (f₁ z + f₂ z) ∂(stdGaussian E) :=
        integral_mono hlhs_int (hf₁_int.add hf₂_int) hpt_le
    _ = |t| * (∫ z : E, |1 - ‖z‖ / Real.sqrt d| ∂(stdGaussian E)) +
          ∫ z : E, f₂ z ∂(stdGaussian E) := by
        rw [integral_add hf₁_int hf₂_int, integral_const_mul]
    _ ≤ |t| * Real.sqrt (2 / d) + Real.sqrt (∫ z : E, f₂ z ^ 2 ∂(stdGaussian E)) :=
        add_le_add (mul_le_mul_of_nonneg_left integral_abs_one_sub_norm_div_sqrt_stdGaussian_le
          (abs_nonneg t))
          (integral_le_sqrt_integral_sq (fun _ ↦ norm_nonneg _) hf₂_int hf₂_sq_int)
    _ ≤ |t| * Real.sqrt (2 / d) +
          Real.sqrt (9 * t ^ 2 * ε + 4 * ν.real {y : E | ε ≤ |‖y‖ / Real.sqrt d - 1|} +
            1 / (9 * d * ε ^ 2)) :=
        add_le_add le_rfl (Real.sqrt_le_sqrt
          (integral_norm_sq_charFun_sub_cexp_stdGaussian_le hν hε0 hε1 t))

/-- For any Borel probability measure $\nu$ on $E$ and target Borel measure $\rho$ on $\mathbb{R}$,
the directional Kolmogorov–Smirnov functional
$v \mapsto D_{\mathrm{KS}}((\langle v, \cdot\rangle_{\#}\nu), \rho)$ is Borel measurable on the
unit sphere $S(E)$. -/
theorem measurable_kolmogorovSmirnovDist_map_inner (ν : Measure E) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) :
    Measurable fun v : Metric.sphere (0 : E) 1 ↦
      kolmogorovSmirnovDist (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) ρ := by
  simp_rw [kolmogorovSmirnovDist_eq_sSup_rat, sSup_range]
  refine Measurable.iSup fun q : ℚ ↦ ?_
  have hset : MeasurableSet {p : Metric.sphere (0 : E) 1 × E | ⟪(p.1 : E), p.2⟫ ≤ (q : ℝ)} :=
    measurableSet_le (continuous_inner.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
      measurable_const
  have hlin : Measurable fun v : Metric.sphere (0 : E) 1 ↦
      ∫⁻ y : E, ({p : Metric.sphere (0 : E) 1 × E | ⟪(p.1 : E), p.2⟫ ≤ (q : ℝ)}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν :=
    (measurable_const.indicator hset).lintegral_prod_right'
  have hcdf_eq (v : Metric.sphere (0 : E) 1) :
      cdf (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) (q : ℝ) =
        (∫⁻ y : E, ({p : Metric.sphere (0 : E) 1 × E | ⟪(p.1 : E), p.2⟫ ≤ (q : ℝ)}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν).toReal := by
    have hm_v : Measurable (fun y : E ↦ ⟪(v : E), y⟫) := by fun_prop
    have : IsProbabilityMeasure (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) :=
      (Measure.isProbabilityMeasure_map_iff hm_v.aemeasurable).mpr inferInstance
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hm_v measurableSet_Iic]
    congr 1; symm
    calc (∫⁻ y : E,
            ({p : Metric.sphere (0 : E) 1 × E | ⟪(p.1 : E), p.2⟫ ≤ (q : ℝ)}).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν)
        = ∫⁻ y : E, ({y : E | ⟪(v : E), y⟫ ≤ (q : ℝ)}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) y ∂ν :=
          lintegral_congr fun y ↦ by by_cases hy : ⟪(v : E), y⟫ ≤ (q : ℝ) <;> simp [hy]
      _ = ν ((fun y : E ↦ ⟪(v : E), y⟫) ⁻¹' Set.Iic (q : ℝ)) := by
          have hsec : MeasurableSet {y : E | ⟪(v : E), y⟫ ≤ (q : ℝ)} := hm_v measurableSet_Iic
          rw [lintegral_indicator hsec, lintegral_const, Measure.restrict_apply_univ, one_mul]; rfl
  simp_rw [hcdf_eq]
  exact continuous_abs.measurable.comp (hlin.ennreal_toReal.sub measurable_const)

/-- **Non-asymptotic sphere-averaged Sudakov inequality**: for any probabilistically isotropic
measure $\nu$ on a nontrivial space $E$ of dimension $d = \dim_{\mathbb{R}} E$, any
$\varepsilon \in (0, 1]$, and any frequencies $0 < \delta \le T$, the sphere-averaged
Kolmogorov–Smirnov distance from $\mathcal{N}(0, 1)$ is explicitly bounded by $\delta$, $T$, $d$,
and the thin-shell tail $\nu(\{|\|y\|/\sqrt{d} - 1| \ge \varepsilon\})$. -/
theorem IsProbIsotropicMeasure.sphereAverage_kolmogorovSmirnovDist_le [Nontrivial E]
    {ν : Measure E} (hν : IsProbIsotropicMeasure ν) {ε δ T : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∫ v : Metric.sphere (0 : E) 1,
      kolmogorovSmirnovDist (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) (gaussianReal 0 1)
      ∂TauCeti.Probability.uniformSphereMeasure E ≤
      2 / Real.pi * δ ^ 2 +
        2 * T / (Real.pi * δ) *
          (T * Real.sqrt (2 / (Module.finrank ℝ E : ℝ)) +
            Real.sqrt (9 * T ^ 2 * ε +
              4 * ν.real {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|} +
              1 / (9 * (Module.finrank ℝ E : ℝ) * ε ^ 2))) +
        24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) := by
  have := hν.isProbabilityMeasure
  have hT : 0 < T := hδ.trans_le hδT
  set σ := TauCeti.Probability.uniformSphereMeasure E
  let Ψ : Metric.sphere (0 : E) 1 → ℝ → ℝ :=
    fun v t ↦ ‖charFun ν (t • (v : E)) - Complex.exp (-(t ^ 2 / 2))‖
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    ((continuous_charFun.comp (continuous_snd.smul
      (continuous_subtype_val.comp continuous_fst))).sub
      (Complex.continuous_exp.comp (by fun_prop))).norm
  have hΨ_le2 (v : Metric.sphere (0 : E) 1) (t : ℝ) : Ψ v t ≤ 2 :=
    ((norm_sub_le _ _).trans
      (add_le_add (norm_charFun_le_one _) (norm_cexp_neg_half_sq_le_one t))).trans_eq (by norm_num)
  have hks_pt (v : Metric.sphere (0 : E) 1) :
      kolmogorovSmirnovDist (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) (gaussianReal 0 1) ≤
        2 / Real.pi * δ ^ 2 + 2 / (Real.pi * δ) * (∫ t in Set.Ioc δ T, Ψ v t) +
          24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) := by
    let ν_v := ν.map (fun y : E ↦ ⟪(v : E), y⟫)
    have : IsProbabilityMeasure ν_v :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hν.isProbabilityMeasure
    have hsmall (t : ℝ) : ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ ≤ t ^ 2 :=
      hν.norm_charFun_map_inner_sub_cexp_le (norm_eq_of_mem_sphere v) t
    have hfinT : volume (Set.Ioc 0 T) < ⊤ := by simp
    have hint_Ioc : IntegrableOn
        (fun t : ℝ ↦ ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
      have hc : ContinuousOn
          (fun t : ℝ ↦ ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) :=
        ((continuous_charFun.sub (Complex.continuous_exp.comp (by fun_prop))).norm.continuousOn).div
          continuousOn_id fun _ ht ↦ ht.1.ne'
      refine (integrableOn_const (C := T) (hs := hfinT.ne)).mono'
        (hc.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
      exact (div_le_div_of_nonneg_right (hsmall t) ht.1.le).trans
        (by rw [sq, mul_div_cancel_right₀ _ ht.1.ne']; exact ht.2)
    have hesseen : kolmogorovSmirnovDist ν_v (gaussianReal 0 1) ≤
        2 / Real.pi * (∫ t in Set.Ioc 0 T, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t) +
          24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) :=
      kolmogorovSmirnovDist_le_iff.mpr fun x ↦
        ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le ν_v hT hint_Ioc x
    have hsplit : ∫ t in Set.Ioc 0 T, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t =
        (∫ t in Set.Ioc 0 δ, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t) +
          ∫ t in Set.Ioc δ T, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hδ.le hδT,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right hδT))
          (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left hδ.le))]
    have hfinδ : volume (Set.Ioc 0 δ) < ⊤ := by simp
    have hpart1 : ∫ t in Set.Ioc 0 δ, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        δ ^ 2 := by
      calc ∫ t in Set.Ioc 0 δ, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t
          ≤ ∫ _ in Set.Ioc 0 δ, δ :=
            setIntegral_mono_on (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right hδT))
              (integrableOn_const (C := δ) (hs := hfinδ.ne)) measurableSet_Ioc fun t ht ↦
                (div_le_div_of_nonneg_right (hsmall t) ht.1.le).trans
                  (by rw [sq, mul_div_cancel_right₀ _ ht.1.ne']; exact ht.2)
        _ = δ ^ 2 := by simp [Real.volume_real_Ioc_of_le hδ.le, sq]
    have hfinδT : volume (Set.Ioc δ T) < ⊤ := by simp
    have hΨv_int : IntegrableOn (Ψ v) (Set.Ioc δ T) :=
      (integrableOn_const (C := (2 : ℝ)) (hs := hfinδT.ne)).mono'
        ((hΨ_cont.comp (Continuous.prodMk_right v)).continuousOn.aestronglyMeasurable
          measurableSet_Ioc)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg (charFun ν (t • (v : E)) - _))]
          exact hΨ_le2 v t)
    have hpart2 : ∫ t in Set.Ioc δ T, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        δ⁻¹ * ∫ t in Set.Ioc δ T, Ψ v t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left hδ.le))
        (hΨv_int.const_mul δ⁻¹) measurableSet_Ioc fun t ht ↦ ?_
      rw [show ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ = Ψ v t by
        simp [ν_v, Ψ, charFun_map_inner_eq], div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht.1.le) (norm_nonneg _)
    have hcomb : 2 / Real.pi *
        (∫ t in Set.Ioc 0 T, ‖charFun ν_v t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
        2 / Real.pi * (δ ^ 2 + δ⁻¹ * ∫ t in Set.Ioc δ T, Ψ v t) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
    calc kolmogorovSmirnovDist ν_v (gaussianReal 0 1)
        ≤ 2 / Real.pi * (δ ^ 2 + δ⁻¹ * ∫ t in Set.Ioc δ T, Ψ v t) +
            24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) :=
          hesseen.trans (add_le_add hcomb le_rfl)
      _ = 2 / Real.pi * δ ^ 2 + 2 / (Real.pi * δ) * (∫ t in Set.Ioc δ T, Ψ v t) +
            24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) := by field_simp
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc δ T)) := ⟨by simp⟩
  have hΨ_prod_int : Integrable (Function.uncurry Ψ) (σ.prod (volume.restrict (Set.Ioc δ T))) :=
    (integrable_const (2 : ℝ)).mono' hΨ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (norm_nonneg _)]
        exact hΨ_le2 p.1 p.2)
  have hks_int : Integrable
      (fun v : Metric.sphere (0 : E) 1 ↦
        kolmogorovSmirnovDist (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) (gaussianReal 0 1)) σ :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_kolmogorovSmirnovDist_map_inner ν (gaussianReal 0 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
        exact kolmogorovSmirnovDist_le_one _ _)
  have hmid_int : Integrable (fun v : Metric.sphere (0 : E) 1 ↦ ∫ t in Set.Ioc δ T, Ψ v t) σ :=
    hΨ_prod_int.integral_prod_left
  set M := T * Real.sqrt (2 / (Module.finrank ℝ E : ℝ)) +
    Real.sqrt (9 * T ^ 2 * ε +
      4 * ν.real {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|} +
      1 / (9 * (Module.finrank ℝ E : ℝ) * ε ^ 2))
  have hfubini : ∫ v : Metric.sphere (0 : E) 1, (∫ t in Set.Ioc δ T, Ψ v t) ∂σ ≤ T * M := by
    rw [integral_integral_swap hΨ_prod_int]
    have hfin : volume (Set.Ioc δ T) < ⊤ := by simp
    calc ∫ t in Set.Ioc δ T, (∫ v : Metric.sphere (0 : E) 1, Ψ v t ∂σ)
        ≤ ∫ _ in Set.Ioc δ T, M := by
          refine setIntegral_mono_on hΨ_prod_int.integral_prod_right
            (integrableOn_const (C := M) (hs := hfin.ne)) measurableSet_Ioc fun t ht ↦ ?_
          rw [show (∫ v : Metric.sphere (0 : E) 1, Ψ v t ∂σ) =
            ∫ v : Metric.sphere (0 : E) 1,
              ‖charFun (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) t - Complex.exp (-(t ^ 2 / 2))‖ ∂σ by
            congr 1; ext v; simp [Ψ, charFun_map_inner_eq]]
          have ht_pos : 0 < t := hδ.trans ht.1
          have ht_sq : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
          exact (hν.integral_sphere_norm_charFun_sub_cexp_le hε0 hε1 t).trans
            (add_le_add (mul_le_mul_of_nonneg_right (by rw [abs_of_pos ht_pos]; exact ht.2)
              (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt (by nlinarith)))
      _ = (T - δ) * M := by simp [Real.volume_real_Ioc_of_le hδT]
      _ ≤ T * M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set c₁ := 2 / Real.pi * δ ^ 2
  set c₂ := 2 / (Real.pi * δ)
  set c₃ := 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T)
  have h12_int : Integrable (fun v ↦ c₁ + c₂ * ∫ t in Set.Ioc δ T, Ψ v t) σ :=
    (integrable_const c₁).add (hmid_int.const_mul c₂)
  calc ∫ v : Metric.sphere (0 : E) 1,
        kolmogorovSmirnovDist (ν.map (fun y : E ↦ ⟪(v : E), y⟫)) (gaussianReal 0 1) ∂σ
      ≤ ∫ v : Metric.sphere (0 : E) 1, ((c₁ + c₂ * ∫ t in Set.Ioc δ T, Ψ v t) + c₃) ∂σ :=
        integral_mono hks_int (h12_int.add (integrable_const c₃)) hks_pt
    _ = c₁ + c₂ * (∫ v : Metric.sphere (0 : E) 1, (∫ t in Set.Ioc δ T, Ψ v t) ∂σ) + c₃ := by
        rw [integral_add h12_int (integrable_const c₃),
          integral_add (integrable_const c₁) (hmid_int.const_mul c₂),
          integral_const_mul c₂, integral_const c₁, integral_const c₃]
        simp [probReal_univ]
    _ ≤ c₁ + c₂ * (T * M) + c₃ :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfubini (by positivity))) le_rfl
    _ = c₁ + 2 * T / (Real.pi * δ) * M + c₃ := by dsimp [c₂]; ring

end SphereTransfer

/-! ### 5. Sudakov's Thin-Shell Central Limit Theorem -/

/-- **Sudakov's thin-shell central limit theorem (sphere-averaged Kolmogorov–Smirnov form)**:
if $(\mu_n)$ is a sequence of Borel measures on $\mathbb{R}^n$ that are eventually
probabilistically isotropic and satisfy the thin-shell condition
$\mu_n(\{|\|y\|/\sqrt{n} - 1| \ge \varepsilon\}) \to 0$ for every $\varepsilon > 0$, then the
sphere-averaged Kolmogorov–Smirnov distance of the marginals $\langle v, \cdot\rangle_{\#}\mu_n$
from $\mathcal{N}(0, 1)$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_sphereAverage_kolmogorovSmirnovDist_stdNormal
    {μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))}
    (hiso : ∀ᶠ n in atTop, IsProbIsotropicMeasure (μ n))
    (hthin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (μ n).real {y | ε ≤ |‖y‖ / Real.sqrt n - 1|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        kolmogorovSmirnovDist
          ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
          (gaussianReal 0 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 0) := by
  set I : ℕ → ℝ := fun n ↦
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      kolmogorovSmirnovDist
        ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
        (gaussianReal 0 1)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  rw [Metric.tendsto_atTop]; intro η hη
  set T : ℝ := max 2 (96 / (Real.pi * η) + 1)
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by positivity
  have htail_T : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) < η / 4 := by
    have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))
    have hpiT : 96 / η < Real.pi * T := by
      have hgt : 96 / (Real.pi * η) < T :=
        (lt_add_one (96 / (Real.pi * η))).trans_le (le_max_right 2 _)
      have hmul := mul_lt_mul_of_pos_left hgt Real.pi_pos
      rwa [show Real.pi * (96 / (Real.pi * η)) = 96 / η by field_simp] at hmul
    calc 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T)
        ≤ 24 / (Real.pi * T) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ < 24 / (96 / η) := div_lt_div_of_pos_left (by positivity) (by positivity) hpiT
      _ = η / 4 := by field_simp; ring
  set δ : ℝ := min 1 (Real.sqrt (Real.pi * η / 16))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hδT : δ ≤ T := (min_le_left _ _).trans (by linarith)
  have hhead_δ : 2 / Real.pi * δ ^ 2 < η / 4 := by
    have hδ_sq : δ ^ 2 ≤ Real.pi * η / 16 :=
      (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc 2 / Real.pi * δ ^ 2
        ≤ 2 / Real.pi * (Real.pi * η / 16) := mul_le_mul_of_nonneg_left hδ_sq (by positivity)
      _ = η / 8 := by field_simp; ring
      _ < η / 4 := by linarith
  set K : ℝ := 2 * T / (Real.pi * δ)
  have hK_pos : 0 < K := by positivity
  set ε : ℝ := min 1 ((η / (8 * K * T)) ^ 2 / 9)
  have hε0 : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hmid_lim : K * Real.sqrt (9 * T ^ 2 * ε) ≤ η / 8 := by
    have h9 : 9 * T ^ 2 * ε ≤ (η / (8 * K)) ^ 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    calc K * Real.sqrt (9 * T ^ 2 * ε)
        ≤ K * Real.sqrt ((η / (8 * K)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h9) hK_pos.le
      _ = η / 8 := by rw [Real.sqrt_sq (by positivity)]; field_simp
  have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend_mid : Tendsto (fun n : ℕ ↦
      K * (T * Real.sqrt (2 * (n : ℝ)⁻¹) +
        Real.sqrt (9 * T ^ 2 * ε +
          4 * (μ n).real {y | ε ≤ |‖y‖ / Real.sqrt n - 1|} +
          (9 * ε ^ 2)⁻¹ * (n : ℝ)⁻¹)))
      atTop (𝓝 (K * Real.sqrt (9 * T ^ 2 * ε))) := by
    have ht1 : Tendsto (fun n : ℕ ↦ T * Real.sqrt (2 * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using ((htend_inv.const_mul 2).sqrt.const_mul T)
    have ht2a : Tendsto (fun n : ℕ ↦
        9 * T ^ 2 * ε + 4 * (μ n).real {y | ε ≤ |‖y‖ / Real.sqrt n - 1|})
        atTop (𝓝 (9 * T ^ 2 * ε)) := by
      simpa using (tendsto_const_nhds (x := 9 * T ^ 2 * ε)).add ((hthin ε hε0).const_mul 4)
    have ht2b : Tendsto (fun n : ℕ ↦ (9 * ε ^ 2)⁻¹ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend_inv.const_mul (9 * ε ^ 2)⁻¹
    have ht2 := ht2a.add ht2b; rw [add_zero] at ht2
    simpa using (ht1.add ht2.sqrt).const_mul K
  have hev_mid := htend_mid.eventually
    (gt_mem_nhds (show K * Real.sqrt (9 * T ^ 2 * ε) < η / 4 by linarith))
  rcases Filter.eventually_atTop.mp (hiso.and ((eventually_ge_atTop 1).and hev_mid)) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hiso_n, hn1, hmid_n⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn1
  have hb := hiso_n.sphereAverage_kolmogorovSmirnovDist_le hε0 hε1 hδ_pos hδT
  simp only [finrank_euclideanSpace_fin] at hb
  have hrew : K * (T * Real.sqrt (2 / (n : ℝ)) +
      Real.sqrt (9 * T ^ 2 * ε + 4 * (μ n).real {y | ε ≤ |‖y‖ / Real.sqrt n - 1|} +
        1 / (9 * (n : ℝ) * ε ^ 2))) < η / 4 := by
    convert hmid_n using 3
    · rw [div_eq_mul_inv]
    · congr 2; field_simp
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ kolmogorovSmirnovDist_nonneg _ _)]
  linarith

/-- **Sudakov's thin-shell theorem (high-probability normal marginals)**: under eventual
probabilistic isotropy and thin-shell concentration in probability, there exist positive rates
$b_n \to 0$ and measurable subsets $\Theta_n \subseteq S^{n-1}$ of normalized spherical measure at
least $1 - b_n$ on which every marginal $\langle v, \cdot\rangle_{\#}\mu_n$ lies within
Kolmogorov–Smirnov distance $b_n$ of $\mathcal{N}(0, 1)$. -/
theorem exists_sudakov_thinShell_directions
    {μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))}
    (hiso : ∀ᶠ n in atTop, IsProbIsotropicMeasure (μ n))
    (hthin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (μ n).real {y | ε ≤ |‖y‖ / Real.sqrt n - 1|}) atTop (𝓝 0)) :
    ∃ (b : ℕ → ℝ) (Θ : ∀ n : ℕ, Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)),
      (∀ n, 0 < b n) ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ n, MeasurableSet (Θ n)) ∧
      (∀ᶠ n in atTop,
        1 - b n ≤
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (Θ n)) ∧
      ∀ n, ∀ v ∈ Θ n,
        kolmogorovSmirnovDist
          ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
          (gaussianReal 0 1) ≤ b n ∧
        ∀ x : ℝ,
          |cdf ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫)) x -
            cdf (gaussianReal 0 1) x| ≤ b n := by
  classical
  let f : ∀ n : ℕ, Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun n v ↦
    kolmogorovSmirnovDist
      ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫)) (gaussianReal 0 1)
  let σ : ∀ n : ℕ, Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun n ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let m : ℕ → ℝ := fun n ↦ ∫ v, f n v ∂(σ n)
  let b : ℕ → ℝ := fun n ↦ Real.sqrt (m n) + ((n : ℝ) + 1)⁻¹
  let Θ : ∀ n : ℕ, Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun n ↦ if IsProbabilityMeasure (μ n) then {v | f n v ≤ b n} else ∅
  refine ⟨b, Θ, fun _ ↦ add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity),
    ?_, ?_, ?_, ?_⟩
  · have hm := tendsto_sphereAverage_kolmogorovSmirnovDist_stdNormal hiso hthin
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using hm.sqrt.add hinv
  · intro n; dsimp only [Θ]; split_ifs with hp
    · exact measurableSet_le (measurable_kolmogorovSmirnovDist_map_inner (μ n) _) measurable_const
    · exact MeasurableSet.empty
  · filter_upwards [hiso, eventually_ge_atTop 1] with n hiso_n hn1
    have hp : IsProbabilityMeasure (μ n) := hiso_n.isProbabilityMeasure
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn1
    rw [show Θ n = {v | f n v ≤ b n} by simp [Θ, hp]]
    have hf_meas := measurable_kolmogorovSmirnovDist_map_inner (μ n) (gaussianReal 0 1)
    have hf_int : Integrable (f n) (σ n) :=
      (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
          exact kolmogorovSmirnovDist_le_one _ _)
    have hm_nn : 0 ≤ m n := integral_nonneg fun _ ↦ kolmogorovSmirnovDist_nonneg _ _
    have hb_pos : 0 < b n := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ kolmogorovSmirnovDist_nonneg _ _) hf_int (b n)
    have h1 : (σ n).real ({v | f n v ≤ b n})ᶜ ≤ (σ n).real {v | b n ≤ f n v} :=
      measureReal_mono (fun v hv ↦ le_of_not_ge (show ¬ f n v ≤ b n from hv)) (measure_ne_top _ _)
    have hsq : m n ≤ b n ^ 2 := by
      calc m n = (Real.sqrt (m n)) ^ 2 := (Real.sq_sqrt hm_nn).symm
        _ ≤ b n ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (le_add_of_nonneg_right (by positivity)) 2
    have hcompl_le : (σ n).real ({v | f n v ≤ b n})ᶜ ≤ b n :=
      le_of_mul_le_mul_left
        ((mul_le_mul_of_nonneg_left h1 hb_pos.le).trans (hmarkov.trans (hsq.trans_eq (sq _))))
        hb_pos
    have hmeasS : MeasurableSet {v | f n v ≤ b n} := measurableSet_le hf_meas measurable_const
    have hprob_add : (σ n).real {v | f n v ≤ b n} + (σ n).real ({v | f n v ≤ b n})ᶜ = 1 := by
      rw [← measureReal_union (μ := σ n) disjoint_compl_right hmeasS.compl
        (measure_ne_top (σ n) _) (measure_ne_top (σ n) _), Set.union_compl_self, probReal_univ]
    linarith
  · intro n v hv; dsimp only [Θ] at hv; split_ifs at hv with hp
    · exact ⟨hv, fun x ↦ (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ x).trans hv⟩
    · exact False.elim hv

/-- **Sudakov's thin-shell theorem under a quantitative radial concentration sequence $a_n \to 0$**:
if $\mu_n(\{|\|y\|/\sqrt{n} - 1| \ge a_n\}) \le a_n$ eventually for some sequence $a_n \to 0$,
then almost all one-dimensional marginals of $\mu_n$ converge in Kolmogorov–Smirnov distance to
$\mathcal{N}(0, 1)$. -/
theorem sudakov_thinShell_kolmogorovSmirnovDist
    {μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))}
    (hiso : ∀ᶠ n in atTop, IsProbIsotropicMeasure (μ n))
    {a : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, (μ n).real {y | a n ≤ |‖y‖ / Real.sqrt n - 1|} ≤ a n) :
    ∃ (b : ℕ → ℝ) (Θ : ∀ n : ℕ, Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)),
      (∀ n, 0 < b n) ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ n, MeasurableSet (Θ n)) ∧
      (∀ᶠ n in atTop,
        1 - b n ≤
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (Θ n)) ∧
      ∀ n, ∀ v ∈ Θ n,
        kolmogorovSmirnovDist
          ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
          (gaussianReal 0 1) ≤ b n ∧
        ∀ x : ℝ,
          |cdf ((μ n).map (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫)) x -
            cdf (gaussianReal 0 1) x| ≤ b n := by
  refine exists_sudakov_thinShell_directions hiso fun ε hε ↦ ?_
  have hev_le : ∀ᶠ n in atTop, (μ n).real {y | ε ≤ |‖y‖ / Real.sqrt n - 1|} ≤ a n := by
    filter_upwards [hiso, ha, ha0.eventually (gt_mem_nhds hε)] with n hiso_n ha_n hlt_n
    have := hiso_n.isProbabilityMeasure
    exact (measureReal_mono (fun _ hy ↦ hlt_n.le.trans hy) (measure_ne_top _ _)).trans ha_n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha0
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le

/-! ### 6. Positive Gaussian Witness and Scale-Mixture Sharpness Counterexample -/

/-- Chebyshev thin-shell bound for $\mathrm{stdGaussian}(E)$:
$\gamma_E(\{|\|y\|/\sqrt{d} - 1| \ge \varepsilon\}) \le 2 / (\varepsilon^2 d)$. -/
theorem measureReal_thinShell_stdGaussian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian E).real {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|} ≤
      2 / (ε ^ 2 * (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  rcases integral_sq_norm_sq_sub_dim_stdGaussian (E := E) with ⟨hint_sub, hvar⟩
  rw [show (Module.finrank ℝ E : ℝ) = d from rfl] at hint_sub hvar
  have hinc : {y : E | ε ≤ |‖y‖ / Real.sqrt d - 1|} ⊆
      {y : E | (ε * d) ^ 2 ≤ (‖y‖ ^ 2 - d) ^ 2} := fun y hy ↦ by
    have hmul : ε * d ≤ |‖y‖ ^ 2 - d| := (le_div_iff₀ hd_pos).mp
      ((hy.trans_eq (abs_sub_comm _ _)).trans (abs_one_sub_norm_div_sqrt_le hd_pos y))
    exact (pow_le_pow_left₀ (by positivity) hmul 2).trans_eq (sq_abs _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z : E ↦ sq_nonneg (‖z‖ ^ 2 - d)) hint_sub ((ε * d) ^ 2)
  rw [hvar] at hmarkov
  have hm := measureReal_mono hinc (measure_ne_top (stdGaussian E) _)
  rw [le_div_iff₀ (by positivity)]
  calc (stdGaussian E).real {y : E | ε ≤ |‖y‖ / Real.sqrt d - 1|} * (ε ^ 2 * d)
      ≤ (stdGaussian E).real {y : E | (ε * d) ^ 2 ≤ (‖y‖ ^ 2 - d) ^ 2} * (ε ^ 2 * d) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((ε * d) ^ 2 * (stdGaussian E).real {y : E | (ε * d) ^ 2 ≤ (‖y‖ ^ 2 - d) ^ 2}) / d := by
        field_simp
    _ ≤ (2 * d) / d := div_le_div_of_nonneg_right hmarkov hd_pos.le
    _ = 2 := mul_div_cancel_right₀ 2 hd_pos.ne'

/-- **Non-vacuous positive witness**: the sequence of standard Gaussian measures
$\mathrm{stdGaussian}(\mathbb{R}^n)$ satisfies Sudakov's thin-shell hypothesis in probability. -/
theorem tendsto_thinShell_stdGaussian {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {y | ε ≤ |‖y‖ / Real.sqrt n - 1|}) atTop (𝓝 0) := by
  have htend : Tendsto (fun n : ℕ ↦ 2 / (ε ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ε ^ 2)
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by dsimp; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn1
  simpa only [finrank_euclideanSpace_fin] using
    measureReal_thinShell_stdGaussian_le (E := EuclideanSpace ℝ (Fin n)) hε

/-- The **isotropic Dirac–Gaussian scale mixture**
$\frac{1}{2}\delta_0 + \frac{1}{2}(\sqrt{2}\,\mathrm{id})_{\#}\gamma_E$ on $E$, serving as a
sharpness counterexample showing that probabilistic isotropy without thin-shell concentration does
not imply asymptotically normal marginals. -/
def isotropicScaleMixture (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure E :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
    (2⁻¹ : ℝ≥0∞) • ((stdGaussian E).map (fun x : E ↦ Real.sqrt 2 • x))

/-- Definitional unfolding of `MeasureTheory.isotropicScaleMixture`. -/
theorem isotropicScaleMixture_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :
    isotropicScaleMixture E =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • ((stdGaussian E).map (fun x : E ↦ Real.sqrt 2 • x)) := by
  rfl

@[simp, grind =]
theorem isotropicScaleMixture_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : Set E}
    (hs : MeasurableSet s) :
    isotropicScaleMixture E s =
      (2⁻¹ : ℝ≥0∞) * Measure.dirac 0 s +
        (2⁻¹ : ℝ≥0∞) * (stdGaussian E) ((fun x : E ↦ Real.sqrt 2 • x) ⁻¹' s) := by
  rw [isotropicScaleMixture_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (by fun_prop) hs]

/-- `isotropicScaleMixture E` is a probability measure on $E$. -/
instance isProbabilityMeasure_isotropicScaleMixture (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbabilityMeasure (isotropicScaleMixture E) := by
  refine ⟨?_⟩
  rw [isotropicScaleMixture_apply MeasurableSet.univ]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Set.preimage_univ, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- `isotropicScaleMixture E` is probabilistically isotropic in every finite dimension. -/
theorem isProbIsotropicMeasure_isotropicScaleMixture (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbIsotropicMeasure (isotropicScaleMixture E) := by
  let μ₁ : Measure E := Measure.dirac 0
  let μ₂ : Measure E := (stdGaussian E).map (fun x : E ↦ Real.sqrt 2 • x)
  have hne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  have hm : AEMeasurable (fun x : E ↦ Real.sqrt 2 • x) (stdGaussian E) := by fun_prop
  have h2_dirac : MemLp (id : E → E) 2 μ₁ := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top]
    exact integrable_dirac (by simp)
  have h2_gauss : MemLp (id : E → E) 2 μ₂ := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top,
      integrable_map_measure (by fun_prop) hm]
    refine (((isLogConcaveMeasure_stdGaussian E).integrable_norm_pow 2).const_mul 2).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofNat, norm_smul, mul_pow]
  have h2_mix : MemLp (id : E → E) 2 (isotropicScaleMixture E) := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top,
      isotropicScaleMixture_def]
    exact (((integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero
      ENNReal.ofNat_ne_top).mpr h2_dirac).smul_measure hne_top).add_measure
      (((integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero
        ENNReal.ofNat_ne_top).mpr h2_gauss).smul_measure hne_top)
  have hmean : ∫ x : E, x ∂(isotropicScaleMixture E) = 0 := by
    change ∫ x : E, id x ∂(isotropicScaleMixture E) = 0
    rw [isotropicScaleMixture_def,
      integral_add_measure ((h2_dirac.integrable one_le_two).smul_measure hne_top)
        ((h2_gauss.integrable one_le_two).smul_measure hne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, id_eq, smul_zero, zero_add,
      integral_map hm aestronglyMeasurable_id]
    change (2⁻¹ : ℝ≥0∞).toReal • ∫ x : E, Real.sqrt 2 • x ∂(stdGaussian E) = 0
    rw [integral_smul, (isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure.integral_id,
      smul_zero, smul_zero]
  refine ⟨⟨inferInstance, h2_mix.integrable one_le_two, hmean⟩, h2_mix, fun v ↦ ?_⟩
  have hsq1 : Integrable (fun x : E ↦ ⟪x, v⟫ ^ 2) μ₁ := integrable_dirac (by simp)
  have hsq2 : Integrable (fun x : E ↦ ⟪x, v⟫ ^ 2) μ₂ :=
    (h2_gauss.continuousLinearMap_comp (innerSL ℝ v)).integrable_sq.congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [id_eq, innerSL_apply_apply, real_inner_comm])
  rw [isotropicScaleMixture_def,
    integral_add_measure (hsq1.smul_measure hne_top) (hsq2.smul_measure hne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, inner_zero_left,
    zero_pow two_ne_zero, smul_zero, zero_add, integral_map hm (by fun_prop)]
  have heq : (fun x : E ↦ ⟪Real.sqrt 2 • x, v⟫ ^ 2) = fun x : E ↦ 2 * ⟪x, v⟫ ^ 2 := by
    ext x; rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_pow, Real.sq_sqrt zero_le_two]
  rw [heq, integral_const_mul, (isProbIsotropicMeasure_stdGaussian E).2.2 v, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- `isotropicScaleMixture E` assigns probability at least $1/2$ to $\{|\|y\|/\sqrt{d} - 1| \ge
\varepsilon\}$ whenever $\varepsilon \le 1$, refuting thin-shell concentration. -/
theorem half_le_measureReal_thinShell_isotropicScaleMixture (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ε : ℝ} (hε : ε ≤ 1) :
    (1 / 2 : ℝ) ≤
      (isotropicScaleMixture E).real
        {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|} := by
  set S : Set E := {y : E | ε ≤ |‖y‖ / Real.sqrt (Module.finrank ℝ E) - 1|}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have h0S : (0 : E) ∈ S := by simp [S, hε]
  have hfin : isotropicScaleMixture E S ≠ ⊤ := measure_ne_top _ _
  rw [isotropicScaleMixture_apply hS] at hfin
  have hle : ((2⁻¹ : ℝ≥0∞) * Measure.dirac 0 S).toReal ≤ (isotropicScaleMixture E).real S := by
    rw [Measure.real, isotropicScaleMixture_apply hS]
    exact ENNReal.toReal_mono hfin le_self_add
  simpa [Measure.dirac_apply' 0 hS, Set.indicator_of_mem h0S, one_div] using hle

/-- The sequence `isotropicScaleMixture (EuclideanSpace ℝ (Fin n))` fails the thin-shell condition
at threshold $\varepsilon = 1/2$. -/
theorem not_tendsto_thinShell_isotropicScaleMixture :
    ¬ Tendsto (fun n : ℕ ↦
        (isotropicScaleMixture (EuclideanSpace ℝ (Fin n))).real
          {y | (1 / 2 : ℝ) ≤ |‖y‖ / Real.sqrt n - 1|}) atTop (𝓝 0) := by
  intro ht
  rcases Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))) with ⟨N, hN⟩
  have hlt := hN N le_rfl
  have hge := half_le_measureReal_thinShell_isotropicScaleMixture
    (EuclideanSpace ℝ (Fin N)) (ε := 1 / 2) (by norm_num)
  simp only [finrank_euclideanSpace_fin] at hge; linarith

/-- **Uniform failure of normal marginals without thin-shell**: for every $v \in E$ (in particular
every unit vector $v \in S(E)$), the marginal
$\langle v, \cdot\rangle_{\#}\mathrm{isotropicScaleMixture}(E)$ has Kolmogorov–Smirnov distance at
least $1/4$ from $\mathcal{N}(0, 1)$. -/
theorem one_fourth_le_kolmogorovSmirnovDist_isotropicScaleMixture {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : E) :
    (1 / 4 : ℝ) ≤
      kolmogorovSmirnovDist
        ((isotropicScaleMixture E).map (fun y : E ↦ ⟪v, y⟫)) (gaussianReal 0 1) := by
  let f : E → ℝ := fun y ↦ ⟪v, y⟫
  have hf : Measurable f := by fun_prop
  let g : E → ℝ := fun x ↦ Real.sqrt 2 * ⟪v, x⟫
  have hg : Measurable g := by fun_prop
  have hsym_G : (stdGaussian E).map Neg.neg = stdGaussian E := by
    apply Measure.ext_of_charFun; ext u
    rw [show (Neg.neg : E → E) = ((-1 : ℝ) • ·) by ext x; simp, charFun_map_smul (-1 : ℝ) u,
      ProbabilityTheory.charFun_stdGaussian, ProbabilityTheory.charFun_stdGaussian]
    simp
  let Q : Measure ℝ := (stdGaussian E).map g
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hQ_sym : Q.real (Set.Ici 0) = Q.real (Set.Iic 0) := by
    have hneg : Q.map Neg.neg = Q := by
      calc Q.map Neg.neg
          = (stdGaussian E).map (Neg.neg ∘ g) := Measure.map_map measurable_neg hg
        _ = (stdGaussian E).map (g ∘ Neg.neg) := by congr 1; ext x; simp [g, inner_neg_right]
        _ = ((stdGaussian E).map Neg.neg).map g := (Measure.map_map hg measurable_neg).symm
        _ = Q := by rw [hsym_G]
    calc Q.real (Set.Ici 0) = (Q.map Neg.neg).real (Set.Ici 0) := by rw [hneg]
      _ = Q.real (Neg.neg ⁻¹' Set.Ici (0 : ℝ)) :=
          map_measureReal_apply measurable_neg measurableSet_Ici
      _ = Q.real (Set.Iic 0) := by congr 1; ext r; simp
  have hQ_half : (1 / 2 : ℝ) ≤ Q.real (Set.Iic 0) := by
    have huniv : (1 : ℝ) ≤ Q.real (Set.Iic 0) + Q.real (Set.Ici 0) := by
      calc (1 : ℝ) = Q.real (Set.Iic 0 ∪ Set.Ici 0) := by rw [Set.Iic_union_Ici, probReal_univ]
        _ ≤ Q.real (Set.Iic 0) + Q.real (Set.Ici 0) := measureReal_union_le _ _
    linarith
  let M : Measure ℝ := (isotropicScaleMixture E).map f
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hM_cdf : (3 / 4 : ℝ) ≤ cdf M 0 := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hf measurableSet_Iic,
      isotropicScaleMixture_apply (hf measurableSet_Iic)]
    have h0mem : (0 : E) ∈ f ⁻¹' Set.Iic 0 := by simp [f]
    have hpre : (fun x : E ↦ Real.sqrt 2 • x) ⁻¹' (f ⁻¹' Set.Iic 0) = g ⁻¹' Set.Iic 0 := by
      ext x; simp [f, g, inner_smul_right]
    rw [Measure.dirac_apply_of_mem h0mem, mul_one, hpre,
      ← Measure.map_apply hg measurableSet_Iic,
      ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (measure_ne_top Q _)),
      ENNReal.toReal_mul, show (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 by simp [ENNReal.toReal_inv, one_div]]
    change (1 / 2 : ℝ) + (1 / 2) * Q.real (Set.Iic 0) ≥ 3 / 4; linarith
  have hstd_cdf : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  calc (1 / 4 : ℝ) ≤ |cdf M 0 - cdf (gaussianReal 0 1) 0| := by
        rw [hstd_cdf, abs_of_nonneg (by linarith)]; linarith
    _ ≤ kolmogorovSmirnovDist M (gaussianReal 0 1) :=
        abs_cdf_sub_le_kolmogorovSmirnovDist M (gaussianReal 0 1) 0

/-- Without the thin-shell condition, the sphere-averaged Kolmogorov–Smirnov distance of the
isotropic sequence `isotropicScaleMixture (EuclideanSpace ℝ (Fin n))` does not converge to $0$. -/
theorem not_tendsto_sphereAverage_isotropicScaleMixture :
    ¬ Tendsto (fun n : ℕ ↦
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          kolmogorovSmirnovDist
            ((isotropicScaleMixture (EuclideanSpace ℝ (Fin n))).map
              (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
            (gaussianReal 0 1)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 0) := by
  intro ht
  rcases Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))) with ⟨N, hN⟩
  set n := max N 1
  have hlt := hN n (le_max_left _ _)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    nontrivial_euclideanSpace_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right N 1))
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hint : Integrable
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        kolmogorovSmirnovDist
          ((isotropicScaleMixture (EuclideanSpace ℝ (Fin n))).map
            (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
          (gaussianReal 0 1)) σ :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_kolmogorovSmirnovDist_map_inner _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
        exact kolmogorovSmirnovDist_le_one _ _)
  have hge : (1 / 4 : ℝ) ≤
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        kolmogorovSmirnovDist
          ((isotropicScaleMixture (EuclideanSpace ℝ (Fin n))).map
            (fun y ↦ ⟪(v : EuclideanSpace ℝ (Fin n)), y⟫))
          (gaussianReal 0 1) ∂σ := by
    calc (1 / 4 : ℝ) = ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 / 4 : ℝ) ∂σ := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) hint fun v ↦
          one_fourth_le_kolmogorovSmirnovDist_isotropicScaleMixture (v : EuclideanSpace ℝ (Fin n))
  linarith

end MeasureTheory
