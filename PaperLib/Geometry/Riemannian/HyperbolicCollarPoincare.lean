module

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import PaperLib.Geometry.Riemannian.WarpedSurface

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quarter Poincaré Inequality and Collar Cutoff on Hyperbolic Cylinders

Under standard Lean axioms, quarter Poincaré inequalities and collar shell cutoff estimates on
hyperbolic cylinders
`ℝ ×_{ρ cosh(√ε ·)} AddCircle p` (`K = -ε`), together with Sobolev `H¹₀` and Dirichlet eigenvalue
lower bounds and sharpness witnesses demonstrating optimality of the constant `ε / 4`.

## Main declarations

* 1D weighted hyperbolic Poincaré identity and inequalities:
  `hyperbolicWeightedPoincare_pointwise_eq`, `intervalIntegral_hyperbolicWeightedPoincare_eq`,
  `intervalIntegral_deriv_sq_mul_cosh_ge`, `intervalIntegral_deriv_sq_mul_cosh_gt`,
  `integral_deriv_sq_mul_cosh_ge`, `integral_deriv_sq_mul_cosh_gt`,
  `intervalIntegral_mul_cosh_collar_le`.
* 2D hyperbolic cylinder `ε / 4` Poincaré inequalities and collar cutoff:
  `quarter_mul_massBilinForm_le_dirichletBilinForm_hyperbolicCylinder`,
  `quarter_mul_massBilinForm_le_dirichletBilinForm_unitHyperbolicCylinder`,
  `quarter_mul_massBilinForm_lt_dirichletBilinForm_hyperbolicCylinder`,
  `quarter_mul_massForm_le_dirichletForm_sobolevH10_hyperbolicCylinder`,
  `quarter_le_dirichletEigenvalue_hyperbolicCylinder`,
  `hyperbolicCylinder_collar_cutoff_ineq`.
* Non-vacuity and sharpness witnesses:
  `witness_quarter_poincare_unitHyperbolicCylinder`,
  `sharpness_quarter_poincare_hyperbolicCylinder`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

/-! ### Section 1: One-Dimensional Weighted Hyperbolic Poincaré Inequality and Collar Cutoff -/

section OneDimHyperbolicPoincare

/-- Pointwise algebraic identity underlying the 1D `cosh(κ x)`-weighted Poincaré inequality. -/
theorem hyperbolicWeightedPoincare_pointwise_eq {f : ℝ → ℝ} {x κ : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    deriv f x ^ 2 * Real.cosh (κ * x) +
        (κ / 2) * deriv (fun t ↦ f t ^ 2 * Real.sinh (κ * t)) x =
      (deriv f x * Real.sqrt (Real.cosh (κ * x)) +
          (κ / 2) * f x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x))) ^ 2 +
        (κ ^ 2 / 4) * f x ^ 2 * (Real.cosh (κ * x) + (Real.cosh (κ * x))⁻¹) := by
  have hcosh : 0 < Real.cosh (κ * x) := Real.cosh_pos _
  have hsqrt : Real.sqrt (Real.cosh (κ * x)) ≠ 0 := (Real.sqrt_pos.mpr hcosh).ne'
  have hd : HasDerivAt (fun t ↦ f t ^ 2 * Real.sinh (κ * t))
      ((2 * f x * deriv f x) * Real.sinh (κ * x) +
        f x ^ 2 * (Real.cosh (κ * x) * κ)) x := by
    have hpow : HasDerivAt (fun t ↦ f t ^ 2) (2 * f x ^ (2 - 1) * deriv f x) x :=
      hf.hasDerivAt.fun_pow 2
    have hsinh : HasDerivAt (fun t ↦ Real.sinh (κ * t)) (Real.cosh (κ * x) * κ) x :=
      (Real.hasDerivAt_sinh (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ)
    refine (hpow.mul hsinh).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
  rw [hd.deriv]
  have hcs : Real.sinh (κ * x) ^ 2 = Real.cosh (κ * x) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (κ * x)]
  have hsq : Real.sqrt (Real.cosh (κ * x)) ^ 2 = Real.cosh (κ * x) := Real.sq_sqrt hcosh.le
  field_simp [hcosh.ne', hsqrt]
  rw [hsq]
  linear_combination -4 * κ ^ 2 * f x ^ 2 * Real.cosh (κ * x) * hcs

/-- Integrated form of the 1D `cosh(κ x)`-weighted Poincaré identity with explicit boundary
terms on `[a, b]`. -/
theorem intervalIntegral_hyperbolicWeightedPoincare_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b κ : ℝ} :
    (∫ x in a..b, deriv f x ^ 2 * Real.cosh (κ * x)) +
        (κ / 2) * (f b ^ 2 * Real.sinh (κ * b) - f a ^ 2 * Real.sinh (κ * a)) =
      (∫ x in a..b, (deriv f x * Real.sqrt (Real.cosh (κ * x)) +
          (κ / 2) * f x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x))) ^ 2) +
        (κ ^ 2 / 4) * ∫ x in a..b, f x ^ 2 * (Real.cosh (κ * x) + (Real.cosh (κ * x))⁻¹) := by
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcosh_cont : Continuous (fun x ↦ Real.cosh (κ * x)) :=
    Real.continuous_cosh.comp (by fun_prop)
  have hsinh_cont : Continuous (fun x ↦ Real.sinh (κ * x)) :=
    Real.continuous_sinh.comp (by fun_prop)
  have hsqrt_cont : Continuous (fun x ↦ Real.sqrt (Real.cosh (κ * x))) := hcosh_cont.sqrt
  have hsqrt_ne : ∀ x, Real.sqrt (Real.cosh (κ * x)) ≠ 0 :=
    fun x ↦ (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
  have h1 : IntervalIntegrable (fun x ↦ deriv f x ^ 2 * Real.cosh (κ * x)) volume a b :=
    ((hdf_cont.pow 2).mul hcosh_cont).intervalIntegrable a b
  have hfd : ContDiff ℝ 1 (fun t ↦ f t ^ 2 * Real.sinh (κ * t)) :=
    (hf.pow 2).mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
  have h2 : IntervalIntegrable
      (fun x ↦ (κ / 2) * deriv (fun t ↦ f t ^ 2 * Real.sinh (κ * t)) x) volume a b :=
    (continuous_const.mul (hfd.continuous_deriv le_rfl)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun x ↦ (deriv f x * Real.sqrt (Real.cosh (κ * x)) +
      (κ / 2) * f x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x))) ^ 2) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine ((hdf_cont.mul hsqrt_cont).add ?_).pow 2
    exact (((continuous_const.mul hf_cont).mul hsinh_cont).div hsqrt_cont hsqrt_ne)
  have h4 : IntervalIntegrable
      (fun x ↦ (κ ^ 2 / 4) * (f x ^ 2 * (Real.cosh (κ * x) + (Real.cosh (κ * x))⁻¹)))
      volume a b :=
    (continuous_const.mul ((hf_cont.pow 2).mul
      (hcosh_cont.add (hcosh_cont.inv₀ fun x ↦ (Real.cosh_pos _).ne')))).intervalIntegrable a b
  have hftc : (κ / 2) * (f b ^ 2 * Real.sinh (κ * b) - f a ^ 2 * Real.sinh (κ * a)) =
      ∫ x in a..b, (κ / 2) * deriv (fun t ↦ f t ^ 2 * Real.sinh (κ * t)) x := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ f t ^ 2 * Real.sinh (κ * t))
      (fun x _ ↦ (hfd.differentiable one_ne_zero x).hasDerivAt)
      ((hfd.continuous_deriv le_rfl).intervalIntegrable a b)
  rw [hftc, ← intervalIntegral.integral_add h1 h2,
    ← intervalIntegral.integral_const_mul (κ ^ 2 / 4), ← intervalIntegral.integral_add h3 h4]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simpa only [mul_assoc] using hyperbolicWeightedPoincare_pointwise_eq
    (hf.differentiable one_ne_zero x)

private lemma intervalIntegral_hyperbolicWeightedPoincare_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b κ : ℝ} (hab : a ≤ b) :
    (κ ^ 2 / 4) * (∫ x in a..b, f x ^ 2 * Real.cosh (κ * x)) +
        (κ ^ 2 / 4) * (∫ x in a..b, f x ^ 2 * (Real.cosh (κ * x))⁻¹) ≤
      (∫ x in a..b, deriv f x ^ 2 * Real.cosh (κ * x)) +
        (κ / 2) * (f b ^ 2 * Real.sinh (κ * b) - f a ^ 2 * Real.sinh (κ * a)) := by
  have hf_cont : Continuous f := hf.continuous
  have hcosh_cont : Continuous (fun x ↦ Real.cosh (κ * x)) :=
    Real.continuous_cosh.comp (by fun_prop)
  have h1 : IntervalIntegrable (fun x ↦ f x ^ 2 * Real.cosh (κ * x)) volume a b :=
    ((hf_cont.pow 2).mul hcosh_cont).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x ↦ f x ^ 2 * (Real.cosh (κ * x))⁻¹) volume a b :=
    ((hf_cont.pow 2).mul (hcosh_cont.inv₀ fun x ↦ (Real.cosh_pos _).ne')).intervalIntegrable a b
  have hsq_nonneg : 0 ≤ ∫ x in a..b, (deriv f x * Real.sqrt (Real.cosh (κ * x)) +
      (κ / 2) * f x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x))) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have heq := intervalIntegral_hyperbolicWeightedPoincare_eq hf (a := a) (b := b) (κ := κ)
  have hsplit : ∫ x in a..b, f x ^ 2 * (Real.cosh (κ * x) + (Real.cosh (κ * x))⁻¹) =
      (∫ x in a..b, f x ^ 2 * Real.cosh (κ * x)) +
        (∫ x in a..b, f x ^ 2 * (Real.cosh (κ * x))⁻¹) := by
    simp_rw [mul_add]; exact intervalIntegral.integral_add h1 h2
  rw [hsplit] at heq
  linarith

/-- **1D weighted hyperbolic Poincaré inequality on `[a, b]`**: for a `C¹` function `f`
vanishing at `a` and `b` (`a ≤ b`),
`(κ² / 4) ∫_a^b f(x)² cosh(κ x) dx ≤ ∫_a^b f'(x)² cosh(κ x) dx`. -/
theorem intervalIntegral_deriv_sq_mul_cosh_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b κ : ℝ} (hab : a ≤ b) (ha : f a = 0) (hb : f b = 0) :
    (κ ^ 2 / 4) * ∫ x in a..b, f x ^ 2 * Real.cosh (κ * x) ≤
      ∫ x in a..b, deriv f x ^ 2 * Real.cosh (κ * x) := by
  have hge := intervalIntegral_hyperbolicWeightedPoincare_ge hf (κ := κ) hab
  rw [ha, hb] at hge
  have hinv_nonneg : 0 ≤ ∫ x in a..b, f x ^ 2 * (Real.cosh (κ * x))⁻¹ :=
    intervalIntegral.integral_nonneg hab fun x _ ↦
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hk_nonneg : 0 ≤ κ ^ 2 / 4 := by positivity
  nlinarith [mul_nonneg hk_nonneg hinv_nonneg]

/-- **Strict 1D weighted hyperbolic Poincaré inequality on `[a, b]`**: if `f` is `C¹`, vanishes at
`a` and `b` (`a ≤ b`), `κ > 0`, and `f` does not vanish identically on `[a, b]`, then
`(κ² / 4) ∫_a^b f(x)² cosh(κ x) dx < ∫_a^b f'(x)² cosh(κ x) dx`. -/
theorem intervalIntegral_deriv_sq_mul_cosh_gt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b κ : ℝ} (hab : a ≤ b) (ha : f a = 0) (hb : f b = 0) (hκ : 0 < κ)
    (hne : ∃ x ∈ Set.Icc a b, f x ≠ 0) :
    (κ ^ 2 / 4) * ∫ x in a..b, f x ^ 2 * Real.cosh (κ * x) <
      ∫ x in a..b, deriv f x ^ 2 * Real.cosh (κ * x) := by
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne
  have hx₀_oo : x₀ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (by rintro rfl; exact hx₀_ne ha),
     lt_of_le_of_ne hx₀_mem.2 (by rintro rfl; exact hx₀_ne hb)⟩
  let φ : ℝ → ℝ := fun x ↦ f x ^ 2 * (Real.cosh (κ * x))⁻¹
  have hφ_cont : Continuous φ :=
    (hf.continuous.pow 2).mul
      ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun x ↦ (Real.cosh_pos _).ne')
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hφ_pos : 0 < φ x₀ := mul_pos (sq_pos_of_ne_zero hx₀_ne) (inv_pos.mpr (Real.cosh_pos _))
  have hsupp_open : IsOpen (Function.support φ ∩ Set.Ioo a b) :=
    (hφ_cont.isOpen_preimage _ isOpen_ne).inter isOpen_Ioo
  have hsupp_pos : 0 < volume (Function.support φ ∩ Set.Ioc a b) := by
    refine lt_of_lt_of_le (hsupp_open.measure_pos volume ⟨x₀, hφ_pos.ne', hx₀_oo⟩) ?_
    exact measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self)
  have hinv_pos : 0 < ∫ x in a..b, φ x := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hφ_nonneg)
      hφ_cont.integrableOn_Ioc).mpr hsupp_pos
  have hge := intervalIntegral_hyperbolicWeightedPoincare_ge hf (κ := κ) hab
  rw [ha, hb] at hge
  have hk_pos : 0 < κ ^ 2 / 4 := by positivity
  nlinarith [mul_pos hk_pos hinv_pos]

private lemma exists_radius_tsupport_subset {f : ℝ → ℝ} (hf_supp : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Set.Ioo (-R) R := by
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R₀ 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hdist : |x| ≤ R₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hx
  exact abs_lt.mp (lt_of_le_of_lt (hdist.trans (le_max_left _ _)) (by linarith))

private lemma integral_eq_intervalIntegral_of_support_subset {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ x ∉ Set.Icc a b, g x = 0) :
    ∫ x : ℝ, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm

/-- **1D weighted hyperbolic Poincaré inequality on `ℝ`**: for a `C¹` compactly supported
function `f : ℝ → ℝ`, `(κ² / 4) ∫_ℝ f(x)² cosh(κ x) dx ≤ ∫_ℝ f'(x)² cosh(κ x) dx`. -/
theorem integral_deriv_sq_mul_cosh_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (κ : ℝ) :
    (κ ^ 2 / 4) * ∫ x : ℝ, f x ^ 2 * Real.cosh (κ * x) ≤
      ∫ x : ℝ, deriv f x ^ 2 * Real.cosh (κ * x) := by
  obtain ⟨R, _, hR_sub⟩ := exists_radius_tsupport_subset hf_supp
  have hnot_mem : ∀ x ∉ Set.Icc (-R) R, x ∉ tsupport f :=
    fun x hx hmem ↦ hx (Set.Ioo_subset_Icc_self (hR_sub hmem))
  have ha : f (-R) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hR_sub h).1]
  have hb : f R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hR_sub h).2]
  have hf_zero : ∀ x ∉ Set.Icc (-R) R, f x ^ 2 * Real.cosh (κ * x) = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (hnot_mem x hx), zero_pow two_ne_zero, zero_mul]
  have hdf_zero : ∀ x ∉ Set.Icc (-R) R, deriv f x ^ 2 * Real.cosh (κ * x) = 0 := fun x hx ↦ by
    have h0 : deriv f x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (hnot_mem x hx)).deriv_eq.trans (by simp)
    rw [h0, zero_pow two_ne_zero, zero_mul]
  rw [integral_eq_intervalIntegral_of_support_subset (a := -R) (b := R) (by linarith) hf_zero,
    integral_eq_intervalIntegral_of_support_subset (a := -R) (b := R) (by linarith) hdf_zero]
  exact intervalIntegral_deriv_sq_mul_cosh_ge hf (by linarith) ha hb

/-- **Strict 1D weighted hyperbolic Poincaré inequality on `ℝ`**: if `f : ℝ → ℝ` is `C¹`,
compactly supported, nonzero (`f ≠ 0`), and `κ > 0`, then
`(κ² / 4) ∫_ℝ f(x)² cosh(κ x) dx < ∫_ℝ f'(x)² cosh(κ x) dx`. -/
theorem integral_deriv_sq_mul_cosh_gt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) {κ : ℝ} (hκ : 0 < κ) (hne : f ≠ 0) :
    (κ ^ 2 / 4) * ∫ x : ℝ, f x ^ 2 * Real.cosh (κ * x) <
      ∫ x : ℝ, deriv f x ^ 2 * Real.cosh (κ * x) := by
  obtain ⟨R, _, hR_sub⟩ := exists_radius_tsupport_subset hf_supp
  have hnot_mem : ∀ x ∉ Set.Icc (-R) R, x ∉ tsupport f :=
    fun x hx hmem ↦ hx (Set.Ioo_subset_Icc_self (hR_sub hmem))
  have ha : f (-R) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hR_sub h).1]
  have hb : f R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hR_sub h).2]
  have hf_zero : ∀ x ∉ Set.Icc (-R) R, f x ^ 2 * Real.cosh (κ * x) = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (hnot_mem x hx), zero_pow two_ne_zero, zero_mul]
  have hdf_zero : ∀ x ∉ Set.Icc (-R) R, deriv f x ^ 2 * Real.cosh (κ * x) = 0 := fun x hx ↦ by
    have h0 : deriv f x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (hnot_mem x hx)).deriv_eq.trans (by simp)
    rw [h0, zero_pow two_ne_zero, zero_mul]
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hx₀_mem : x₀ ∈ Set.Icc (-R) R := Set.Ioo_subset_Icc_self (hR_sub (subset_tsupport f hx₀))
  rw [integral_eq_intervalIntegral_of_support_subset (a := -R) (b := R) (by linarith) hf_zero,
    integral_eq_intervalIntegral_of_support_subset (a := -R) (b := R) (by linarith) hdf_zero]
  exact intervalIntegral_deriv_sq_mul_cosh_gt hf (by linarith) ha hb hκ ⟨x₀, hx₀_mem, hx₀⟩

/-- **1D hyperbolic collar shell cutoff inequality**: for any `C¹` function `f : ℝ → ℝ`, `w > 0`,
and `κ : ℝ`,
`(κ² / 4) ∫_{-w}^w f(x)² cosh(κ x) dx` is bounded by `∫_{-w}^w f'(x)² cosh(κ x) dx` plus
`2 ∫_{-(w+1)}^{-w} (f² + f'²) cosh(κ x) dx + 2 ∫_w^{w+1} (f² + f'²) cosh(κ x) dx`. -/
theorem intervalIntegral_mul_cosh_collar_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {w : ℝ} (hw : 0 < w) (κ : ℝ) :
    (κ ^ 2 / 4) * ∫ x in (-w)..w, f x ^ 2 * Real.cosh (κ * x) ≤
      (∫ x in (-w)..w, deriv f x ^ 2 * Real.cosh (κ * x)) +
        2 * (∫ x in (-(w + 1))..(-w), (f x ^ 2 + deriv f x ^ 2) * Real.cosh (κ * x)) +
        2 * (∫ x in w..(w + 1), (f x ^ 2 + deriv f x ^ 2) * Real.cosh (κ * x)) := by
  let g₁ : ℝ → ℝ := fun x ↦ (x + w + 1) * f x
  let g₃ : ℝ → ℝ := fun x ↦ (w + 1 - x) * f x
  have hg₁ : ContDiff ℝ 1 g₁ := ((contDiff_id.add contDiff_const).add contDiff_const).mul hf
  have hg₃ : ContDiff ℝ 1 g₃ := ((contDiff_const.add contDiff_const).sub contDiff_id).mul hf
  have h1 := intervalIntegral_hyperbolicWeightedPoincare_ge hg₁ (κ := κ)
    (show -(w + 1) ≤ -w by linarith)
  have h2 := intervalIntegral_hyperbolicWeightedPoincare_ge hf (κ := κ)
    (show -w ≤ w by linarith)
  have h3 := intervalIntegral_hyperbolicWeightedPoincare_ge hg₃ (κ := κ)
    (show w ≤ w + 1 by linarith)
  have hg₁_a : g₁ (-(w + 1)) = 0 := by simp [g₁]
  have hg₁_b : g₁ (-w) = f (-w) := by simp [g₁]
  have hg₃_a : g₃ w = f w := by simp [g₃]
  have hg₃_b : g₃ (w + 1) = 0 := by simp [g₃]
  rw [hg₁_a, hg₁_b] at h1
  rw [hg₃_a, hg₃_b] at h3
  have hnonneg : ∀ (u : ℝ → ℝ) (a b : ℝ), a ≤ b →
      0 ≤ (κ ^ 2 / 4) * ∫ x in a..b, u x ^ 2 * (Real.cosh (κ * x))⁻¹ := fun u a b hab ↦
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ ↦
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Real.cosh_pos _).le))
  have hcosh_nonneg : ∀ (u : ℝ → ℝ) (a b : ℝ), a ≤ b →
      0 ≤ (κ ^ 2 / 4) * ∫ x in a..b, u x ^ 2 * Real.cosh (κ * x) := fun u a b hab ↦
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ ↦
      mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
  have hsum : (κ ^ 2 / 4) * ∫ x in (-w)..w, f x ^ 2 * Real.cosh (κ * x) ≤
      (∫ x in (-(w + 1))..(-w), deriv g₁ x ^ 2 * Real.cosh (κ * x)) +
        (∫ x in (-w)..w, deriv f x ^ 2 * Real.cosh (κ * x)) +
        (∫ x in w..(w + 1), deriv g₃ x ^ 2 * Real.cosh (κ * x)) := by
    linarith [hnonneg g₁ (-(w + 1)) (-w) (by linarith), hnonneg f (-w) w (by linarith),
      hnonneg g₃ w (w + 1) (by linarith), hcosh_nonneg g₁ (-(w + 1)) (-w) (by linarith),
      hcosh_nonneg g₃ w (w + 1) (by linarith)]
  have hcosh_cont : Continuous (fun x ↦ Real.cosh (κ * x)) :=
    Real.continuous_cosh.comp (by fun_prop)
  have hrhs_cont : Continuous (fun x ↦ 2 * ((f x ^ 2 + deriv f x ^ 2) * Real.cosh (κ * x))) :=
    continuous_const.mul (((hf.continuous.pow 2).add ((hf.continuous_deriv le_rfl).pow 2)).mul
      hcosh_cont)
  have hleft_le : ∫ x in (-(w + 1))..(-w), deriv g₁ x ^ 2 * Real.cosh (κ * x) ≤
      2 * ∫ x in (-(w + 1))..(-w), (f x ^ 2 + deriv f x ^ 2) * Real.cosh (κ * x) := by
    rw [← intervalIntegral.integral_const_mul]
    have hg₁_cont : Continuous (fun x ↦ deriv g₁ x ^ 2 * Real.cosh (κ * x)) :=
      ((hg₁.continuous_deriv le_rfl).pow 2).mul hcosh_cont
    refine intervalIntegral.integral_mono_on (by linarith)
      (hg₁_cont.intervalIntegrable _ _) (hrhs_cont.intervalIntegrable _ _) fun x hx ↦ ?_
    have hd1 : deriv g₁ x = f x + (x + w + 1) * deriv f x := by
      have hlin : HasDerivAt (fun t ↦ t + w + 1) 1 x := by
        simpa using ((hasDerivAt_id x).add_const w).add_const 1
      simpa [g₁, one_mul] using
        (hlin.fun_mul (hf.differentiable one_ne_zero x).hasDerivAt).deriv
    rw [hd1]
    have h01 : 0 ≤ x + w + 1 ∧ x + w + 1 ≤ 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq1 : (x + w + 1) ^ 2 ≤ 1 := by nlinarith
    have hbd : (f x + (x + w + 1) * deriv f x) ^ 2 ≤ 2 * (f x ^ 2 + deriv f x ^ 2) := by
      have h1' : (f x + (x + w + 1) * deriv f x) ^ 2 ≤
          2 * (f x ^ 2 + ((x + w + 1) * deriv f x) ^ 2) := by
        nlinarith [sq_nonneg (f x - (x + w + 1) * deriv f x)]
      have h2' : ((x + w + 1) * deriv f x) ^ 2 ≤ deriv f x ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hsq1
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hbd (Real.cosh_pos (κ * x)).le]
  have hright_le : ∫ x in w..(w + 1), deriv g₃ x ^ 2 * Real.cosh (κ * x) ≤
      2 * ∫ x in w..(w + 1), (f x ^ 2 + deriv f x ^ 2) * Real.cosh (κ * x) := by
    rw [← intervalIntegral.integral_const_mul]
    have hg₃_cont : Continuous (fun x ↦ deriv g₃ x ^ 2 * Real.cosh (κ * x)) :=
      ((hg₃.continuous_deriv le_rfl).pow 2).mul hcosh_cont
    refine intervalIntegral.integral_mono_on (by linarith)
      (hg₃_cont.intervalIntegrable _ _) (hrhs_cont.intervalIntegrable _ _) fun x hx ↦ ?_
    have hd3 : deriv g₃ x = -f x + (w + 1 - x) * deriv f x := by
      have hlin : HasDerivAt (fun t ↦ w + 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (w + 1)).fun_sub (hasDerivAt_id x)
      simpa [g₃, neg_one_mul] using
        (hlin.fun_mul (hf.differentiable one_ne_zero x).hasDerivAt).deriv
    rw [hd3]
    have h01 : 0 ≤ w + 1 - x ∧ w + 1 - x ≤ 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsq1 : (w + 1 - x) ^ 2 ≤ 1 := by nlinarith
    have hbd : (-f x + (w + 1 - x) * deriv f x) ^ 2 ≤ 2 * (f x ^ 2 + deriv f x ^ 2) := by
      have h1' : (-f x + (w + 1 - x) * deriv f x) ^ 2 ≤
          2 * (f x ^ 2 + ((w + 1 - x) * deriv f x) ^ 2) := by
        nlinarith [sq_nonneg (-f x - (w + 1 - x) * deriv f x)]
      have h2' : ((w + 1 - x) * deriv f x) ^ 2 ≤ deriv f x ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hsq1
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hbd (Real.cosh_pos (κ * x)).le]
  linarith

end OneDimHyperbolicPoincare

/-! ### Section 2: Two-Dimensional Quarter Poincaré Inequality and Collar Cutoff -/

section HyperbolicCylinderPoincare

instance instCompactSpaceFlatAddCircle (p : ℝ) [Fact (0 < p)] :
    CompactSpace (WithMetric (flatAddCircleMetric p)) :=
  (WithMetric.homeomorph (flatAddCircleMetric p)).symm.compactSpace

instance instSecondCountableHyperbolicCylinder (p : ℝ) [Fact (0 < p)] (ρ : ℝ) (hρ : 0 < ρ)
    (ε : ℝ) : SecondCountableTopology (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)) :=
  (WithMetric.homeomorph (hyperbolicCylinderMetric p ρ hρ ε)).isInducing.secondCountableTopology

instance instSigmaCompactHyperbolicCylinder (p : ℝ) [Fact (0 < p)] (ρ : ℝ) (hρ : 0 < ρ)
    (ε : ℝ) : SigmaCompactSpace (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)) :=
  (WithMetric.homeomorph (hyperbolicCylinderMetric p ρ hρ ε)).isClosedEmbedding.sigmaCompactSpace

private lemma intervalIntegral_swap_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ t in c..d, F x t) = ∫ t in c..d, ∫ x in a..b, F x t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma contDiff_hyperbolicWarp (ρ ε : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ρ * Real.cosh (Real.sqrt ε * x)) :=
  contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))

private lemma pos_hyperbolicWarp {ρ : ℝ} (hρ : 0 < ρ) (ε x : ℝ) :
    0 < ρ * Real.cosh (Real.sqrt ε * x) :=
  mul_pos hρ (Real.cosh_pos _)

private lemma continuous_rho_integral_cosh_mul {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (ρ κ a b : ℝ) :
    Continuous (fun t : ℝ ↦ ρ * ∫ x in a..b, F (x, t) * Real.cosh (κ * x)) := by
  refine continuous_const.mul ?_
  have hG : Continuous (Function.uncurry fun t x : ℝ ↦ F (x, t) * Real.cosh (κ * x)) :=
    (hF.comp (continuous_snd.prodMk continuous_fst)).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG a b

private lemma continuous_cosh_mul_integral_slice {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (ρ κ p : ℝ) :
    Continuous (fun x : ℝ ↦ (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p, F (x, t)) :=
  (continuous_const.mul (Real.continuous_cosh.comp (by fun_prop))).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t ↦ F (x, t)) hF 0 p)

private lemma integral_rho_cosh_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {p ρ κ a b : ℝ} (hp : 0 ≤ p) (hab : a ≤ b) :
    (∫ t in (0 : ℝ)..p, ρ * ∫ x in a..b, F (x, t) * Real.cosh (κ * x)) =
      ∫ x in a..b, (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p, F (x, t) := by
  have hF' : Continuous (Function.uncurry fun x t : ℝ ↦ ρ * Real.cosh (κ * x) * F (x, t)) :=
    (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))).mul hF
  calc (∫ t in (0 : ℝ)..p, ρ * ∫ x in a..b, F (x, t) * Real.cosh (κ * x))
      = ∫ t in (0 : ℝ)..p, ∫ x in a..b, ρ * Real.cosh (κ * x) * F (x, t) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = ∫ x in a..b, ∫ t in (0 : ℝ)..p, ρ * Real.cosh (κ * x) * F (x, t) :=
        (intervalIntegral_swap_of_continuous hF' hab hp).symm
    _ = ∫ x in a..b, (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p, F (x, t) :=
        intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_const_mul _ _

private lemma deriv_slice_le_norm_sq_mgradient_hyperbolicCylinder
    {p ρ : ℝ} [Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ}
    {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) (x t : ℝ) :
    deriv (fun s : ℝ ↦
        u (s, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) x ^ 2 ≤
      ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (hyperbolicCylinderMetric p ρ hρ ε)
          (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)))‖ ^ 2 := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let θ := WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)
  have hu_at : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) u
      (WithMetric.toWithMetric g (x, θ)).ofWithMetric :=
    (hu.mdifferentiable one_ne_zero) _
  have hnorm := norm_sq_mgradient_warpedCylinderMetric p
    (fun y ↦ ρ * Real.cosh (Real.sqrt ε * y)) (contDiff_hyperbolicWarp ρ ε)
    (pos_hyperbolicWarp hρ ε) (q := WithMetric.toWithMetric g (x, θ)) (t₀ := t) rfl hu_at
  change ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g (x, θ))‖ ^ 2 = _ at hnorm
  rw [hnorm]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma continuous_coe_flatAddCircle (p : ℝ) [Fact (0 < p)] :
    Continuous (fun t : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) :=
  (isLocalRiemannianIsometry_coe_flatAddCircle p).contMDiff.continuous

private lemma continuous_slice_prod {p : ℝ} [Fact (0 < p)]
    {φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ} (hφ : Continuous φ) :
    Continuous (fun z : ℝ × ℝ ↦
      φ (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))) :=
  hφ.comp (continuous_fst.prodMk ((continuous_coe_flatAddCircle p).comp continuous_snd))

private lemma contDiff_lift_hyperbolicCylinder
    {p : ℝ} [Fact (0 < p)] {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
      u (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))) := by
  rw [← contMDiff_iff_contDiff]
  have hcoe : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t : ℝ ↦ WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) :=
    (isLocalRiemannianIsometry_coe_flatAddCircle p).contMDiff
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  exact hu.comp ((hfst.prodMk (hcoe.comp hsnd)).of_le (by simp))

private lemma contDiff_slice_hyperbolicCylinder
    {p : ℝ} [Fact (0 < p)] {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) (t : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ ↦
      u (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) :=
  (contDiff_lift_hyperbolicCylinder hu).comp (contDiff_id.prodMk contDiff_const)

private lemma deriv_slice_eq_fderiv_lift
    {p : ℝ} [Fact (0 < p)] {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) (x t : ℝ) :
    deriv (fun s : ℝ ↦
        u (s, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) x =
      fderiv ℝ (fun z : ℝ × ℝ ↦
        u (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))) (x, t)
        (1, 0) := by
  have hv := contDiff_lift_hyperbolicCylinder hu
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact ((hv.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt x h1).deriv

private lemma continuous_deriv_slice_hyperbolicCylinder
    {p : ℝ} [Fact (0 < p)] {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) :
    Continuous (fun z : ℝ × ℝ ↦ deriv (fun s : ℝ ↦
      u (s, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))) z.1) := by
  have hv := contDiff_lift_hyperbolicCylinder hu
  have hcont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦
      u (w.1, WithMetric.toWithMetric (flatAddCircleMetric p) (w.2 : AddCircle p))) z (1, 0)) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact hcont.congr fun z ↦ (deriv_slice_eq_fderiv_lift hu z.1 z.2).symm

private lemma slice_grad_le_intervalIntegral
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ}
    {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in (0 : ℝ)..p, ρ * ∫ x in a..b,
        deriv (fun s ↦
          u (s, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) x ^ 2 *
          Real.cosh (Real.sqrt ε * x) ≤
      ∫ x in a..b, (ρ * Real.cosh (Real.sqrt ε * x)) * ∫ t in (0 : ℝ)..p,
        ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric (hyperbolicCylinderMetric p ρ hρ ε)
            (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)))‖ ^ 2 := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let κ : ℝ := Real.sqrt ε
  let G : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦
    ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g z)‖ ^ 2
  have hG_cont : Continuous G :=
    (continuous_norm_sq_mgradient (hu.comp WithMetric.contMDiff_ofWithMetric)).comp
      WithMetric.continuous_toWithMetric
  have hdv_cont := continuous_deriv_slice_hyperbolicCylinder hu
  have hG_unc := continuous_slice_prod hG_cont
  rw [integral_rho_cosh_swap (F := fun z : ℝ × ℝ ↦ deriv (fun s ↦
    u (s, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))) z.1 ^ 2)
    (hdv_cont.pow 2) hp.out.le hab]
  refine intervalIntegral.integral_mono_on hab
    ((continuous_cosh_mul_integral_slice (hdv_cont.pow 2) ρ κ p).intervalIntegrable _ _)
    ((continuous_cosh_mul_integral_slice hG_unc ρ κ p).intervalIntegrable _ _) fun x _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (pos_hyperbolicWarp hρ ε x).le
  refine intervalIntegral.integral_mono_on hp.out.le
    (((hdv_cont.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _)
    ((hG_cont.comp (continuous_const.prodMk (continuous_coe_flatAddCircle p))).intervalIntegrable
      _ _) fun t _ ↦ ?_
  exact deriv_slice_le_norm_sq_mgradient_hyperbolicCylinder hu x t

private lemma exists_bound_tsupport_prod {p : ℝ} [Fact (0 < p)]
    {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ} (hu_supp : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : ℝ) (θ : WithMetric (flatAddCircleMetric p)),
      x ∉ Set.Ioo (-R) R → (x, θ) ∉ tsupport u := by
  have hfst : IsCompact (Prod.fst '' tsupport u) := hu_supp.isCompact.image continuous_fst
  obtain ⟨R₀, hR₀⟩ := hfst.isBounded.subset_closedBall 0
  refine ⟨max R₀ 0 + 1, by positivity, fun x θ hx hmem ↦ hx ?_⟩
  have hdist : |x| ≤ R₀ := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ ⟨(x, θ), hmem, rfl⟩
  have hlt : |x| < max R₀ 0 + 1 := lt_of_le_of_lt (hdist.trans (le_max_left _ _)) (by linarith)
  exact abs_lt.mp hlt

private lemma smoothCompactSupport_hyperbolicCylinder_slice_bounds
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ}
    {Ω : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε))}
    (u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) Ω) :
    let g := hyperbolicCylinderMetric p ρ hρ ε
    let κ : ℝ := Real.sqrt ε
    let u₀ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦ u (WithMetric.toWithMetric g z)
    let v : ℝ × ℝ → ℝ := fun z ↦
      u₀ (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))
    ∃ R : ℝ, 0 < R ∧
      (∀ x t, x ∉ Set.Ioo (-R) R → v (x, t) = 0) ∧
      (∀ x t, x ∉ Set.Ioo (-R) R → deriv (fun s ↦ v (s, t)) x = 0) ∧
      massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u =
        ∫ t in (0 : ℝ)..p, ρ * ∫ x in (-R)..R, v (x, t) ^ 2 * Real.cosh (κ * x) ∧
      ∫ t in (0 : ℝ)..p, ρ * ∫ x in (-R)..R,
          deriv (fun s ↦ v (s, t)) x ^ 2 * Real.cosh (κ * x) ≤
        dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let κ : ℝ := Real.sqrt ε
  let u₀ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦ u (WithMetric.toWithMetric g z)
  let v : ℝ × ℝ → ℝ := fun z ↦
    u₀ (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))
  have hu₀_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ u₀ :=
    u.contMDiff.comp WithMetric.contMDiff_toWithMetric
  have hu₀_comp : u₀ = (u : WithMetric g → ℝ) ∘ (WithMetric.homeomorph g).symm :=
    funext fun z ↦ by simp [u₀]
  have hu₀_supp : HasCompactSupport u₀ := by
    rw [hu₀_comp]; exact u.hasCompactSupport.comp_homeomorph (WithMetric.homeomorph g).symm
  let G : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦
    ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u₀ ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g z)‖ ^ 2
  have hu_eq : (u : WithMetric g → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
    funext fun q ↦ by simp [u₀, WithMetric.toWithMetric_ofWithMetric]
  have hts : tsupport u₀ = (WithMetric.homeomorph g).symm ⁻¹' tsupport (u : WithMetric g → ℝ) := by
    rw [hu₀_comp]
    exact tsupport_comp_eq_preimage (u : WithMetric g → ℝ) (WithMetric.homeomorph g).symm
  have hG_cont : Continuous G :=
    (continuous_norm_sq_mgradient
      ((hu₀_md.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp))).comp
      WithMetric.continuous_toWithMetric
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact hu₀_supp.isCompact fun z hz ↦ ?_
    by_contra hnot
    have hnot' : WithMetric.toWithMetric g z ∉ tsupport (u : WithMetric g → ℝ) := by
      intro hmem; refine hnot (hts ▸ ?_); simpa using hmem
    have hm0 := mgradient_eq_zero_of_notMem_tsupport (𝓘(ℝ).prod 𝓘(ℝ)) hnot'
    change G z ≠ 0 at hz
    dsimp only [G] at hz
    rw [← hu_eq, hm0, norm_zero, zero_pow two_ne_zero] at hz
    exact hz rfl
  obtain ⟨R, hR_pos, hR_sub⟩ := exists_bound_tsupport_prod hu₀_supp
  have hv_cont : Continuous v := continuous_slice_prod hu₀_md.continuous
  have hv_zero : ∀ x t, x ∉ Set.Ioo (-R) R → v (x, t) = 0 := fun x t hx ↦ by
    change u₀ (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) = 0
    exact image_eq_zero_of_notMem_tsupport (hR_sub x _ hx)
  have hdv_zero : ∀ x t, x ∉ Set.Ioo (-R) R → deriv (fun s ↦ v (s, t)) x = 0 := fun x t hx ↦ by
    have hev : u₀ =ᶠ[𝓝 (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (hR_sub x _ hx)
    have hca : ContinuousAt (fun s : ℝ ↦
        (s, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) x :=
      continuousAt_id.prodMk continuousAt_const
    exact ((hev.comp_tendsto hca).deriv_eq).trans (by simp)
  have hG_zero : ∀ x t, x ∉ Set.Ioo (-R) R →
      G (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) = 0 :=
    fun x t hx ↦ by
    have hnot' : WithMetric.toWithMetric g
        (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) ∉
          tsupport (u : WithMetric g → ℝ) := by
      intro hmem
      have hmem' : (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) ∈
          (WithMetric.homeomorph g).symm ⁻¹' tsupport (u : WithMetric g → ℝ) := by
        simpa using hmem
      exact hR_sub x _ hx (hts ▸ hmem')
    have hm0 := mgradient_eq_zero_of_notMem_tsupport (𝓘(ℝ).prod 𝓘(ℝ)) hnot'
    dsimp only [G]
    rw [← hu_eq, hm0, norm_zero, zero_pow two_ne_zero]
  refine ⟨R, hR_pos, hv_zero, hdv_zero, ?_, ?_⟩
  · have hmass_int : massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u =
        ∫ x : ℝ, (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p, v (x, t) ^ 2 := by
      have hcomp := integral_warpedCylinderMetric_of_hasCompactSupport p
        (fun y ↦ ρ * Real.cosh (Real.sqrt ε * y)) (contDiff_hyperbolicWarp ρ ε)
        (pos_hyperbolicWarp hρ ε) (φ := fun z ↦ u₀ z ^ 2)
        (hu₀_md.continuous.pow 2) (hu₀_supp.comp_left (zero_pow two_ne_zero))
      change ∫ q : WithMetric g, u₀ q.ofWithMetric ^ 2
        ∂riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric g) = _ at hcomp
      have hmass_q : (fun q : WithMetric g ↦ u q * u q) = fun q ↦ u₀ q.ofWithMetric ^ 2 :=
        funext fun q ↦ by simp [u₀, WithMetric.toWithMetric_ofWithMetric, sq]
      rw [massBilinForm_apply, hmass_q, hcomp]
    rw [hmass_int, integral_eq_intervalIntegral_of_support_subset (a := -R) (b := R) (by linarith)
      fun x hx ↦ by simp [hv_zero x _ (fun h ↦ hx (Set.Ioo_subset_Icc_self h))],
      ← integral_rho_cosh_swap (F := fun z : ℝ × ℝ ↦ v z ^ 2)
        (hv_cont.pow 2) hp.out.le (by linarith)]
  · have hdir_int : dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u =
        ∫ x : ℝ, (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p,
          G (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) := by
      have hcomp := integral_warpedCylinderMetric_of_hasCompactSupport p
        (fun y ↦ ρ * Real.cosh (Real.sqrt ε * y)) (contDiff_hyperbolicWarp ρ ε)
        (pos_hyperbolicWarp hρ ε) (φ := G) hG_cont hG_supp
      change ∫ q : WithMetric g, G q.ofWithMetric
        ∂riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric g) = _ at hcomp
      have hdir_q : (fun q : WithMetric g ↦
          ⟪mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u : WithMetric g → ℝ) q,
            mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u : WithMetric g → ℝ) q⟫_ℝ) =
          fun q ↦ G q.ofWithMetric := funext fun q ↦ by
        rw [real_inner_self_eq_norm_sq, hu_eq]
      rw [dirichletBilinForm_apply, hdir_q, hcomp]
    rw [hdir_int, integral_eq_intervalIntegral_of_support_subset (a := -R) (b := R) (by linarith)
      fun x hx ↦ by simp [hG_zero x _ (fun h ↦ hx (Set.Ioo_subset_Icc_self h))]]
    simpa only [G, κ] using slice_grad_le_intervalIntegral (hu₀_md.of_le (by simp))
      (ε := ε) (hρ := hρ) (by linarith : -R ≤ R)

/-- **Quarter Poincaré inequality on hyperbolic cylinders** (`K = -ε`, `ε > 0`):
for any open subset `Ω` of `WithMetric (hyperbolicCylinderMetric p ρ hρ ε)` and any
`u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) Ω`,
`(ε / 4) * massBilinForm u u ≤ dirichletBilinForm u u`. -/
theorem quarter_mul_massBilinForm_le_dirichletBilinForm_hyperbolicCylinder
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ} (hε : 0 < ε)
    (Ω : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)))
    (u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) Ω) :
    (ε / 4) * massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u ≤
      dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let κ : ℝ := Real.sqrt ε
  have hκ_sq : κ ^ 2 = ε := Real.sq_sqrt hε.le
  let u₀ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦ u (WithMetric.toWithMetric g z)
  let v : ℝ × ℝ → ℝ := fun z ↦
    u₀ (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))
  have hu₀_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u₀ :=
    (u.contMDiff.comp WithMetric.contMDiff_toWithMetric).of_le (by simp)
  obtain ⟨R, hR_pos, hv_zero, _, hmass_eq, hdir_ge⟩ :=
    smoothCompactSupport_hyperbolicCylinder_slice_bounds u
  rw [hmass_eq, ← intervalIntegral.integral_const_mul (ε / 4)]
  refine le_trans ?_ hdir_ge
  have hdv_cont := continuous_deriv_slice_hyperbolicCylinder hu₀_md
  have hv_cont : Continuous v := continuous_slice_prod hu₀_md.continuous
  change ∫ t in (0 : ℝ)..p, (ε / 4) * (ρ * ∫ x in (-R)..R, v (x, t) ^ 2 * Real.cosh (κ * x)) ≤
    ∫ t in (0 : ℝ)..p, ρ * ∫ x in (-R)..R, deriv (fun s ↦ v (s, t)) x ^ 2 * Real.cosh (κ * x)
  refine intervalIntegral.integral_mono_on hp.out.le
    ((continuous_const.mul (continuous_rho_integral_cosh_mul (F := fun z : ℝ × ℝ ↦ v z ^ 2)
      (hv_cont.pow 2) ρ κ (-R) R)).intervalIntegrable _ _)
    ((continuous_rho_integral_cosh_mul (F := fun z ↦ deriv (fun s ↦ v (s, z.2)) z.1 ^ 2)
      (hdv_cont.pow 2) ρ κ (-R) R).intervalIntegrable _ _) fun t _ ↦ ?_
  have hslice := intervalIntegral_deriv_sq_mul_cosh_ge
    (contDiff_slice_hyperbolicCylinder hu₀_md t) (κ := κ) (by linarith)
    (hv_zero (-R) t (fun h ↦ lt_irrefl _ h.1)) (hv_zero R t (fun h ↦ lt_irrefl _ h.2))
  rw [hκ_sq] at hslice
  nlinarith [mul_le_mul_of_nonneg_left hslice hρ.le]

/-- **Quarter Poincaré inequality on the unit hyperbolic cylinder** (`K = -1`). -/
theorem quarter_mul_massBilinForm_le_dirichletBilinForm_unitHyperbolicCylinder
    {p ρ : ℝ} [Fact (0 < p)] {hρ : 0 < ρ}
    (Ω : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ 1)))
    (u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) Ω) :
    (1 / 4 : ℝ) * massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u ≤
      dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u :=
  quarter_mul_massBilinForm_le_dirichletBilinForm_hyperbolicCylinder zero_lt_one Ω u

/-- **Strict quarter Poincaré inequality on hyperbolic cylinders**: if `u ≠ 0` in
`SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) Ω`, then
`(ε / 4) * massBilinForm u u < dirichletBilinForm u u`. -/
theorem quarter_mul_massBilinForm_lt_dirichletBilinForm_hyperbolicCylinder
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ} (hε : 0 < ε)
    (Ω : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)))
    {u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) Ω} (hu : u ≠ 0) :
    (ε / 4) * massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u <
      dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) Ω u u := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let κ : ℝ := Real.sqrt ε
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hε
  have hκ_sq : κ ^ 2 = ε := Real.sq_sqrt hε.le
  let u₀ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦ u (WithMetric.toWithMetric g z)
  let v : ℝ × ℝ → ℝ := fun z ↦
    u₀ (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))
  have hu₀_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u₀ :=
    (u.contMDiff.comp WithMetric.contMDiff_toWithMetric).of_le (by simp)
  obtain ⟨R, hR_pos, hv_zero, _, hmass_eq, hdir_ge⟩ :=
    smoothCompactSupport_hyperbolicCylinder_slice_bounds u
  rw [hmass_eq, ← intervalIntegral.integral_const_mul (ε / 4)]
  refine lt_of_lt_of_le ?_ hdir_ge
  have hdv_cont := continuous_deriv_slice_hyperbolicCylinder hu₀_md
  have hv_cont : Continuous v := continuous_slice_prod hu₀_md.continuous
  let lhs : ℝ → ℝ := fun t ↦ (ε / 4) * (ρ * ∫ x in (-R)..R, v (x, t) ^ 2 * Real.cosh (κ * x))
  let rhs : ℝ → ℝ := fun t ↦
    ρ * ∫ x in (-R)..R, deriv (fun s ↦ v (s, t)) x ^ 2 * Real.cosh (κ * x)
  have hlhs_cont : Continuous lhs :=
    continuous_const.mul (continuous_rho_integral_cosh_mul (F := fun z : ℝ × ℝ ↦ v z ^ 2)
      (hv_cont.pow 2) ρ κ (-R) R)
  have hrhs_cont : Continuous rhs :=
    continuous_rho_integral_cosh_mul (F := fun z ↦ deriv (fun s ↦ v (s, z.2)) z.1 ^ 2)
      (hdv_cont.pow 2) ρ κ (-R) R
  have hle_all : ∀ t : ℝ, lhs t ≤ rhs t := fun t ↦ by
    have hslice := intervalIntegral_deriv_sq_mul_cosh_ge
      (contDiff_slice_hyperbolicCylinder hu₀_md t) (κ := κ) (by linarith)
      (hv_zero (-R) t (fun h ↦ lt_irrefl _ h.1)) (hv_zero R t (fun h ↦ lt_irrefl _ h.2))
    rw [hκ_sq] at hslice
    dsimp only [lhs, rhs]
    nlinarith [mul_le_mul_of_nonneg_left hslice hρ.le]
  have hne_pt : ∃ q : WithMetric g, u q ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (SmoothCompactSupport.ext hall)
  obtain ⟨q₀, hq₀⟩ := hne_pt
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective q₀.ofWithMetric.2.ofWithMetric
  have hq₀_eq : WithMetric.toWithMetric (flatAddCircleMetric p) (t₀ : AddCircle p) =
      q₀.ofWithMetric.2 := WithMetric.ofWithMetric_injective ht₀
  have hv_ne0 : v (q₀.ofWithMetric.1, t₀) ≠ 0 := by
    simpa [v, u₀, hq₀_eq, WithMetric.toWithMetric_ofWithMetric] using hq₀
  have hx₀_mem : q₀.ofWithMetric.1 ∈ Set.Icc (-R) R :=
    Set.Ioo_subset_Icc_self (by by_contra hnot; exact hv_ne0 (hv_zero _ _ hnot))
  have hcont_t : Continuous (fun t : ℝ ↦ v (q₀.ofWithMetric.1, t)) :=
    hv_cont.comp (continuous_const.prodMk continuous_id)
  have ht_exists : ∃ t₁ ∈ Set.Ioo 0 p, v (q₀.ofWithMetric.1, t₁) ≠ 0 := by
    let k : ℤ := ⌊t₀ / p⌋
    set t' : ℝ := t₀ - k * p
    have ht'_ge : 0 ≤ t' := by
      have h1 := (le_div_iff₀ hp.out).mp (Int.floor_le (t₀ / p))
      dsimp only [t']; linarith
    have ht'_lt : t' < p := by
      have h1 := (div_lt_iff₀ hp.out).mp (Int.lt_floor_add_one (t₀ / p))
      dsimp only [t']; linarith
    have hv_t' : v (q₀.ofWithMetric.1, t') ≠ 0 := by
      have hcoe : (t' : AddCircle p) = (t₀ : AddCircle p) := by
        dsimp only [t']
        rw [QuotientAddGroup.eq_iff_sub_mem]
        simp only [sub_sub_cancel_left, neg_mem_iff]
        exact ⟨k, by simp [zsmul_eq_mul]⟩
      simpa [v, hcoe] using hv_ne0
    rcases eq_or_lt_of_le ht'_ge with ht'_eq | ht'_pos
    · have h0 : v (q₀.ofWithMetric.1, 0) ≠ 0 := by rwa [← ht'_eq] at hv_t'
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_t.continuousAt
        (|v (q₀.ofWithMetric.1, 0)|) (abs_pos.mpr h0)
      refine ⟨min (p / 2) (δ / 2),
        ⟨lt_min (half_pos hp.out) (half_pos hδ_pos),
          lt_of_le_of_lt (min_le_left _ _) (by linarith [hp.out])⟩, ?_⟩
      have hdist := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hp.out) (half_pos hδ_pos))]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
      intro hzero
      rw [hzero, Real.dist_eq, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    · exact ⟨t', ⟨ht'_pos, ht'_lt⟩, hv_t'⟩
  obtain ⟨t₁, ht₁_oo, ht₁_ne⟩ := ht_exists
  have hlt_t₁ : lhs t₁ < rhs t₁ := by
    have hslice := intervalIntegral_deriv_sq_mul_cosh_gt
      (contDiff_slice_hyperbolicCylinder hu₀_md t₁) (by linarith)
      (hv_zero (-R) t₁ (fun h ↦ lt_irrefl _ h.1))
      (hv_zero R t₁ (fun h ↦ lt_irrefl _ h.2)) hκ_pos
      ⟨q₀.ofWithMetric.1, hx₀_mem, ht₁_ne⟩
    rw [hκ_sq] at hslice
    calc lhs t₁ = ρ * ((ε / 4) * ∫ x in (-R)..R, v (x, t₁) ^ 2 * Real.cosh (κ * x)) := by
          dsimp only [lhs]; ring
      _ < rhs t₁ := mul_lt_mul_of_pos_left hslice hρ
  have hdiff_cont : Continuous (fun t ↦ rhs t - lhs t) := hrhs_cont.sub hlhs_cont
  have hsupp_open : IsOpen (Function.support (fun t ↦ rhs t - lhs t) ∩ Set.Ioo 0 p) :=
    (hdiff_cont.isOpen_preimage _ isOpen_ne).inter isOpen_Ioo
  have hsupp_pos : 0 < volume (Function.support (fun t ↦ rhs t - lhs t) ∩ Set.Ioc 0 p) := by
    refine lt_of_lt_of_le
      (hsupp_open.measure_pos volume ⟨t₁, sub_ne_zero.mpr hlt_t₁.ne', ht₁_oo⟩) ?_
    exact measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self)
  have hdiff_pos : 0 < ∫ t in (0 : ℝ)..p, (rhs t - lhs t) := by
    rw [intervalIntegral.integral_of_le hp.out.le]
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ sub_nonneg.mpr (hle_all t))
      hdiff_cont.integrableOn_Ioc).mpr hsupp_pos
  rw [intervalIntegral.integral_sub (hrhs_cont.intervalIntegrable _ _)
    (hlhs_cont.intervalIntegrable _ _)] at hdiff_pos
  exact sub_pos.mp hdiff_pos

/-- **Quarter Poincaré inequality on `SobolevH10` for hyperbolic cylinders**: for every
`w : SobolevH10 (𝓘(ℝ).prod 𝓘(ℝ)) Ω`,
`(ε / 4) * SobolevH10.massForm w w ≤ SobolevH10.dirichletForm w w`. -/
theorem quarter_mul_massForm_le_dirichletForm_sobolevH10_hyperbolicCylinder
    {p ρ : ℝ} [Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ} (hε : 0 < ε)
    (Ω : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)))
    (w : SobolevH10 (𝓘(ℝ).prod 𝓘(ℝ)) Ω) :
    (ε / 4) * SobolevH10.massForm w w ≤ SobolevH10.dirichletForm w w := by
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h u =>
    simpa only [SobolevH10.massForm_ofSmoothCompact, SobolevH10.dirichletForm_ofSmoothCompact]
      using quarter_mul_massBilinForm_le_dirichletBilinForm_hyperbolicCylinder hε Ω u

/-- **Lower bound on variational Dirichlet eigenvalues of hyperbolic cylinder domains**:
for every `k : ℕ`, if the `k`-th Courant–Fischer set of `Ω` is nonempty, then
`ε / 4 ≤ dirichletEigenvalue (𝓘(ℝ).prod 𝓘(ℝ)) Ω k`. -/
theorem quarter_le_dirichletEigenvalue_hyperbolicCylinder
    {p ρ : ℝ} [Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ} (hε : 0 < ε)
    (Ω : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε))) {k : ℕ}
    (hne : ((SobolevH10.dirichletForm (I := 𝓘(ℝ).prod 𝓘(ℝ)) (Ω := Ω)).toBilinForm.courantFischerSet
      (SobolevH10.massForm (I := 𝓘(ℝ).prod 𝓘(ℝ)) (Ω := Ω)).toBilinForm ⊤ k).Nonempty) :
    ε / 4 ≤ dirichletEigenvalue (𝓘(ℝ).prod 𝓘(ℝ)) Ω k := by
  rw [dirichletEigenvalue_def]
  exact LinearMap.BilinForm.le_courantFischer_of_forall_ker_le
    SobolevH10.isPosDefOn_massForm hne (fun _ ↦ 0)
    fun w _ _ ↦ quarter_mul_massForm_le_dirichletForm_sobolevH10_hyperbolicCylinder hε Ω w

private lemma setIntegral_hyperbolicCylinder_slice_eq
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ}
    {φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ} (hφ : Continuous φ)
    {S : Set ℝ} (hS : IsCompact S) :
    ∫ q in {q : WithMetric (hyperbolicCylinderMetric p ρ hρ ε) | q.ofWithMetric.1 ∈ S},
        φ q.ofWithMetric
        ∂riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)) =
      ∫ x in S, (ρ * Real.cosh (Real.sqrt ε * x)) *
        ∫ t in (0 : ℝ)..p,
          φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let dV := riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric g)
  have hK : IsCompact {q : WithMetric g | q.ofWithMetric.1 ∈ S} := by
    have heq : {q : WithMetric g | q.ofWithMetric.1 ∈ S} =
        (WithMetric.homeomorph g).symm '' (S ×ˢ Set.univ) := by
      ext q
      exact ⟨fun hq ↦ ⟨q.ofWithMetric, ⟨hq, trivial⟩, by simp⟩,
        by rintro ⟨z, hz, hzq⟩; simpa [← hzq] using hz.1⟩
    rw [heq]
    exact (hS.prod isCompact_univ).image (WithMetric.homeomorph g).symm.continuous
  have hint_on : IntegrableOn (fun q : WithMetric g ↦ φ q.ofWithMetric)
      {q : WithMetric g | q.ofWithMetric.1 ∈ S} dV :=
    (hφ.comp WithMetric.continuous_ofWithMetric).continuousOn.integrableOn_compact hK
  have hind : (fun q : WithMetric g ↦ ((S ×ˢ Set.univ).indicator φ) q.ofWithMetric) =
      ({q : WithMetric g | q.ofWithMetric.1 ∈ S}).indicator (fun q ↦ φ q.ofWithMetric) := by
    ext q; by_cases hq : q.ofWithMetric.1 ∈ S <;> simp [hq]
  have hint : Integrable
      (fun q : WithMetric g ↦ ((S ×ˢ Set.univ).indicator φ) q.ofWithMetric) dV := by
    rw [hind, integrable_indicator_iff hK.measurableSet]; exact hint_on
  rw [← integral_indicator hK.measurableSet, ← hind]
  have hcomp := integral_warpedCylinderMetric_intervalIntegral p
    (fun y ↦ ρ * Real.cosh (Real.sqrt ε * y)) (contDiff_hyperbolicWarp ρ ε)
    (pos_hyperbolicWarp hρ ε) hint
  change ∫ q, ((S ×ˢ Set.univ).indicator φ) q.ofWithMetric ∂dV = _ at hcomp
  rw [hcomp]
  have hinner : (fun x : ℝ ↦ (ρ * Real.cosh (Real.sqrt ε * x)) * ∫ t in (0 : ℝ)..p,
      ((S ×ˢ Set.univ).indicator φ)
        (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) =
      S.indicator (fun x : ℝ ↦ (ρ * Real.cosh (Real.sqrt ε * x)) * ∫ t in (0 : ℝ)..p,
        φ (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))) := by
    ext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; congr 1
      exact intervalIntegral.integral_congr fun t _ ↦
        Set.indicator_of_mem (Set.mem_prod.mpr ⟨hx, Set.mem_univ _⟩) _
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ t, ((S ×ˢ Set.univ).indicator φ)
          (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) = 0 :=
        fun t ↦ Set.indicator_of_notMem (fun h ↦ hx (Set.mem_prod.mp h).1) _
      simp [hzero]
  rw [hinner, integral_indicator hS.measurableSet]

/-- **2D hyperbolic collar shell cutoff inequality**: for any `C¹` function
`u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ` and `w > 0`,
`(ε / 4) ∫_{[-w, w] × S¹} u² dV` is bounded above by
`∫_{[-w, w] × S¹} ‖∇u‖² dV + 2 ∫_{w ≤ |x| ≤ w+1} (u² + ‖∇u‖²) dV`. -/
theorem hyperbolicCylinder_collar_cutoff_ineq
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ} (hε : 0 < ε)
    {u : ℝ × WithMetric (flatAddCircleMetric p) → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 u) {w : ℝ} (hw : 0 < w) :
    let M := WithMetric (hyperbolicCylinderMetric p ρ hρ ε)
    let dV := riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) M
    let collar : Set M := {q | |q.ofWithMetric.1| ≤ w}
    let shell : Set M := {q | w ≤ |q.ofWithMetric.1| ∧ |q.ofWithMetric.1| ≤ w + 1}
    (ε / 4) * ∫ q in collar, u q.ofWithMetric ^ 2 ∂dV ≤
      (∫ q in collar, ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2 ∂dV) +
        2 * ∫ q in shell,
          (u q.ofWithMetric ^ 2 +
            ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2) ∂dV := by
  intro M dV collar shell
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let κ : ℝ := Real.sqrt ε
  have hκ_sq : κ ^ 2 = ε := Real.sq_sqrt hε.le
  let G : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦
    ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g z)‖ ^ 2
  have hG_cont : Continuous G :=
    (continuous_norm_sq_mgradient (hu.comp WithMetric.contMDiff_ofWithMetric)).comp
      WithMetric.continuous_toWithMetric
  let v : ℝ × ℝ → ℝ := fun z ↦
    u (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))
  have hv_cont : Continuous v := continuous_slice_prod hu.continuous
  have hdv_cont := continuous_deriv_slice_hyperbolicCylinder hu
  have hcollar_eq : collar = {q : M | q.ofWithMetric.1 ∈ Set.Icc (-w) w} := by
    ext q; simp [collar, abs_le]
  have hshell_set : {x : ℝ | w ≤ |x| ∧ |x| ≤ w + 1} =
      Set.Icc (-(w + 1)) (-w) ∪ Set.Icc w (w + 1) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, abs_le, le_abs]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · right; exact ⟨h1, h3⟩
      · left; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
      · exact ⟨Or.inl h1, by linarith, h2⟩
  have hshell_compact : IsCompact {x : ℝ | w ≤ |x| ∧ |x| ≤ w + 1} := by
    rw [hshell_set]; exact isCompact_Icc.union isCompact_Icc
  have hmass_collar : ∫ q in collar, u q.ofWithMetric ^ 2 ∂dV =
      ∫ t in (0 : ℝ)..p, ρ * ∫ x in (-w)..w, v (x, t) ^ 2 * Real.cosh (κ * x) := by
    rw [hcollar_eq, setIntegral_hyperbolicCylinder_slice_eq (φ := fun z ↦ u z ^ 2)
      (hu.continuous.pow 2) isCompact_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    change ∫ x in (-w)..w, (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p, v (x, t) ^ 2 = _
    rw [← integral_rho_cosh_swap (F := fun z : ℝ × ℝ ↦ v z ^ 2)
      (hv_cont.pow 2) hp.out.le (by linarith)]
  have hgrad_collar : ∫ t in (0 : ℝ)..p, ρ * ∫ x in (-w)..w,
        deriv (fun s ↦ v (s, t)) x ^ 2 * Real.cosh (κ * x) ≤
      ∫ q in collar, ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2 ∂dV := by
    have h_eq := setIntegral_hyperbolicCylinder_slice_eq (ρ := ρ) (hρ := hρ) (ε := ε)
      hG_cont isCompact_Icc (S := Set.Icc (-w) w)
    rw [← hcollar_eq] at h_eq
    have hG_q : (fun q : M ↦ G q.ofWithMetric) =
        fun q : M ↦ ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2 := by
      ext q; dsimp only [G]
    rw [hG_q, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h_eq
    rw [h_eq]
    exact slice_grad_le_intervalIntegral hu (by linarith : -w ≤ w)
  let ψ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦ u z ^ 2 + G z
  let ψv : ℝ × ℝ → ℝ := fun z ↦
    ψ (z.1, WithMetric.toWithMetric (flatAddCircleMetric p) (z.2 : AddCircle p))
  have hψ_cont : Continuous ψ := (hu.continuous.pow 2).add hG_cont
  have hψv_cont : Continuous ψv := continuous_slice_prod hψ_cont
  have hshell_eq_rhs : ∫ t in (0 : ℝ)..p,
      ((ρ * ∫ x in (-(w + 1))..(-w), ψv (x, t) * Real.cosh (κ * x)) +
        (ρ * ∫ x in w..(w + 1), ψv (x, t) * Real.cosh (κ * x))) =
      ∫ q in shell,
        (u q.ofWithMetric ^ 2 +
          ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2) ∂dV := by
    have h_eq := setIntegral_hyperbolicCylinder_slice_eq (ρ := ρ) (hρ := hρ) (ε := ε)
      hψ_cont hshell_compact
    have hshell_eq : shell = {q : M | q.ofWithMetric.1 ∈ {x : ℝ | w ≤ |x| ∧ |x| ≤ w + 1}} := rfl
    have hψ_q : (fun q : M ↦ ψ q.ofWithMetric) =
        fun q : M ↦ u q.ofWithMetric ^ 2 +
          ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u ∘ WithMetric.ofWithMetric) q‖ ^ 2 := by
      ext q; dsimp only [ψ, G]
    rw [← hshell_eq, hψ_q] at h_eq
    rw [h_eq, hshell_set]
    have hΦ_cont := continuous_cosh_mul_integral_slice hψv_cont ρ κ p
    have hdisj : Disjoint (Set.Icc (-(w + 1)) (-w)) (Set.Icc w (w + 1)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    rw [setIntegral_union hdisj measurableSet_Icc hΦ_cont.integrableOn_Icc
      hΦ_cont.integrableOn_Icc]
    have hsub (a b : ℝ) (hab : a ≤ b) :
        (∫ t in (0 : ℝ)..p, ρ * ∫ x in a..b, ψv (x, t) * Real.cosh (κ * x)) =
          ∫ x in Set.Icc a b,
            (ρ * Real.cosh (κ * x)) * ∫ t in (0 : ℝ)..p, ψv (x, t) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      exact integral_rho_cosh_swap hψv_cont hp.out.le hab
    rw [intervalIntegral.integral_add
      ((continuous_rho_integral_cosh_mul hψv_cont ρ κ (-(w + 1)) (-w)).intervalIntegrable _ _)
      ((continuous_rho_integral_cosh_mul hψv_cont ρ κ w (w + 1)).intervalIntegrable _ _),
      hsub (-(w + 1)) (-w) (by linarith), hsub w (w + 1) (by linarith)]
  let L_t : ℝ → ℝ := fun t ↦ (ε / 4) * (ρ * ∫ x in (-w)..w, v (x, t) ^ 2 * Real.cosh (κ * x))
  let R_t : ℝ → ℝ := fun t ↦
    (ρ * ∫ x in (-w)..w, deriv (fun s ↦ v (s, t)) x ^ 2 * Real.cosh (κ * x)) +
      2 * ((ρ * ∫ x in (-(w + 1))..(-w), ψv (x, t) * Real.cosh (κ * x)) +
        (ρ * ∫ x in w..(w + 1), ψv (x, t) * Real.cosh (κ * x)))
  have hL_cont : Continuous L_t :=
    continuous_const.mul (continuous_rho_integral_cosh_mul (F := fun z : ℝ × ℝ ↦ v z ^ 2)
      (hv_cont.pow 2) ρ κ (-w) w)
  have h1_cont : Continuous (fun t ↦
      ρ * ∫ x in (-w)..w, deriv (fun s ↦ v (s, t)) x ^ 2 * Real.cosh (κ * x)) :=
    continuous_rho_integral_cosh_mul (F := fun z ↦ deriv (fun s ↦ v (s, z.2)) z.1 ^ 2)
      (hdv_cont.pow 2) ρ κ (-w) w
  have h2_cont : Continuous (fun t ↦
      2 * ((ρ * ∫ x in (-(w + 1))..(-w), ψv (x, t) * Real.cosh (κ * x)) +
        (ρ * ∫ x in w..(w + 1), ψv (x, t) * Real.cosh (κ * x)))) :=
    continuous_const.mul ((continuous_rho_integral_cosh_mul hψv_cont ρ κ (-(w + 1)) (-w)).add
      (continuous_rho_integral_cosh_mul hψv_cont ρ κ w (w + 1)))
  have hpt : ∀ t : ℝ, L_t t ≤ R_t t := fun t ↦ by
    have h1d := intervalIntegral_mul_cosh_collar_le (contDiff_slice_hyperbolicCylinder hu t) hw κ
    rw [hκ_sq] at h1d
    have hmono (a b : ℝ) (hab : a ≤ b) :
        ∫ x in a..b, (v (x, t) ^ 2 + deriv (fun s ↦ v (s, t)) x ^ 2) * Real.cosh (κ * x) ≤
          ∫ x in a..b, ψv (x, t) * Real.cosh (κ * x) := by
      have hF1 : Continuous (fun x : ℝ ↦
          (v (x, t) ^ 2 + deriv (fun s ↦ v (s, t)) x ^ 2) * Real.cosh (κ * x)) :=
        (((hv_cont.comp (continuous_id.prodMk continuous_const)).pow 2).add
          ((hdv_cont.comp (continuous_id.prodMk continuous_const)).pow 2)).mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      have hF2 : Continuous (fun x : ℝ ↦ ψv (x, t) * Real.cosh (κ * x)) :=
        (hψv_cont.comp (continuous_id.prodMk continuous_const)).mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      refine intervalIntegral.integral_mono_on hab (hF1.intervalIntegrable _ _)
        (hF2.intervalIntegrable _ _) fun x _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.cosh_pos _).le
      have hd := deriv_slice_le_norm_sq_mgradient_hyperbolicCylinder hu (ρ := ρ) (hρ := hρ)
        (ε := ε) x t
      change deriv (fun s ↦ v (s, t)) x ^ 2 ≤
        G (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p)) at hd
      dsimp only [ψv, ψ]
      change v (x, t) ^ 2 + deriv (fun s ↦ v (s, t)) x ^ 2 ≤
        v (x, t) ^ 2 + G (x, WithMetric.toWithMetric (flatAddCircleMetric p) (t : AddCircle p))
      linarith [hd]
    have hmul := mul_le_mul_of_nonneg_left h1d hρ.le
    have hml := mul_le_mul_of_nonneg_left (hmono (-(w + 1)) (-w) (by linarith)) hρ.le
    have hmr := mul_le_mul_of_nonneg_left (hmono w (w + 1) (by linarith)) hρ.le
    dsimp only [L_t, R_t]
    linarith
  have hR_cont : Continuous R_t := h1_cont.add h2_cont
  have hint_eq := intervalIntegral.integral_mono_on hp.out.le
    (hL_cont.intervalIntegrable (μ := volume) _ _)
    (hR_cont.intervalIntegrable (μ := volume) _ _) fun t _ ↦ hpt t
  rw [hmass_collar, ← intervalIntegral.integral_const_mul (ε / 4)]
  refine hint_eq.trans ?_
  dsimp only [R_t]
  rw [intervalIntegral.integral_add (h1_cont.intervalIntegrable _ _)
    (h2_cont.intervalIntegrable _ _), intervalIntegral.integral_const_mul 2, hshell_eq_rhs]
  exact add_le_add hgrad_collar le_rfl

end HyperbolicCylinderPoincare

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def radialProfile (κ L x : ℝ) : ℝ :=
  unitBump (x / L) / Real.sqrt (Real.cosh (κ * x))

private lemma contDiff_radialProfile (κ L : ℝ) : ContDiff ℝ ∞ (radialProfile κ L) :=
  (unitBump.contDiff.comp (contDiff_id.div_const L)).div
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).sqrt
      fun _ ↦ (Real.cosh_pos _).ne')
    fun _ ↦ (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'

private lemma radialProfile_zero_of_abs_ge {κ L x : ℝ} (hL : 0 < L) (hx : 2 * L ≤ |x|) :
    radialProfile κ L x = 0 := by
  have hdist : 2 ≤ dist (x / L) 0 := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL]
    exact (le_div_iff₀ hL).mpr hx
  simp [radialProfile, unitBump.zero_of_le_dist hdist]

private def hyperbolicCylinderRadialTest (p : ℝ) [Fact (0 < p)] (ρ : ℝ) (hρ : 0 < ρ)
    (ε : ℝ) {L : ℝ} (hL : 0 < L) :
    SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ))
      (⊤ : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε))) :=
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let f : C^∞⟮𝓘(ℝ).prod 𝓘(ℝ), WithMetric g; ℝ⟯ :=
    ⟨fun q ↦ radialProfile (Real.sqrt ε) L q.ofWithMetric.1,
      (contMDiff_iff_contDiff.mpr (contDiff_radialProfile (Real.sqrt ε) L)).comp
        (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)⟩
  have hK :
      IsCompact ((WithMetric.homeomorph g).symm '' (Set.Icc (-(2 * L)) (2 * L) ×ˢ Set.univ)) :=
    (isCompact_Icc.prod isCompact_univ).image (WithMetric.homeomorph g).symm.continuous
  have hsupp : HasCompactSupport (f : WithMetric g → ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun q hq ↦ ?_
    by_contra hnot
    have hge : 2 * L ≤ |q.ofWithMetric.1| := by
      by_contra hlt; push Not at hlt
      exact hnot ⟨q.ofWithMetric, ⟨⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩, Set.mem_univ _⟩,
        by simp⟩
    exact hq (radialProfile_zero_of_abs_ge hL hge)
  SmoothCompactSupport.mk f hsupp (Set.subset_univ _)

private lemma hyperbolicCylinderRadialTest_apply (p : ℝ) [Fact (0 < p)] (ρ : ℝ) (hρ : 0 < ρ)
    (ε : ℝ) {L : ℝ} (hL : 0 < L) (q : WithMetric (hyperbolicCylinderMetric p ρ hρ ε)) :
    hyperbolicCylinderRadialTest p ρ hρ ε hL q =
      radialProfile (Real.sqrt ε) L q.ofWithMetric.1 := by
  dsimp only [hyperbolicCylinderRadialTest]
  exact congrFun (SmoothCompactSupport.coe_mk _ _ _) q

private lemma hyperbolicCylinderRadialTest_ne_zero (p : ℝ) [Fact (0 < p)] (ρ : ℝ) (hρ : 0 < ρ)
    (ε : ℝ) {L : ℝ} (hL : 0 < L) :
    hyperbolicCylinderRadialTest p ρ hρ ε hL ≠ 0 := by
  intro h0
  let q₀ : WithMetric (hyperbolicCylinderMetric p ρ hρ ε) :=
    WithMetric.toWithMetric _ (0, WithMetric.toWithMetric (flatAddCircleMetric p) 0)
  have hval := congrArg (fun w : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ ↦ w q₀) h0
  have h1 : hyperbolicCylinderRadialTest p ρ hρ ε hL q₀ = 1 := by
    rw [hyperbolicCylinderRadialTest_apply]
    have hb : unitBump (0 : ℝ) = 1 :=
      unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [radialProfile, q₀, hb]
  rw [h1, SmoothCompactSupport.coe_zero, Pi.zero_apply] at hval
  norm_num at hval

private lemma integral_radial_hyperbolicCylinder {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ}
    {ε L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_zero : ∀ x, 2 * L ≤ |x| → ψ x = 0) :
    ∫ q : WithMetric (hyperbolicCylinderMetric p ρ hρ ε), ψ q.ofWithMetric.1
      ∂riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric (hyperbolicCylinderMetric p ρ hρ ε)) =
      ρ * p * ∫ x in (-(2 * L))..(2 * L), ψ x * Real.cosh (Real.sqrt ε * x) := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let φ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ := fun z ↦ ψ z.1
  have hφ_cont : Continuous φ := hψ_cont.comp continuous_fst
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(2 * L)) (b := 2 * L)).prod isCompact_univ) fun z hz ↦ ?_
    by_contra hnot
    have hge : 2 * L ≤ |z.1| := by
      by_contra hlt; push Not at hlt
      exact hnot ⟨⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩, trivial⟩
    exact hz (hψ_zero z.1 hge)
  have hcomp := integral_warpedCylinderMetric_of_hasCompactSupport p
    (fun y ↦ ρ * Real.cosh (Real.sqrt ε * y)) (contDiff_hyperbolicWarp ρ ε)
    (pos_hyperbolicWarp hρ ε) hφ_cont hφ_supp
  change ∫ q : WithMetric g, φ q.ofWithMetric
    ∂riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric g) = _ at hcomp
  rw [hcomp]
  have hsimp : (fun x : ℝ ↦ (ρ * Real.cosh (Real.sqrt ε * x)) * ∫ _ in (0 : ℝ)..p, ψ x) =
      fun x : ℝ ↦ (ρ * p) * (ψ x * Real.cosh (Real.sqrt ε * x)) := by
    ext x; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rw [hsimp, integral_const_mul, integral_eq_intervalIntegral_of_support_subset
    (a := -(2 * L)) (b := 2 * L) (by linarith) fun x hx ↦ ?_]
  have hge : 2 * L ≤ |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  simp [hψ_zero x hge]

private lemma mass_hyperbolicCylinderRadialTest {p ρ : ℝ} [Fact (0 < p)] {hρ : 0 < ρ}
    {ε L : ℝ} (hL : 0 < L) :
    massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ (hyperbolicCylinderRadialTest p ρ hρ ε hL)
        (hyperbolicCylinderRadialTest p ρ hρ ε hL) =
      ρ * p * ∫ x in (-(2 * L))..(2 * L),
        radialProfile (Real.sqrt ε) L x ^ 2 * Real.cosh (Real.sqrt ε * x) := by
  rw [massBilinForm_apply]
  have hcont : Continuous (fun x : ℝ ↦ radialProfile (Real.sqrt ε) L x ^ 2) :=
    (contDiff_radialProfile (Real.sqrt ε) L).continuous.pow 2
  have hzero : ∀ x, 2 * L ≤ |x| → radialProfile (Real.sqrt ε) L x ^ 2 = 0 := fun x hx ↦ by
    rw [radialProfile_zero_of_abs_ge hL hx, zero_pow two_ne_zero]
  have heq : (fun q : WithMetric (hyperbolicCylinderMetric p ρ hρ ε) ↦
      hyperbolicCylinderRadialTest p ρ hρ ε hL q *
        hyperbolicCylinderRadialTest p ρ hρ ε hL q) =
      fun q ↦ radialProfile (Real.sqrt ε) L q.ofWithMetric.1 ^ 2 := by
    ext q; rw [hyperbolicCylinderRadialTest_apply, sq]
  rw [heq]
  exact integral_radial_hyperbolicCylinder hL hcont hzero

private lemma dirichlet_hyperbolicCylinderRadialTest {p ρ : ℝ} [Fact (0 < p)] {hρ : 0 < ρ}
    {ε L : ℝ} (hL : 0 < L) :
    dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ (hyperbolicCylinderRadialTest p ρ hρ ε hL)
        (hyperbolicCylinderRadialTest p ρ hρ ε hL) =
      ρ * p * ∫ x in (-(2 * L))..(2 * L),
        deriv (radialProfile (Real.sqrt ε) L) x ^ 2 * Real.cosh (Real.sqrt ε * x) := by
  let g := hyperbolicCylinderMetric p ρ hρ ε
  let u := hyperbolicCylinderRadialTest p ρ hρ ε hL
  have hf_cd := contDiff_radialProfile (Real.sqrt ε) L
  have hcont : Continuous (fun x : ℝ ↦ deriv (radialProfile (Real.sqrt ε) L) x ^ 2) :=
    (hf_cd.continuous_deriv (by simp)).pow 2
  have hzero : ∀ x, 2 * L ≤ |x| → deriv (radialProfile (Real.sqrt ε) L) x ^ 2 = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx with _ | hgt
    · have hmin : IsMinOn (radialProfile (Real.sqrt ε) L) Set.univ x := by
        intro y _
        rw [radialProfile_zero_of_abs_ge hL hx]
        exact div_nonneg unitBump.nonneg (Real.sqrt_nonneg _)
      rw [(hmin.isLocalMin Filter.univ_mem).deriv_eq_zero, zero_pow two_ne_zero]
    · have hev : radialProfile (Real.sqrt ε) L =ᶠ[𝓝 x] 0 := by
        refine Filter.eventually_iff_exists_mem.mpr ⟨{y | 2 * L < |y|},
          (isOpen_lt continuous_const continuous_abs).mem_nhds hgt,
          fun y hy ↦ radialProfile_zero_of_abs_ge hL (le_of_lt hy)⟩
      rw [hev.deriv_eq]
      change deriv (fun _ : ℝ ↦ (0 : ℝ)) x ^ 2 = 0
      simp
  rw [dirichletBilinForm_apply]
  have heq : (fun q : WithMetric g ↦
      ⟪mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u : WithMetric g → ℝ) q,
        mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u : WithMetric g → ℝ) q⟫_ℝ) =
      fun q : WithMetric g ↦ deriv (radialProfile (Real.sqrt ε) L) q.ofWithMetric.1 ^ 2 := by
    ext q
    rw [real_inner_self_eq_norm_sq]
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective q.ofWithMetric.2.ofWithMetric
    let u₀ : ℝ × WithMetric (flatAddCircleMetric p) → ℝ :=
      fun z ↦ radialProfile (Real.sqrt ε) L z.1
    have hu₀_at : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) u₀ q.ofWithMetric :=
      ((contMDiff_iff_contDiff.mpr hf_cd).comp contMDiff_fst).mdifferentiable (by simp) _
    have hu_eq : (u : WithMetric g → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
      funext fun w ↦ hyperbolicCylinderRadialTest_apply p ρ hρ ε hL w
    rw [hu_eq]
    have hnorm := norm_sq_mgradient_warpedCylinderMetric p
      (fun y ↦ ρ * Real.cosh (Real.sqrt ε * y)) (contDiff_hyperbolicWarp ρ ε)
      (pos_hyperbolicWarp hρ ε) ht₀ hu₀_at
    change ‖mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (u₀ ∘ WithMetric.ofWithMetric) q‖ ^ 2 = _ at hnorm
    rw [hnorm]
    simp [u₀]
  rw [heq]
  exact integral_radial_hyperbolicCylinder hL hcont hzero

private lemma deriv_radialProfile_identity {κ L x : ℝ} (hL : 0 < L) :
    deriv (radialProfile κ L) x * Real.sqrt (Real.cosh (κ * x)) +
        (κ / 2) * radialProfile κ L x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x)) =
      deriv (unitBump : ℝ → ℝ) (x / L) / L := by
  have hcosh : 0 < Real.cosh (κ * x) := Real.cosh_pos _
  have hsqrt : Real.sqrt (Real.cosh (κ * x)) ≠ 0 := (Real.sqrt_pos.mpr hcosh).ne'
  have hb : HasDerivAt (fun t ↦ (unitBump : ℝ → ℝ) (t / L))
      (deriv (unitBump : ℝ → ℝ) (x / L) * (1 / L)) x := by
    have h1 : HasDerivAt (unitBump : ℝ → ℝ) (deriv (unitBump : ℝ → ℝ) (x / L)) (x / L) :=
      ((unitBump.contDiff (n := 1)).differentiable one_ne_zero (x / L)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ t / L) (1 / L) x := by
      simpa using (hasDerivAt_id x).div_const L
    exact HasDerivAt.comp (h₂ := (unitBump : ℝ → ℝ)) (h := fun t : ℝ ↦ t / L) x h1 h2
  have hc : HasDerivAt (fun t ↦ Real.sqrt (Real.cosh (κ * t)))
      ((Real.sinh (κ * x) * κ) / (2 * Real.sqrt (Real.cosh (κ * x)))) x := by
    have h1 : HasDerivAt (fun t ↦ Real.cosh (κ * t)) (Real.sinh (κ * x) * κ) x :=
      (Real.hasDerivAt_cosh (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ)
    exact (h1.sqrt hcosh.ne').congr_deriv (by ring)
  have hderiv : deriv (radialProfile κ L) x =
      ((deriv (unitBump : ℝ → ℝ) (x / L) * (1 / L)) * Real.sqrt (Real.cosh (κ * x)) -
        unitBump (x / L) * ((Real.sinh (κ * x) * κ) / (2 * Real.sqrt (Real.cosh (κ * x))))) /
        Real.cosh (κ * x) := by
    have hd := (hb.div hc hsqrt).deriv
    change deriv (radialProfile κ L) x = _ at hd
    rw [hd, Real.sq_sqrt hcosh.le]
  rw [hderiv]
  change (((deriv (unitBump : ℝ → ℝ) (x / L) * (1 / L)) * Real.sqrt (Real.cosh (κ * x)) -
      unitBump (x / L) * ((Real.sinh (κ * x) * κ) / (2 * Real.sqrt (Real.cosh (κ * x))))) /
      Real.cosh (κ * x)) * Real.sqrt (Real.cosh (κ * x)) +
      (κ / 2) * (unitBump (x / L) / Real.sqrt (Real.cosh (κ * x))) *
        Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x)) =
    deriv (unitBump : ℝ → ℝ) (x / L) / L
  field_simp [hcosh.ne', hsqrt, hL.ne']
  rw [Real.sq_sqrt (Real.cosh_pos _).le]
  ring

private lemma integral_inv_cosh_sq_le {κ a b : ℝ} (hκ : 0 < κ) :
    ∫ x in a..b, (Real.cosh (κ * x))⁻¹ ^ 2 ≤ 2 / κ := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t ↦ (Real.sinh (κ * t) / Real.cosh (κ * t)) / κ)
        ((Real.cosh (κ * x))⁻¹ ^ 2) x := fun x ↦ by
    have hcosh : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : HasDerivAt (fun t ↦ Real.sinh (κ * t)) (Real.cosh (κ * x) * κ) x :=
      (Real.hasDerivAt_sinh (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ)
    have h2 : HasDerivAt (fun t ↦ Real.cosh (κ * t)) (Real.sinh (κ * x) * κ) x :=
      (Real.hasDerivAt_cosh (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ)
    refine ((h1.div h2 hcosh).div_const κ).congr_deriv ?_
    have hcs : Real.cosh (κ * x) ^ 2 - Real.sinh (κ * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    field_simp [hcosh, hκ.ne']
    linear_combination hcs
  have hcont : Continuous (fun x ↦ (Real.cosh (κ * x))⁻¹ ^ 2) :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      fun _ ↦ (Real.cosh_pos _).ne').pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable a b)]
  have hbd : ∀ y : ℝ, |Real.sinh y / Real.cosh y| ≤ 1 := fun y ↦ by
    have hcosh : 0 < Real.cosh y := Real.cosh_pos y
    rw [abs_div, abs_of_pos hcosh, div_le_one hcosh]
    have hsq : Real.sinh y ^ 2 ≤ Real.cosh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y]
    nlinarith [abs_nonneg (Real.sinh y), sq_abs (Real.sinh y)]
  have ha := abs_le.mp (hbd (κ * a))
  have hb := abs_le.mp (hbd (κ * b))
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hκ.le

/-- **Concrete `[Nontrivial]` non-vacuity witness**: on the unit hyperbolic cylinder
(`p = 1`, `ρ = 1`, `ε = 1`), there exists a nonzero `u : SmoothCompactSupport` on `⊤` satisfying
the strict quarter Poincaré inequality `(1 / 4) * massBilinForm u u < dirichletBilinForm u u`. -/
theorem witness_quarter_poincare_unitHyperbolicCylinder :
    ∃ u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ))
        (⊤ : Opens (WithMetric (hyperbolicCylinderMetric 1 1 zero_lt_one 1))),
      u ≠ 0 ∧
        (1 / 4 : ℝ) * massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ u u <
          dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ u u := by
  let u := hyperbolicCylinderRadialTest 1 1 zero_lt_one 1 zero_lt_one
  have hu : u ≠ 0 := hyperbolicCylinderRadialTest_ne_zero 1 1 zero_lt_one 1 zero_lt_one
  exact ⟨u, hu, quarter_mul_massBilinForm_lt_dirichletBilinForm_hyperbolicCylinder
    zero_lt_one ⊤ hu⟩

/-- **Sharpness of `ε / 4`**: on `WithMetric (hyperbolicCylinderMetric p ρ hρ ε)` (`ε > 0`), for
every `δ > 0` there exists a nonzero `u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ)) ⊤` such that
`dirichletBilinForm u u < (ε / 4 + δ) * massBilinForm u u`. -/
theorem sharpness_quarter_poincare_hyperbolicCylinder
    {p ρ : ℝ} [hp : Fact (0 < p)] {hρ : 0 < ρ} {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : SmoothCompactSupport (𝓘(ℝ).prod 𝓘(ℝ))
        (⊤ : Opens (WithMetric (hyperbolicCylinderMetric p ρ hρ ε))),
      u ≠ 0 ∧
        dirichletBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ u u <
          (ε / 4 + δ) * massBilinForm (𝓘(ℝ).prod 𝓘(ℝ)) ⊤ u u := by
  let κ : ℝ := Real.sqrt ε
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hε
  have hκ_sq : κ ^ 2 = ε := Real.sq_sqrt hε.le
  let C₀ : ℝ := ∫ y in (-2 : ℝ)..2, deriv (unitBump : ℝ → ℝ) y ^ 2
  have hC₀_nonneg : 0 ≤ C₀ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  let L : ℝ := max 1 ((C₀ + (ε / 4) * (2 / κ) + 1) / (2 * δ))
  have hL_ge : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge
  have hL_big : C₀ + (ε / 4) * (2 / κ) + 1 ≤ 2 * δ * L := by
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * δ)).mp
      (le_max_right 1 ((C₀ + (ε / 4) * (2 / κ) + 1) / (2 * δ)))
    linarith
  let u := hyperbolicCylinderRadialTest p ρ hρ ε hL_pos
  have hu : u ≠ 0 := hyperbolicCylinderRadialTest_ne_zero p ρ hρ ε hL_pos
  refine ⟨u, hu, ?_⟩
  rw [dirichlet_hyperbolicCylinderRadialTest hL_pos, mass_hyperbolicCylinderRadialTest hL_pos]
  let f : ℝ → ℝ := radialProfile κ L
  have hf_cd : ContDiff ℝ 1 f := (contDiff_radialProfile κ L).of_le (by simp)
  have heq := intervalIntegral_hyperbolicWeightedPoincare_eq hf_cd
    (a := -(2 * L)) (b := 2 * L) (κ := κ)
  have ha : f (-(2 * L)) = 0 :=
    radialProfile_zero_of_abs_ge hL_pos (by rw [abs_neg, abs_of_pos (by positivity)])
  have hb : f (2 * L) = 0 :=
    radialProfile_zero_of_abs_ge hL_pos (by rw [abs_of_pos (by positivity)])
  rw [ha, hb, hκ_sq] at heq
  simp only [zero_pow two_ne_zero, zero_mul, sub_zero, mul_zero, add_zero] at heq
  have hcosh_cont : Continuous (fun x ↦ Real.cosh (κ * x)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hsplit : ∫ x in (-(2 * L))..(2 * L),
        f x ^ 2 * (Real.cosh (κ * x) + (Real.cosh (κ * x))⁻¹) =
      (∫ x in (-(2 * L))..(2 * L), f x ^ 2 * Real.cosh (κ * x)) +
        ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * (Real.cosh (κ * x))⁻¹ := by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add
      ((hf_cd.continuous.pow 2).mul hcosh_cont |>.intervalIntegrable _ _)
      ((hf_cd.continuous.pow 2).mul (hcosh_cont.inv₀ fun _ ↦ (Real.cosh_pos _).ne')
        |>.intervalIntegrable _ _)
  rw [hsplit, mul_add] at heq
  have hterm1 : ∫ x in (-(2 * L))..(2 * L),
      (deriv f x * Real.sqrt (Real.cosh (κ * x)) +
        (κ / 2) * f x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x))) ^ 2 ≤ C₀ := by
    have hcongr : ∫ x in (-(2 * L))..(2 * L),
        (deriv f x * Real.sqrt (Real.cosh (κ * x)) +
          (κ / 2) * f x * Real.sinh (κ * x) / Real.sqrt (Real.cosh (κ * x))) ^ 2 =
        L⁻¹ ^ 2 * ∫ x in (-(2 * L))..(2 * L), deriv (unitBump : ℝ → ℝ) (x / L) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [deriv_radialProfile_identity hL_pos]; ring
    have hcomp : ∫ x in (-(2 * L))..(2 * L), deriv (unitBump : ℝ → ℝ) (x / L) ^ 2 = L * C₀ := by
      have hc := intervalIntegral.integral_comp_div (fun y ↦ deriv (unitBump : ℝ → ℝ) y ^ 2)
        (a := -(2 * L)) (b := 2 * L) hL_pos.ne'
      have ha' : -(2 * L) / L = -2 := by field_simp [hL_pos.ne']
      have hb' : 2 * L / L = 2 := by field_simp [hL_pos.ne']
      rw [ha', hb', smul_eq_mul] at hc
      exact hc
    rw [hcongr, hcomp, show L⁻¹ ^ 2 * (L * C₀) = C₀ / L by field_simp [hL_pos.ne']]
    exact div_le_self hC₀_nonneg hL_ge
  have hterm3 : ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * (Real.cosh (κ * x))⁻¹ ≤ 2 / κ := by
    have hf_le : ∀ x ∈ Set.Icc (-(2 * L)) (2 * L),
        f x ^ 2 * (Real.cosh (κ * x))⁻¹ ≤ (Real.cosh (κ * x))⁻¹ ^ 2 := fun x _ ↦ by
      have hcosh : 0 < Real.cosh (κ * x) := Real.cosh_pos _
      have hb_sq : unitBump (x / L) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ unitBump (x / L) := unitBump.nonneg
        have h1 : unitBump (x / L) ≤ 1 := unitBump.le_one
        nlinarith
      have hfeq : f x ^ 2 * (Real.cosh (κ * x))⁻¹ =
          unitBump (x / L) ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2 := by
        dsimp only [f, radialProfile]; rw [div_pow, Real.sq_sqrt hcosh.le]; ring
      rw [hfeq]; exact mul_le_of_le_one_left (sq_nonneg _) hb_sq
    have h1 : ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * (Real.cosh (κ * x))⁻¹ ≤
        ∫ x in (-(2 * L))..(2 * L), (Real.cosh (κ * x))⁻¹ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith)
        ((hf_cd.continuous.pow 2).mul (hcosh_cont.inv₀ fun _ ↦ (Real.cosh_pos _).ne')
          |>.intervalIntegrable (μ := volume) _ _)
        (((hcosh_cont.inv₀ fun _ ↦ (Real.cosh_pos _).ne').pow 2).intervalIntegrable
          (μ := volume) _ _) hf_le
    exact h1.trans (integral_inv_cosh_sq_le hκ_pos)
  have hmass_ge : 2 * L ≤ ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * Real.cosh (κ * x) := by
    have hfeq : ∀ x, f x ^ 2 * Real.cosh (κ * x) = unitBump (x / L) ^ 2 := fun x ↦ by
      dsimp only [f, radialProfile]
      rw [div_pow, Real.sq_sqrt (Real.cosh_pos _).le, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    simp_rw [hfeq]
    have hcont_b : Continuous (fun x ↦ unitBump (x / L) ^ 2) :=
      ((unitBump.contDiff (n := 1)).continuous.comp (continuous_id.div_const L)).pow 2
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_b.intervalIntegrable (μ := volume) (-(2 * L)) (-L))
      (hcont_b.intervalIntegrable (μ := volume) (-L) L)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_b.intervalIntegrable (μ := volume) (-(2 * L)) L)
      (hcont_b.intervalIntegrable (μ := volume) L (2 * L))
    have hnn1 : 0 ≤ ∫ x in (-(2 * L))..(-L), unitBump (x / L) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ x in L..(2 * L), unitBump (x / L) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hmid : ∫ x in (-L)..L, unitBump (x / L) ^ 2 = 2 * L := by
      have hcongr : ∫ x in (-L)..L, unitBump (x / L) ^ 2 = ∫ _ in (-L)..L, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hmem : x / L ∈ Metric.closedBall (0 : ℝ) 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hL_pos,
            div_le_one hL_pos]
          exact abs_le.mpr hx
        rw [unitBump.one_of_mem_closedBall hmem, one_pow]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have h1d_lt : ∫ x in (-(2 * L))..(2 * L), deriv f x ^ 2 * Real.cosh (κ * x) <
      (ε / 4 + δ) * ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * Real.cosh (κ * x) := by
    let Im : ℝ := ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * Real.cosh (κ * x)
    have hrem : C₀ + (ε / 4) * (2 / κ) < δ * Im := by
      change C₀ + (ε / 4) * (2 / κ) < δ * ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * Real.cosh (κ * x)
      nlinarith [mul_le_mul_of_nonneg_left hmass_ge hδ.le]
    have h3 : (ε / 4) * ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * (Real.cosh (κ * x))⁻¹ ≤
        (ε / 4) * (2 / κ) := mul_le_mul_of_nonneg_left hterm3 (by positivity)
    have hupper : ∫ x in (-(2 * L))..(2 * L), deriv f x ^ 2 * Real.cosh (κ * x) ≤
        C₀ + ((ε / 4) * Im + (ε / 4) * (2 / κ)) := by
      rw [heq]
      exact add_le_add hterm1 (add_le_add le_rfl h3)
    have heq1 : C₀ + ((ε / 4) * Im + (ε / 4) * (2 / κ)) =
        (C₀ + (ε / 4) * (2 / κ)) + (ε / 4) * Im := by
      rw [add_comm ((ε / 4) * Im), ← add_assoc]
    have heq2 : δ * Im + (ε / 4) * Im = (ε / 4 + δ) * Im := by
      rw [← add_mul, add_comm δ]
    exact ((hupper.trans_eq heq1).trans_lt (add_lt_add_of_lt_of_le hrem le_rfl)).trans_eq heq2
  have hrp : 0 < ρ * p := mul_pos hρ hp.out
  have hfinal := mul_lt_mul_of_pos_left h1d_lt hrp
  change ρ * p * ∫ x in (-(2 * L))..(2 * L), deriv f x ^ 2 * Real.cosh (κ * x) <
      (ε / 4 + δ) * (ρ * p * ∫ x in (-(2 * L))..(2 * L), f x ^ 2 * Real.cosh (κ * x))
  exact hfinal.trans_eq (mul_left_comm (ρ * p) (ε / 4 + δ) _)

end Witnesses

end TauCeti.Manifold

end
