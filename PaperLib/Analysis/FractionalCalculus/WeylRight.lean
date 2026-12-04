module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Right-Sided Half-Line Weyl Fractional Integrals and Semigroup Law

Develops the right-sided half-line ($b = +\infty$) Weyl fractional integral
$(I_-^\alpha f)(x) = \Gamma(\alpha)^{-1} \int_x^\infty (t - x)^{\alpha - 1} f(t)\,\mathrm{d}t$
and its pointwise integrability predicate on normed vector spaces and Banach spaces over
$\mathbb{R}$: shift representation on $(0, \infty)$, order-$1$ reduction, linearity, locality on
$(x, \infty)$, translation covariance, dilation homogeneity, positivity and monotonicity,
exponential eigenfunctions and inverse-power evaluations via Euler's second Beta integral, infrared
non-integrability witnesses, the two-point Euler Beta kernel identity on $(x, t)$, the Banach-space
Fubini–Beta semigroup law $I_-^\alpha(I_-^\beta f) = I_-^{\alpha + \beta} f$, and the
order-lowering differentiation identity $-\frac{\mathrm{d}}{\mathrm{d}x}(I_-^{\alpha + 1} f) =
I_-^\alpha f$.

## Main declarations

- `MeasureTheory.weylIntegralRight`, `MeasureTheory.WeylIntegrableRightAt`,
  `MeasureTheory.weylIntegrableRightAtSubmodule`, `MeasureTheory.weylIntegralRightLinearMap`:
  right-sided half-line Weyl fractional integral, pointwise integrability predicate, and bundled
  $\mathbb{R}$-linear evaluation operator.
- `MeasureTheory.weylIntegrableRightAt_iff_integrableOn_Ioi_zero`,
  `MeasureTheory.weylIntegralRight_eq_integral_Ioi_zero`,
  `MeasureTheory.weylIntegralRight_one`, `MeasureTheory.weylIntegrableRightAt_one_iff`,
  `MeasureTheory.weylIntegralRight_comp_add_right`,
  `MeasureTheory.weylIntegralRight_comp_mul_left`,
  `MeasureTheory.weylIntegralRight_nonneg`, `MeasureTheory.weylIntegralRight_mono`: half-line
  shift representation, order-$1$ specialization, translation/dilation symmetries, and order
  properties.
- `MeasureTheory.weylIntegrableRightAt_exp_neg_mul`,
  `MeasureTheory.weylIntegralRight_exp_neg_mul`,
  `MeasureTheory.weylIntegrableRightAt_exp_neg_mul_iff`,
  `MeasureTheory.not_weylIntegrableRightAt_const_one`,
  `MeasureTheory.not_weylIntegrableRightAt_exp_neg_mul_of_nonpos`,
  `MeasureTheory.weylIntegrableRightAt_sub_rpow_neg_iff`,
  `MeasureTheory.weylIntegralRight_sub_rpow_neg`: exponential eigenfunctions, inverse-power rules,
  and sharp infrared divergence witnesses.
- `MeasureTheory.integral_Ioo_sub_rpow_mul_sub_rpow`,
  `MeasureTheory.weylIntegralRight_semigroup`,
  `MeasureTheory.weylIntegralRight_semigroup_of_weylIntegrableRightAt`,
  `MeasureTheory.weylIntegralRight_semigroup_of_nonneg`,
  `MeasureTheory.hasDerivAt_weylIntegralRight_add_one`: two-point Beta kernel identity, half-line
  semigroup law, and differentiation formula.
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Definitions, Integrability Characterizations, and Basic Symmetries -/

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-sided half-line ($b = +\infty$) Weyl fractional integral of real order
$\alpha \in \mathbb{R}$:
$(I_-^\alpha f)(x) = \Gamma(\alpha)^{-1} \int_x^\infty (t - x)^{\alpha - 1} f(t)\,\mathrm{d}t$. -/
noncomputable def weylIntegralRight (α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (Real.Gamma α)⁻¹ • ∫ t in Ioi x, (t - x) ^ (α - 1) • f t

/-- Function-level unfolding of `MeasureTheory.weylIntegralRight`. -/
theorem weylIntegralRight_def (α : ℝ) (f : ℝ → E) :
    weylIntegralRight α f =
      fun x ↦ (Real.Gamma α)⁻¹ • ∫ t in Ioi x, (t - x) ^ (α - 1) • f t :=
  rfl

@[simp, grind =]
theorem weylIntegralRight_apply (α : ℝ) (f : ℝ → E) (x : ℝ) :
    weylIntegralRight α f x = (Real.Gamma α)⁻¹ • ∫ t in Ioi x, (t - x) ^ (α - 1) • f t :=
  rfl

/-- Pointwise integrability predicate for the right-sided half-line Weyl fractional integral of
order $\alpha \in \mathbb{R}$ at $x \in \mathbb{R}$: Bochner integrability of
$t \mapsto (t - x)^{\alpha - 1} f(t)$ on $(x, \infty)$. -/
def WeylIntegrableRightAt (α : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ (t - x) ^ (α - 1) • f t) (Ioi x)

/-- Function-level unfolding of `MeasureTheory.WeylIntegrableRightAt`. -/
theorem weylIntegrableRightAt_def (α : ℝ) (f : ℝ → E) :
    WeylIntegrableRightAt α f =
      fun x ↦ IntegrableOn (fun t ↦ (t - x) ^ (α - 1) • f t) (Ioi x) :=
  rfl

@[simp, grind =]
theorem weylIntegrableRightAt_iff {α : ℝ} {f : ℝ → E} {x : ℝ} :
    WeylIntegrableRightAt α f x ↔ IntegrableOn (fun t ↦ (t - x) ^ (α - 1) • f t) (Ioi x) :=
  Iff.rfl

/-- Every function satisfying `WeylIntegrableRightAt α f x` is almost everywhere strongly measurable
on $(x, \infty)$. -/
theorem WeylIntegrableRightAt.aestronglyMeasurable {α x : ℝ} {f : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) :
    AEStronglyMeasurable f (volume.restrict (Ioi x)) := by
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ (t - x) ^ (-(α - 1)) • ((t - x) ^ (α - 1) • f t))
      (volume.restrict (Ioi x)) :=
    (((measurable_id.sub measurable_const).pow_const (-(α - 1))).aestronglyMeasurable).smul
      hf.1
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htx : 0 < t - x := sub_pos.mpr ht
  rw [smul_smul, ← Real.rpow_add htx, neg_add_cancel, Real.rpow_zero, one_smul]

/-- Pointwise right-sided Weyl integrability implies integrability of the scalar norm kernel
$t \mapsto (t - x)^{\alpha - 1} \|f(t)\|$ on $(x, \infty)$. -/
theorem WeylIntegrableRightAt.integrableOn_mul_norm {α x : ℝ} {f : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) :
    IntegrableOn (fun t ↦ (t - x) ^ (α - 1) * ‖f t‖) (Ioi x) := by
  refine IntegrableOn.congr_fun hf.norm (fun t ht ↦ ?_) measurableSet_Ioi
  have htx : 0 < t - x := sub_pos.mpr ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htx.le _)]

/-- Characterization of `WeylIntegrableRightAt α f x` via strong measurability of $f$ on
$(x, \infty)$ and Lebesgue integrability of $t \mapsto (t - x)^{\alpha - 1} \|f(t)\|$ on
$(x, \infty)$. -/
theorem weylIntegrableRightAt_iff_aestronglyMeasurable_and_norm {α x : ℝ} {f : ℝ → E} :
    WeylIntegrableRightAt α f x ↔
      AEStronglyMeasurable f (volume.restrict (Ioi x)) ∧
        IntegrableOn (fun t ↦ (t - x) ^ (α - 1) * ‖f t‖) (Ioi x) := by
  refine ⟨fun hf ↦ ⟨hf.aestronglyMeasurable, hf.integrableOn_mul_norm⟩, ?_⟩
  rintro ⟨hf_meas, hf_norm⟩
  rw [weylIntegrableRightAt_iff]
  have hm : AEStronglyMeasurable (fun t ↦ (t - x) ^ (α - 1) • f t)
      (volume.restrict (Ioi x)) :=
    (((measurable_id.sub measurable_const).pow_const (α - 1)).aestronglyMeasurable).smul hf_meas
  refine hf_norm.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htx : 0 < t - x := sub_pos.mpr ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htx.le _)]

/-- Positive half-line shift characterization: `WeylIntegrableRightAt α f x` is equivalent to
Bochner integrability of $u \mapsto u^{\alpha - 1} f(x + u)$ on $(0, \infty)$. -/
theorem weylIntegrableRightAt_iff_integrableOn_Ioi_zero (α : ℝ) (f : ℝ → E) (x : ℝ) :
    WeylIntegrableRightAt α f x ↔
      IntegrableOn (fun u ↦ u ^ (α - 1) • f (x + u)) (Ioi (0 : ℝ)) := by
  rw [weylIntegrableRightAt_iff, ← integrable_indicator_iff measurableSet_Ioi,
    ← integrable_indicator_iff measurableSet_Ioi]
  have heq : (fun u : ℝ ↦
        (Ioi x).indicator (fun t : ℝ ↦ (t - x) ^ (α - 1) • f t) (x + u)) =
      (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ u ^ (α - 1) • f (x + u)) := by
    ext u
    by_cases hu : 0 < u
    · simp [hu, show x < x + u by linarith]
    · simp [hu, show ¬ x < x + u by linarith]
  rw [← heq]
  refine ⟨fun h ↦ h.comp_add_left x, fun h ↦ ?_⟩
  simpa only [add_neg_cancel_left] using h.comp_add_left (-x)

/-- Positive half-line shift representation of `weylIntegralRight`:
$(I_-^\alpha f)(x) = \Gamma(\alpha)^{-1} \int_0^\infty u^{\alpha - 1} f(x + u)\,\mathrm{d}u$. -/
theorem weylIntegralRight_eq_integral_Ioi_zero (α : ℝ) (f : ℝ → E) (x : ℝ) :
    weylIntegralRight α f x =
      (Real.Gamma α)⁻¹ • ∫ u in Ioi (0 : ℝ), u ^ (α - 1) • f (x + u) := by
  rw [weylIntegralRight_apply]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self
      (fun t : ℝ ↦ (Ioi x).indicator (fun s : ℝ ↦ (s - x) ^ (α - 1) • f s) t) x]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, show x < x + u by linarith]
  · simp [hu, show ¬ x < x + u by linarith]

/-- At order $\alpha = 1$, `WeylIntegrableRightAt 1 f x` reduces to `IntegrableOn f (Ioi x)`. -/
theorem weylIntegrableRightAt_one_iff {f : ℝ → E} {x : ℝ} :
    WeylIntegrableRightAt 1 f x ↔ IntegrableOn f (Ioi x) := by
  rw [weylIntegrableRightAt_iff, sub_self]
  exact integrableOn_congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi

/-- At order $\alpha = 1$, `weylIntegralRight` reduces to the tail integral
$\int_x^\infty f(t)\,\mathrm{d}t$. -/
theorem weylIntegralRight_one (f : ℝ → E) (x : ℝ) :
    weylIntegralRight 1 f x = ∫ t in Ioi x, f t := by
  rw [weylIntegralRight_apply, Real.Gamma_one, inv_one, one_smul, sub_self]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp

/-- The zero function satisfies `WeylIntegrableRightAt α` at every order $\alpha$ and point $x$. -/
theorem weylIntegrableRightAt_zero (α x : ℝ) : WeylIntegrableRightAt α (0 : ℝ → E) x := by
  simp [WeylIntegrableRightAt]

/-- Closure of `WeylIntegrableRightAt` under negation. -/
theorem WeylIntegrableRightAt.neg {α x : ℝ} {f : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) : WeylIntegrableRightAt α (-f) x := by
  rw [weylIntegrableRightAt_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- Closure of `WeylIntegrableRightAt` under real scalar multiplication. -/
theorem WeylIntegrableRightAt.smul {α x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : WeylIntegrableRightAt α f x) : WeylIntegrableRightAt α (c • f) x := by
  rw [weylIntegrableRightAt_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- Closure of `WeylIntegrableRightAt` under addition. -/
theorem WeylIntegrableRightAt.add {α x : ℝ} {f g : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) (hg : WeylIntegrableRightAt α g x) :
    WeylIntegrableRightAt α (f + g) x := by
  rw [weylIntegrableRightAt_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- Closure of `WeylIntegrableRightAt` under subtraction. -/
theorem WeylIntegrableRightAt.sub {α x : ℝ} {f g : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) (hg : WeylIntegrableRightAt α g x) :
    WeylIntegrableRightAt α (f - g) x := by
  rw [weylIntegrableRightAt_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

/-- `WeylIntegrableRightAt α f x` depends only on the values of $f$ on $(x, \infty)$. -/
theorem WeylIntegrableRightAt.congr_Ioi {α x : ℝ} {f g : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) (h : EqOn f g (Ioi x)) :
    WeylIntegrableRightAt α g x :=
  IntegrableOn.congr_fun hf (fun t ht ↦ by rw [h ht]) measurableSet_Ioi

/-- Equivalence of `WeylIntegrableRightAt` for functions agreeing on $(x, \infty)$. -/
theorem weylIntegrableRightAt_congr_Ioi {α x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioi x)) :
    WeylIntegrableRightAt α f x ↔ WeylIntegrableRightAt α g x :=
  ⟨fun hf ↦ hf.congr_Ioi h, fun hg ↦ hg.congr_Ioi h.symm⟩

/-- For $\alpha \ge 1$ and $x \le y$, right-sided Weyl integrability at $x$ implies right-sided Weyl
integrability at $y$. -/
theorem WeylIntegrableRightAt.mono_point_of_one_le {α x y : ℝ} {f : ℝ → E}
    (hα : 1 ≤ α) (hxy : x ≤ y) (hf : WeylIntegrableRightAt α f x) :
    WeylIntegrableRightAt α f y := by
  rw [weylIntegrableRightAt_iff_aestronglyMeasurable_and_norm] at hf ⊢
  have hsub : Ioi y ⊆ Ioi x := Ioi_subset_Ioi hxy
  refine ⟨hf.1.mono_set hsub, ?_⟩
  have hdom : IntegrableOn (fun t ↦ (t - x) ^ (α - 1) * ‖f t‖) (Ioi y) := hf.2.mono_set hsub
  have hm : AEStronglyMeasurable (fun t ↦ (t - y) ^ (α - 1) * ‖f t‖)
      (volume.restrict (Ioi y)) :=
    (((measurable_id.sub measurable_const).pow_const (α - 1)).aestronglyMeasurable).mul
      (hf.1.mono_set hsub).norm
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hty : 0 < t - y := sub_pos.mpr ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hty.le _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hty.le (by linarith) (by linarith)) (norm_nonneg _)

/-- `weylIntegralRight α f x` depends only on the values of $f$ on $(x, \infty)$. -/
theorem weylIntegralRight_congr_Ioi {α x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioi x)) :
    weylIntegralRight α f x = weylIntegralRight α g x := by
  rw [weylIntegralRight_apply, weylIntegralRight_apply]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht])

/-- `weylIntegralRight` maps the zero function to $0$. -/
theorem weylIntegralRight_zero (α x : ℝ) : weylIntegralRight α (0 : ℝ → E) x = 0 := by
  simp [weylIntegralRight_apply]

/-- `weylIntegralRight` commutes with negation. -/
theorem weylIntegralRight_neg (α : ℝ) (f : ℝ → E) (x : ℝ) :
    weylIntegralRight α (-f) x = -weylIntegralRight α f x := by
  simp [weylIntegralRight_apply, integral_neg]

/-- `weylIntegralRight` commutes with real scalar multiplication. -/
theorem weylIntegralRight_smul (α c : ℝ) (f : ℝ → E) (x : ℝ) :
    weylIntegralRight α (c • f) x = c • weylIntegralRight α f x := by
  rw [weylIntegralRight_apply, weylIntegralRight_apply]
  have hpull : (∫ t in Ioi x, (t - x) ^ (α - 1) • (c • f t)) =
      c • ∫ t in Ioi x, (t - x) ^ (α - 1) • f t := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ smul_comm _ c (f t)
  rw [Pi.smul_def, hpull, smul_comm]

/-- Additivity of `weylIntegralRight` under pointwise right-sided Weyl integrability. -/
theorem weylIntegralRight_add {α x : ℝ} {f g : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) (hg : WeylIntegrableRightAt α g x) :
    weylIntegralRight α (f + g) x = weylIntegralRight α f x + weylIntegralRight α g x := by
  rw [weylIntegralRight_apply, weylIntegralRight_apply, weylIntegralRight_apply, ← smul_add]
  congr 1
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Subtractivity of `weylIntegralRight` under pointwise right-sided Weyl integrability. -/
theorem weylIntegralRight_sub {α x : ℝ} {f g : ℝ → E}
    (hf : WeylIntegrableRightAt α f x) (hg : WeylIntegrableRightAt α g x) :
    weylIntegralRight α (f - g) x = weylIntegralRight α f x - weylIntegralRight α g x := by
  rw [weylIntegralRight_apply, weylIntegralRight_apply, weylIntegralRight_apply, ← smul_sub]
  congr 1
  simp_rw [Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

/-- Norm bound for `weylIntegralRight` when $\alpha > 0$:
$\|(I_-^\alpha f)(x)\| \le \Gamma(\alpha)^{-1} \int_x^\infty (t - x)^{\alpha - 1} \|f(t)\|\,
\mathrm{d}t$. -/
theorem norm_weylIntegralRight_le {α x : ℝ} {f : ℝ → E} (hα : 0 < α) :
    ‖weylIntegralRight α f x‖ ≤
      (Real.Gamma α)⁻¹ * ∫ t in Ioi x, (t - x) ^ (α - 1) * ‖f t‖ := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [weylIntegralRight_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htx : 0 < t - x := sub_pos.mpr ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htx.le _)]

/-- Translation covariance of `WeylIntegrableRightAt`:
$t \mapsto f(t + a)$ is right-sided Weyl integrable at $x$ iff $f$ is at $x + a$. -/
theorem weylIntegrableRightAt_comp_add_right_iff (α : ℝ) (f : ℝ → E) (a x : ℝ) :
    WeylIntegrableRightAt α (fun t ↦ f (t + a)) x ↔ WeylIntegrableRightAt α f (x + a) := by
  rw [weylIntegrableRightAt_iff_integrableOn_Ioi_zero,
    weylIntegrableRightAt_iff_integrableOn_Ioi_zero]
  exact integrableOn_congr_fun (fun u _ ↦ by rw [add_right_comm]) measurableSet_Ioi

/-- Translation covariance of `weylIntegralRight`:
$(I_-^\alpha(f(\cdot + a)))(x) = (I_-^\alpha f)(x + a)$. -/
theorem weylIntegralRight_comp_add_right (α : ℝ) (f : ℝ → E) (a x : ℝ) :
    weylIntegralRight α (fun t ↦ f (t + a)) x = weylIntegralRight α f (x + a) := by
  rw [weylIntegralRight_eq_integral_Ioi_zero, weylIntegralRight_eq_integral_Ioi_zero]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_right_comm]

private lemma image_const_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext v
  refine ⟨?_, fun hv ↦ ⟨c⁻¹ * v, mul_pos (inv_pos.mpr hc) hv, mul_inv_cancel_left₀ hc.ne' v⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact mul_pos hc hu

private lemma integrableOn_Ioi_zero_comp_mul_left_iff {c : ℝ} (hc : 0 < c) (g : ℝ → E) :
    IntegrableOn (fun u ↦ g (c * u)) (Ioi (0 : ℝ)) ↔ IntegrableOn g (Ioi (0 : ℝ)) := by
  have himg := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun u : ℝ ↦ c * u) (f' := fun _ ↦ c * 1) measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id u).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn g
  rw [image_const_mul_Ioi_zero hc] at himg
  rw [himg]
  have hcongr : IntegrableOn (fun u : ℝ ↦ |c * 1| • g (c * u)) (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun u : ℝ ↦ c • g (c * u)) (Ioi (0 : ℝ)) :=
    integrableOn_congr_fun (fun u _ ↦ by rw [mul_one, abs_of_pos hc]) measurableSet_Ioi
  rw [hcongr]
  refine ⟨fun h ↦ h.smul c, fun h ↦ ?_⟩
  exact IntegrableOn.congr_fun (h.smul c⁻¹)
    (fun u _ ↦ by simp [smul_smul, inv_mul_cancel₀ hc.ne']) measurableSet_Ioi

private lemma setIntegral_Ioi_zero_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → E) :
    (∫ u in Ioi (0 : ℝ), g (c * u)) = c⁻¹ • ∫ v in Ioi (0 : ℝ), g v := by
  have himg := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun u : ℝ ↦ c * u) (f' := fun _ ↦ c * 1) measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id u).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn g
  rw [image_const_mul_Ioi_zero hc] at himg
  have hcongr : (∫ u in Ioi (0 : ℝ), |c * 1| • g (c * u)) =
      c • ∫ u in Ioi (0 : ℝ), g (c * u) := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_one, abs_of_pos hc]
  have h1 := congrArg (c⁻¹ • ·) (himg.trans hcongr).symm
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1

/-- Dilation invariance of `WeylIntegrableRightAt` for $c > 0$:
$t \mapsto f(c t)$ is right-sided Weyl integrable at $x$ iff $f$ is at $c x$. -/
theorem weylIntegrableRightAt_comp_mul_left_iff (α : ℝ) {c : ℝ} (hc : 0 < c) (f : ℝ → E)
    (x : ℝ) :
    WeylIntegrableRightAt α (fun t ↦ f (c * t)) x ↔ WeylIntegrableRightAt α f (c * x) := by
  rw [weylIntegrableRightAt_iff_integrableOn_Ioi_zero,
    weylIntegrableRightAt_iff_integrableOn_Ioi_zero,
    ← integrableOn_Ioi_zero_comp_mul_left_iff hc
      (fun v ↦ v ^ (α - 1) • f (c * x + v))]
  have hc_pow : c ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hcongr : IntegrableOn
      (fun u : ℝ ↦ (c * u) ^ (α - 1) • f (c * x + c * u)) (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun u : ℝ ↦ c ^ (α - 1) • (u ^ (α - 1) • f (c * (x + u)))) (Ioi (0 : ℝ)) :=
    integrableOn_congr_fun (fun u hu ↦ by
      rw [Real.mul_rpow hc.le (mem_Ioi.mp hu).le, mul_add, smul_smul]) measurableSet_Ioi
  rw [hcongr]
  refine ⟨fun h ↦ h.smul (c ^ (α - 1)), fun h ↦ ?_⟩
  exact IntegrableOn.congr_fun (h.smul (c ^ (α - 1))⁻¹)
    (fun u _ ↦ by simp [smul_smul, inv_mul_cancel_left₀ hc_pow]) measurableSet_Ioi

/-- Dilation homogeneity of degree $-\alpha$ for `weylIntegralRight` ($c > 0$):
$(I_-^\alpha(f(c\,\cdot)))(x) = c^{-\alpha} (I_-^\alpha f)(c x)$. -/
theorem weylIntegralRight_comp_mul_left (α : ℝ) {c : ℝ} (hc : 0 < c) (f : ℝ → E) (x : ℝ) :
    weylIntegralRight α (fun t ↦ f (c * t)) x = c ^ (-α) • weylIntegralRight α f (c * x) := by
  rw [weylIntegralRight_eq_integral_Ioi_zero, weylIntegralRight_eq_integral_Ioi_zero]
  have hscale := setIntegral_Ioi_zero_comp_mul_left hc (fun v ↦ v ^ (α - 1) • f (c * x + v))
  have hcongr : (∫ u in Ioi (0 : ℝ), (c * u) ^ (α - 1) • f (c * x + c * u)) =
      c ^ (α - 1) • ∫ u in Ioi (0 : ℝ), u ^ (α - 1) • f (c * (x + u)) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow hc.le (mem_Ioi.mp hu).le, mul_add, smul_smul]
  have hpow : (c ^ (α - 1))⁻¹ * c⁻¹ = c ^ (-α) := by
    rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
    congr 1; ring
  have hint_eq : (∫ u in Ioi (0 : ℝ), u ^ (α - 1) • f (c * (x + u))) =
      c ^ (-α) • ∫ v in Ioi (0 : ℝ), v ^ (α - 1) • f (c * x + v) := by
    have h1 := congrArg ((c ^ (α - 1))⁻¹ • ·) (hcongr.symm.trans hscale)
    rwa [smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_smul, smul_smul,
      hpow] at h1
  rw [hint_eq, smul_comm]

end NormedDefs

/-- The $\mathbb{R}$-submodule of functions $f : \mathbb{R} \to E$ satisfying
`WeylIntegrableRightAt α f x`. -/
def weylIntegrableRightAtSubmodule (α : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℝ) : Submodule ℝ (ℝ → E) where
  carrier := {f | WeylIntegrableRightAt α f x}
  add_mem' hf hg := hf.add hg
  zero_mem' := weylIntegrableRightAt_zero α x
  smul_mem' c _ hf := hf.smul c

section BundledLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem mem_weylIntegrableRightAtSubmodule_iff {α x : ℝ} {f : ℝ → E} :
    f ∈ weylIntegrableRightAtSubmodule α E x ↔ WeylIntegrableRightAt α f x :=
  Iff.rfl

/-- Bundled $\mathbb{R}$-linear evaluation operator for the right-sided half-line Weyl fractional
integral on `weylIntegrableRightAtSubmodule α E x`. -/
noncomputable def weylIntegralRightLinearMap (α x : ℝ) :
    weylIntegrableRightAtSubmodule α E x →ₗ[ℝ] E where
  toFun f := weylIntegralRight α f.1 x
  map_add' f g := weylIntegralRight_add f.2 g.2
  map_smul' c f := weylIntegralRight_smul α c f.1 x

@[simp, grind =]
theorem weylIntegralRightLinearMap_apply (α x : ℝ)
    (f : weylIntegrableRightAtSubmodule α E x) :
    weylIntegralRightLinearMap α x f = weylIntegralRight α f.1 x :=
  rfl

end BundledLinearMap

/-! ### Positivity, Monotonicity, Exponential Eigenfunctions, and Sharpness Witnesses -/

/-- For $\alpha > 0$, `weylIntegralRight` preserves nonnegativity of real-valued functions on
$(x, \infty)$. -/
theorem weylIntegralRight_nonneg {α x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf : ∀ t ∈ Ioi x, 0 ≤ f t) :
    0 ≤ weylIntegralRight α f x := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [weylIntegralRight_apply, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr hG.le) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  have htx : 0 < t - x := sub_pos.mpr ht
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]
  positivity

/-- For $\alpha > 0$, `weylIntegralRight` is monotone on real-valued functions satisfying
`WeylIntegrableRightAt α` ordered pointwise on $(x, \infty)$. -/
theorem weylIntegralRight_mono {α x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hf : WeylIntegrableRightAt α f x) (hg : WeylIntegrableRightAt α g x)
    (hfg : ∀ t ∈ Ioi x, f t ≤ g t) :
    weylIntegralRight α f x ≤ weylIntegralRight α g x := by
  rw [← sub_nonneg, ← weylIntegralRight_sub hg hf]
  exact weylIntegralRight_nonneg hα fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- Positive witness: for $\alpha > 0$, $c > 0$, and every $x \in \mathbb{R}$, the decaying
exponential $t \mapsto \mathrm{e}^{-c t}$ satisfies `WeylIntegrableRightAt α` at $x$. -/
theorem weylIntegrableRightAt_exp_neg_mul {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (x : ℝ) :
    WeylIntegrableRightAt α (fun t ↦ Real.exp (-c * t)) x := by
  rw [weylIntegrableRightAt_iff_integrableOn_Ioi_zero]
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-c * u ^ (1 : ℝ)))
      (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one hc
  refine IntegrableOn.congr_fun (hbase.const_mul (Real.exp (-c * x)))
    (fun u _ ↦ ?_) measurableSet_Ioi
  rw [Real.rpow_one, smul_eq_mul, mul_add, Real.exp_add]
  ring

/-- Exponential eigenfunction identity for `weylIntegralRight`: for $\alpha > 0$, $c > 0$, and
$x \in \mathbb{R}$, $(I_-^\alpha(\mathrm{e}^{-c \cdot}))(x) = c^{-\alpha} \mathrm{e}^{-c x}$. -/
theorem weylIntegralRight_exp_neg_mul {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (x : ℝ) :
    weylIntegralRight α (fun t ↦ Real.exp (-c * t)) x = c ^ (-α) * Real.exp (-c * x) := by
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [weylIntegralRight_eq_integral_Ioi_zero, smul_eq_mul]
  have hpull : (∫ u in Ioi (0 : ℝ), u ^ (α - 1) • Real.exp (-c * (x + u))) =
      Real.exp (-c * x) * ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-(c * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_eq_mul, show -c * (x + u) = -c * x + -(c * u) by ring, Real.exp_add]
    ring
  rw [hpull, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hc, one_div, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le]
  field_simp [hG]

/-- Negative witness: for $\alpha > 0$ and any $x \in \mathbb{R}$, the constant function $1$ fails
`WeylIntegrableRightAt α` at $x$ due to infrared divergence as $t \to +\infty$. -/
theorem not_weylIntegrableRightAt_const_one {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ¬ WeylIntegrableRightAt α (fun _ : ℝ ↦ (1 : ℝ)) x := by
  rw [weylIntegrableRightAt_iff_integrableOn_Ioi_zero]
  intro hint
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioi (1 : ℝ)) :=
    (hint.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp h1]

/-- Sharpness of exponential decay ($c > 0$): for $\alpha > 0$ and $c \le 0$, the non-decaying
exponential $t \mapsto \mathrm{e}^{-c t}$ fails `WeylIntegrableRightAt α` at every
$x \in \mathbb{R}$. -/
theorem not_weylIntegrableRightAt_exp_neg_mul_of_nonpos {α c : ℝ} (hα : 0 < α) (hc : c ≤ 0)
    (x : ℝ) :
    ¬ WeylIntegrableRightAt α (fun t ↦ Real.exp (-c * t)) x := by
  rw [weylIntegrableRightAt_iff_integrableOn_Ioi_zero]
  intro hint
  have h1 : IntegrableOn
      (fun u : ℝ ↦ Real.exp (c * x) * (u ^ (α - 1) • Real.exp (-c * (x + u)))) (Ioi (1 : ℝ)) :=
    (hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (Real.exp (c * x))
  have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioi (1 : ℝ)) := by
    refine h1.mono' (measurable_id.pow_const (α - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hcu : 0 ≤ -c * u := mul_nonneg (neg_nonneg.mpr hc) hu0.le
    have hexp : 1 ≤ Real.exp (-c * u) := Real.one_le_exp hcu
    have hsimp : Real.exp (c * x) * (u ^ (α - 1) • Real.exp (-c * (x + u))) =
        u ^ (α - 1) * Real.exp (-c * u) := by
      rw [smul_eq_mul, show -c * (x + u) = -(c * x) + (-c * u) by ring, Real.exp_add,
        Real.exp_neg]
      field_simp [(Real.exp_pos (c * x)).ne']
    rw [hsimp, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hu0.le _) hexp
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hpow]

/-- Exact decay characterization for exponentials ($\alpha > 0$):
$t \mapsto \mathrm{e}^{-c t}$ satisfies `WeylIntegrableRightAt α` at $x$ iff $c > 0$. -/
theorem weylIntegrableRightAt_exp_neg_mul_iff {α : ℝ} (hα : 0 < α) {c x : ℝ} :
    WeylIntegrableRightAt α (fun t ↦ Real.exp (-c * t)) x ↔ 0 < c :=
  ⟨fun h ↦ lt_of_not_ge fun hc ↦ not_weylIntegrableRightAt_exp_neg_mul_of_nonpos hα hc x h,
    fun hc ↦ weylIntegrableRightAt_exp_neg_mul hα hc x⟩

/-- Sharp algebraic tail criterion ($\alpha > 0$, $a < x$): $t \mapsto (t - a)^{-\beta}$ satisfies
`WeylIntegrableRightAt α` at $x$ if and only if $\beta > \alpha$. -/
theorem weylIntegrableRightAt_sub_rpow_neg_iff {α β a x : ℝ} (hα : 0 < α) (hax : a < x) :
    WeylIntegrableRightAt α (fun t ↦ (t - a) ^ (-β)) x ↔ α < β := by
  let L : ℝ := x - a
  have hL : 0 < L := sub_pos.mpr hax
  rw [weylIntegrableRightAt_iff_integrableOn_Ioi_zero,
    ← integrableOn_Ioi_zero_comp_mul_left_iff hL
      (fun u ↦ u ^ (α - 1) • (x + u - a) ^ (-β))]
  have hL_pow : L ^ (α - 1 - β) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hcongr : IntegrableOn
      (fun v : ℝ ↦ (L * v) ^ (α - 1) • (x + L * v - a) ^ (-β)) (Ioi (0 : ℝ)) ↔
      IntegrableOn
        (fun v : ℝ ↦ L ^ (α - 1 - β) * (v ^ (α - 1) * (1 + v) ^ (-(α + (β - α)))))
        (Ioi (0 : ℝ)) := by
    refine integrableOn_congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    have hv0 : 0 < v := hv
    have h1v : 0 < 1 + v := by linarith
    dsimp only [L]
    rw [smul_eq_mul, show x + (x - a) * v - a = (x - a) * (1 + v) by ring,
      Real.mul_rpow hL.le hv0.le, Real.mul_rpow hL.le h1v.le,
      show α - 1 - β = (α - 1) + (-β) by ring, Real.rpow_add hL,
      show -(α + (β - α)) = -β by ring]
    ring
  rw [hcongr, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hL_pow), ← IntegrableOn,
    TauCeti.integrableOn_rpow_mul_one_add_rpow_iff hα, sub_pos]

/-- Positive algebraic tail witness: for $0 < \alpha < \beta$ and $a < x$,
$t \mapsto (t - a)^{-\beta}$ satisfies `WeylIntegrableRightAt α` at $x$. -/
theorem weylIntegrableRightAt_sub_rpow_neg {α β a x : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hax : a < x) :
    WeylIntegrableRightAt α (fun t ↦ (t - a) ^ (-β)) x :=
  (weylIntegrableRightAt_sub_rpow_neg_iff hα hax).mpr hαβ

/-- Algebraic tail sharpness witness: for $\alpha > 0$, $\beta \le \alpha$, and $a < x$,
$t \mapsto (t - a)^{-\beta}$ fails `WeylIntegrableRightAt α` at $x$. -/
theorem not_weylIntegrableRightAt_sub_rpow_neg_of_le {α β a x : ℝ} (hα : 0 < α) (hβα : β ≤ α)
    (hax : a < x) :
    ¬ WeylIntegrableRightAt α (fun t ↦ (t - a) ^ (-β)) x := by
  rw [weylIntegrableRightAt_sub_rpow_neg_iff hα hax]
  exact not_lt.mpr hβα

/-- Shifted inverse-power rule for `weylIntegralRight` via Euler's second Beta integral: for
$0 < \alpha < \beta$ and $a < x$,
$(I_-^\alpha((t - a)^{-\beta}))(x) = \frac{\Gamma(\beta - \alpha)}{\Gamma(\beta)}
(x - a)^{\alpha - \beta}$. -/
theorem weylIntegralRight_sub_rpow_neg {α β a x : ℝ} (hα : 0 < α) (hαβ : α < β) (hax : a < x) :
    weylIntegralRight α (fun t ↦ (t - a) ^ (-β)) x =
      Real.Gamma (β - α) / Real.Gamma β * (x - a) ^ (α - β) := by
  let L : ℝ := x - a
  have hL : 0 < L := sub_pos.mpr hax
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [weylIntegralRight_eq_integral_Ioi_zero, smul_eq_mul]
  have hscale := (setIntegral_Ioi_zero_comp_mul_left hL
    (fun u : ℝ ↦ u ^ (α - 1) • (x + u - a) ^ (-β))).symm
  have hmul_L : (∫ u in Ioi (0 : ℝ), u ^ (α - 1) • (x + u - a) ^ (-β)) =
      L * ∫ v in Ioi (0 : ℝ), (L * v) ^ (α - 1) • (x + L * v - a) ^ (-β) := by
    have h1 := congrArg (L * ·) hscale
    rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h1
  have hcongr : (∫ v in Ioi (0 : ℝ), (L * v) ^ (α - 1) • (x + L * v - a) ^ (-β)) =
      L ^ (α - 1 - β) * ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * (1 + v) ^ (-(α + (β - α))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have h1v : 0 < 1 + v := by linarith
    dsimp only [L]
    rw [smul_eq_mul, show x + (x - a) * v - a = (x - a) * (1 + v) by ring,
      Real.mul_rpow hL.le hv0.le, Real.mul_rpow hL.le h1v.le,
      show α - 1 - β = (α - 1) + (-β) by ring, Real.rpow_add hL,
      show -(α + (β - α)) = -β by ring]
    ring
  have hL_exp : L * L ^ (α - 1 - β) = L ^ (α - β) := by
    calc L * L ^ (α - 1 - β) = L ^ (1 : ℝ) * L ^ (α - 1 - β) := by rw [Real.rpow_one]
      _ = L ^ (α - β) := by rw [← Real.rpow_add hL]; congr 1; ring
  rw [hmul_L, hcongr, TauCeti.integral_rpow_mul_one_add_rpow hα (sub_pos.mpr hαβ),
    ← mul_assoc L, hL_exp, ProbabilityTheory.beta, add_sub_cancel]
  dsimp only [L]
  field_simp [hGα]

section BanachWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Positive non-vacuity witness on any nontrivial normed space $E$ over $\mathbb{R}$: for
$\alpha > 0$ and $x \in \mathbb{R}$, there exists a nonzero function satisfying
`WeylIntegrableRightAt α` at $x$. -/
theorem exists_weylIntegrableRightAt {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∃ f : ℝ → E, f ≠ 0 ∧ WeylIntegrableRightAt α f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t ↦ Real.exp (-t) • v, fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    simp [hv] at h0
  · rw [weylIntegrableRightAt_iff]
    have hexp := (weylIntegrableRightAt_iff.mp (weylIntegrableRightAt_exp_neg_mul hα one_pos x))
    refine IntegrableOn.congr_fun (hexp.smul_const v) (fun t _ ↦ ?_) measurableSet_Ioi
    simp [smul_smul]

/-- Negative non-tautology witness on any nontrivial normed space $E$ over $\mathbb{R}$: for
$\alpha > 0$ and $x \in \mathbb{R}$, there exists a function failing `WeylIntegrableRightAt α`
at $x$. -/
theorem exists_not_weylIntegrableRightAt {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∃ f : ℝ → E, ¬ WeylIntegrableRightAt α f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, fun h ↦ not_weylIntegrableRightAt_const_one hα x ?_⟩
  rw [weylIntegrableRightAt_iff] at h ⊢
  have hnorm : IntegrableOn (fun t ↦ ‖v‖ * (t - x) ^ (α - 1)) (Ioi x) := by
    refine IntegrableOn.congr_fun h.norm (fun t ht ↦ ?_) measurableSet_Ioi
    have htx : 0 < t - x := sub_pos.mpr ht
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htx.le _), mul_comm]
  have hv_unit : IsUnit ‖v‖ := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hpow : IntegrableOn (fun t ↦ (t - x) ^ (α - 1)) (Ioi x) :=
    (integrable_const_mul_iff hv_unit _).mp hnorm
  exact hpow.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi

end BanachWitnesses

/-! ### Two-Point Beta Kernel Identity and Right-Sided Weyl Semigroup Law -/

private lemma integrableOn_Ioo_sub_rpow_mul_sub_rpow {α β x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxt : x < t) :
    IntegrableOn (fun s ↦ (s - x) ^ (α - 1) * (t - s) ^ (β - 1)) (Ioo x t) := by
  have hI : IntervalIntegrable (fun s : ℝ ↦ |s - x| ^ (α - 1) * |s - t| ^ (β - 1)) volume x t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
  have hIoo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hxt.le).mp hI
  refine hIoo.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [abs_of_pos (sub_pos.mpr hs.1), abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]

/-- Two-point Euler Beta kernel identity on $(x, t)$: for $\alpha > 0$, $\beta > 0$, and $x < t$,
$\int_x^t (s - x)^{\alpha - 1} (t - s)^{\beta - 1}\,\mathrm{d}s =
(t - x)^{\alpha + \beta - 1} \frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha + \beta)}$. -/
theorem integral_Ioo_sub_rpow_mul_sub_rpow {α β x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxt : x < t) :
    (∫ s in Ioo x t, (s - x) ^ (α - 1) * (t - s) ^ (β - 1)) =
      (t - x) ^ (α + β - 1) * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
  let L : ℝ := t - x
  have hL : 0 < L := sub_pos.mpr hxt
  have hshift : (∫ s in Ioo x t, (s - x) ^ (α - 1) * (t - s) ^ (β - 1)) =
      ∫ v in Ioo (0 : ℝ) L, v ^ (α - 1) * (L - v) ^ (β - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun v ↦ v ^ (α - 1) * (L - v) ^ (β - 1)) x (a := x) (b := t)
    simp only [sub_self] at hcomp
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxt.le, ← intervalIntegral.integral_of_le hL.le, ← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [L]
    rw [show t - x - (s - x) = t - s by ring]
  have hscale : (∫ v in Ioo (0 : ℝ) L, v ^ (α - 1) * (L - v) ^ (β - 1)) =
      L ^ (α + β - 1) * beta α β := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun v ↦ v ^ (α - 1) * (L - v) ^ (β - 1)) (a := (0 : ℝ)) (b := 1) hL.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : (∫ v in (0 : ℝ)..L, v ^ (α - 1) * (L - v) ^ (β - 1)) =
        L * ∫ u in (0 : ℝ)..1, (L * u) ^ (α - 1) * (L - L * u) ^ (β - 1) := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    rw [hmul', intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ u in Ioo (0 : ℝ) 1, (L * u) ^ (α - 1) * (L - L * u) ^ (β - 1)) =
        L ^ ((α - 1) + (β - 1)) * ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) * (1 - u) ^ (β - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [show L - L * u = L * (1 - u) by ring, Real.mul_rpow hL.le hu0.le,
        Real.mul_rpow hL.le hu1.le, Real.rpow_add hL]
      ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hα hβ, ← mul_assoc]
    congr 1
    calc L * L ^ ((α - 1) + (β - 1)) = L ^ (1 : ℝ) * L ^ ((α - 1) + (β - 1)) := by
          rw [Real.rpow_one]
      _ = L ^ (α + β - 1) := by rw [← Real.rpow_add hL]; congr 1; ring
  rw [hshift, hscale, ProbabilityTheory.beta]

section SemigroupIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrable_weylSimplexKernel {α β x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf_norm : IntegrableOn (fun t ↦ (t - x) ^ (α + β - 1) * ‖f t‖) (Ioi x)) :
    Integrable
      ({p : ℝ × ℝ | p.1 < p.2}.indicator fun p : ℝ × ℝ ↦
        ((p.1 - x) ^ (α - 1) * (p.2 - p.1) ^ (β - 1)) • f p.2)
      ((volume.restrict (Ioi x)).prod (volume.restrict (Ioi x))) := by
  let ρ : Measure ℝ := volume.restrict (Ioi x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let K : ℝ × ℝ → E := S.indicator fun p ↦
    ((p.1 - x) ^ (α - 1) * (p.2 - p.1) ^ (β - 1)) • f p.2
  have hK_meas : AEStronglyMeasurable K (ρ.prod ρ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm_ker : Measurable fun p : ℝ × ℝ ↦ (p.1 - x) ^ (α - 1) * (p.2 - p.1) ^ (β - 1) :=
      (((measurable_fst.sub measurable_const).pow_const (α - 1)).mul
        ((measurable_snd.sub measurable_fst).pow_const (β - 1)))
    exact hm_ker.aestronglyMeasurable.smul hf_meas.comp_snd
  have hK_slice_t : ∀ t ∈ Ioi x, ∀ s ∈ Ioi x,
      K (s, t) = (Ioo x t).indicator
        (fun s ↦ ((s - x) ^ (α - 1) * (t - s) ^ (β - 1)) • f t) s := by
    intro t _ s hs
    by_cases hst : s < t
    · have hmem : s ∈ Ioo x t := ⟨hs, hst⟩
      simp [K, S, hst, indicator_of_mem hmem]
    · simp [K, S, hst]
  rw [integrable_prod_iff' hK_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hint : Integrable
        ((Ioo x t).indicator fun s ↦ ((s - x) ^ (α - 1) * (t - s) ^ (β - 1)) • f t) ρ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
      exact (integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hβ ht).smul_const (f t)
    exact hint.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hK_slice_t t ht s hs).symm)
  · let B : ℝ := Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)
    refine (hf_norm.const_mul B).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm_congr : (∫ s, ‖K (s, t)‖ ∂ρ) =
        ∫ s in Ioo x t, ((s - x) ^ (α - 1) * (t - s) ^ (β - 1)) * ‖f t‖ := by
      calc (∫ s, ‖K (s, t)‖ ∂ρ)
          = ∫ s, (Ioo x t).indicator
              (fun s ↦ ((s - x) ^ (α - 1) * (t - s) ^ (β - 1)) * ‖f t‖) s ∂ρ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            rw [hK_slice_t t ht s hs, norm_indicator_eq_indicator_norm]
            by_cases hst : s ∈ Ioo x t
            · have hsx : 0 < s - x := sub_pos.mpr hst.1
              have hts : 0 < t - s := sub_pos.mpr hst.2
              simp [indicator_of_mem hst, norm_smul,
                abs_of_pos (Real.rpow_pos_of_pos hsx _),
                abs_of_pos (Real.rpow_pos_of_pos hts _)]
            · simp [indicator_of_notMem hst]
        _ = _ := by
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    rw [hnorm_congr, integral_mul_const, integral_Ioo_sub_rpow_mul_sub_rpow hα hβ ht]
    dsimp only [B]; ring

private lemma integral_weylSimplexKernel_right {α β x s : ℝ} {f : ℝ → E} (hs : s ∈ Ioi x) :
    (∫ t in Ioi x,
        ({p : ℝ × ℝ | p.1 < p.2}.indicator fun p : ℝ × ℝ ↦
          ((p.1 - x) ^ (α - 1) * (p.2 - p.1) ^ (β - 1)) • f p.2) (s, t)) =
      (s - x) ^ (α - 1) • ∫ t in Ioi s, (t - s) ^ (β - 1) • f t := by
  have hsub : Ioi s ⊆ Ioi x := Ioi_subset_Ioi hs.le
  rw [← integral_smul, ← Measure.restrict_restrict_of_subset hsub,
    ← integral_indicator (measurableSet_Ioi (a := s))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  by_cases hst : s < t
  · simp [hst, smul_smul]
  · simp [hst]

/-- Right-sided Weyl integrability of the inner fractional integral $I_-^\beta f$: if $\alpha > 0$,
$\beta > 0$, $f$ is strongly measurable on $(x, \infty)$, and
$t \mapsto (t - x)^{\alpha + \beta - 1} \|f(t)\|$ is integrable on $(x, \infty)$, then
`WeylIntegrableRightAt α (weylIntegralRight β f) x` holds. -/
theorem weylIntegrableRightAt_weylIntegralRight {α β x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf_norm : IntegrableOn (fun t ↦ (t - x) ^ (α + β - 1) * ‖f t‖) (Ioi x)) :
    WeylIntegrableRightAt α (weylIntegralRight β f) x := by
  have hK_int := integrable_weylSimplexKernel hα hβ hf_meas hf_norm
  rw [weylIntegrableRightAt_iff]
  refine IntegrableOn.congr_fun (hK_int.integral_prod_left.smul (Real.Gamma β)⁻¹)
    (fun s hs ↦ ?_) measurableSet_Ioi
  rw [Pi.smul_apply, integral_weylSimplexKernel_right hs, weylIntegralRight_apply, smul_comm]

/-- Dot-notation right-sided Weyl integrability of $I_-^\beta f$ directly from
`WeylIntegrableRightAt (α + β) f x`. -/
theorem WeylIntegrableRightAt.weylIntegralRight {α β x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : WeylIntegrableRightAt (α + β) f x) :
    WeylIntegrableRightAt α (MeasureTheory.weylIntegralRight β f) x :=
  weylIntegrableRightAt_weylIntegralRight hα hβ hf.aestronglyMeasurable hf.integrableOn_mul_norm

end SemigroupIntegrability

section BanachSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space right-sided half-line Weyl semigroup law and integrability**: for $\alpha > 0$,
$\beta > 0$, strongly measurable $f : \mathbb{R} \to E$ on $(x, \infty)$, and integrable norm
kernel $t \mapsto (t - x)^{\alpha + \beta - 1} \|f(t)\|$ on $(x, \infty)$, $I_-^\beta f$ satisfies
`WeylIntegrableRightAt α` at $x$ and $(I_-^\alpha(I_-^\beta f))(x) = (I_-^{\alpha + \beta} f)(x)$.
-/
theorem weylIntegralRight_semigroup_and_integrable {α β x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf_norm : IntegrableOn (fun t ↦ (t - x) ^ (α + β - 1) * ‖f t‖) (Ioi x)) :
    WeylIntegrableRightAt α (weylIntegralRight β f) x ∧
      weylIntegralRight α (weylIntegralRight β f) x = weylIntegralRight (α + β) f x := by
  refine ⟨weylIntegrableRightAt_weylIntegralRight hα hβ hf_meas hf_norm, ?_⟩
  let ρ : Measure ℝ := volume.restrict (Ioi x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let K : ℝ × ℝ → E := S.indicator fun p ↦
    ((p.1 - x) ^ (α - 1) * (p.2 - p.1) ^ (β - 1)) • f p.2
  have hK_int : Integrable K (ρ.prod ρ) :=
    integrable_weylSimplexKernel hα hβ hf_meas hf_norm
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hlhs : weylIntegralRight α (weylIntegralRight β f) x =
      ((Real.Gamma α)⁻¹ * (Real.Gamma β)⁻¹) • ∫ s, ∫ t, K (s, t) ∂ρ ∂ρ := by
    rw [weylIntegralRight_apply, mul_smul]
    congr 1
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [integral_weylSimplexKernel_right hs, weylIntegralRight_apply, smul_comm]
  have hrhs : (∫ t, ∫ s, K (s, t) ∂ρ ∂ρ) =
      (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) •
        ∫ t in Ioi x, (t - x) ^ (α + β - 1) • f t := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hslice : (∫ s, K (s, t) ∂ρ) =
        ∫ s in Ioo x t, ((s - x) ^ (α - 1) * (t - s) ^ (β - 1)) • f t := by
      calc (∫ s, K (s, t) ∂ρ)
          = ∫ s, (Ioo x t).indicator
              (fun s ↦ ((s - x) ^ (α - 1) * (t - s) ^ (β - 1)) • f t) s ∂ρ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            by_cases hst : s < t
            · have hmem : s ∈ Ioo x t := ⟨hs, hst⟩
              simp [K, S, hst, indicator_of_mem hmem]
            · simp [K, S, hst]
        _ = _ := by
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    rw [hslice, integral_smul_const, integral_Ioo_sub_rpow_mul_sub_rpow hα hβ ht, mul_comm,
      ← smul_smul]
  rw [hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int, hrhs, smul_smul,
    weylIntegralRight_apply]
  congr 1
  field_simp [hGα, hGβ]

/-- **Banach-space right-sided half-line Weyl semigroup law**: for $\alpha > 0$, $\beta > 0$,
strongly measurable $f : \mathbb{R} \to E$ on $(x, \infty)$, and integrable norm kernel
$t \mapsto (t - x)^{\alpha + \beta - 1} \|f(t)\|$ on $(x, \infty)$,
$(I_-^\alpha(I_-^\beta f))(x) = (I_-^{\alpha + \beta} f)(x)$. -/
theorem weylIntegralRight_semigroup {α β x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf_norm : IntegrableOn (fun t ↦ (t - x) ^ (α + β - 1) * ‖f t‖) (Ioi x)) :
    weylIntegralRight α (weylIntegralRight β f) x = weylIntegralRight (α + β) f x :=
  (weylIntegralRight_semigroup_and_integrable hα hβ hf_meas hf_norm).2

/-- **Banach-space right-sided Weyl semigroup law under `WeylIntegrableRightAt`**: for $\alpha > 0$,
$\beta > 0$, and `WeylIntegrableRightAt (α + β) f x`,
$(I_-^\alpha(I_-^\beta f))(x) = (I_-^{\alpha + \beta} f)(x)$. -/
theorem weylIntegralRight_semigroup_of_weylIntegrableRightAt {α β x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : WeylIntegrableRightAt (α + β) f x) :
    weylIntegralRight α (weylIntegralRight β f) x = weylIntegralRight (α + β) f x :=
  weylIntegralRight_semigroup hα hβ hf.aestronglyMeasurable hf.integrableOn_mul_norm

/-- Order-lowering interval difference identity for `weylIntegralRight`: on a Banach space $E$,
for $\alpha > 0$, $x \le y$, and `WeylIntegrableRightAt (α + 1) f x`,
$(I_-^{\alpha + 1} f)(x) - (I_-^{\alpha + 1} f)(y) = \int_x^y (I_-^\alpha f)(s)\,\mathrm{d}s$. -/
theorem weylIntegralRight_add_one_sub {α x y : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hxy : x ≤ y) (hf : WeylIntegrableRightAt (α + 1) f x) :
    weylIntegralRight (α + 1) f x - weylIntegralRight (α + 1) f y =
      ∫ s in x..y, weylIntegralRight α f s := by
  have hfy : WeylIntegrableRightAt (α + 1) f y :=
    hf.mono_point_of_one_le (by linarith) hxy
  have hexp : 1 + α = α + 1 := add_comm 1 α
  have hint_x : IntegrableOn (weylIntegralRight α f) (Ioi x) :=
    weylIntegrableRightAt_one_iff.mp ((hexp ▸ hf).weylIntegralRight one_pos hα)
  rw [← hexp, ← weylIntegralRight_semigroup_of_weylIntegrableRightAt one_pos hα (hexp ▸ hf),
    ← weylIntegralRight_semigroup_of_weylIntegrableRightAt one_pos hα (hexp ▸ hfy),
    weylIntegralRight_one, weylIntegralRight_one]
  have hunion : Ioi x = Ioc x y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hxy).symm
  rw [hunion, setIntegral_union (s := Ioc x y) (t := Ioi y)
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi
      (hint_x.mono_set Ioc_subset_Ioi_self) (hint_x.mono_set (Ioi_subset_Ioi hxy)),
    add_sub_cancel_right, intervalIntegral.integral_of_le hxy]

/-- **Order-lowering differentiation identity for `weylIntegralRight`**: on a Banach space $E$,
if $\alpha > 0$, $x \in (x_0, b)$, `WeylIntegrableRightAt (α + 1) f x₀`, and $I_-^\alpha f$ is
continuous on $(x_0, b)$, then
$\frac{\mathrm{d}}{\mathrm{d}x}(I_-^{\alpha + 1} f)(x) = -(I_-^\alpha f)(x)$. -/
theorem hasDerivAt_weylIntegralRight_add_one {α x₀ b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hx : x ∈ Ioo x₀ b) (hf : WeylIntegrableRightAt (α + 1) f x₀)
    (hcont : ContinuousOn (weylIntegralRight α f) (Ioo x₀ b)) :
    HasDerivAt (weylIntegralRight (α + 1) f) (-weylIntegralRight α f x) x := by
  let a' : ℝ := (x₀ + x) / 2
  have hx₀a' : x₀ < a' := by dsimp [a']; linarith [hx.1]
  have ha'x : a' < x := by dsimp [a']; linarith [hx.1]
  have hfa' : WeylIntegrableRightAt (α + 1) f a' :=
    hf.mono_point_of_one_le (by linarith) hx₀a'.le
  have hprim : weylIntegralRight (α + 1) f =ᶠ[𝓝 x]
      fun y ↦ weylIntegralRight (α + 1) f a' - ∫ s in a'..y, weylIntegralRight α f s := by
    filter_upwards [Ioo_mem_nhds ha'x hx.2] with y hy
    have hsub := weylIntegralRight_add_one_sub hα hy.1.le hfa'
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsub).symm
  have hint_a'x : IntervalIntegrable (weylIntegralRight α f) volume a' x :=
    (hcont.mono (fun s (hs : s ∈ Icc a' x) ↦
      ⟨hx₀a'.trans_le hs.1, hs.2.trans_lt hx.2⟩)).intervalIntegrable_of_Icc ha'x.le
  have hsm : StronglyMeasurableAtFilter (weylIntegralRight α f) (𝓝 x) volume :=
    ⟨Ioo x₀ b, Ioo_mem_nhds hx.1 hx.2, hcont.aestronglyMeasurable measurableSet_Ioo⟩
  have hd := (hasDerivAt_const x (weylIntegralRight (α + 1) f a')).sub
    (intervalIntegral.integral_hasDerivAt_right hint_a'x hsm
      (hcont.continuousAt (Ioo_mem_nhds hx.1 hx.2)))
  rw [zero_sub] at hd
  exact hd.congr_of_eventuallyEq hprim

end BanachSemigroup

/-- Specialized right-sided Weyl integrability of $I_-^\beta f$ for nonnegative real-valued
functions on $(x, \infty)$. -/
theorem weylIntegrableRightAt_weylIntegralRight_of_nonneg {α β x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hf_nn : ∀ t ∈ Ioi x, 0 ≤ f t)
    (hf : WeylIntegrableRightAt (α + β) f x) :
    WeylIntegrableRightAt α (weylIntegralRight β f) x := by
  have hnorm : IntegrableOn (fun t ↦ (t - x) ^ (α + β - 1) * ‖f t‖) (Ioi x) :=
    IntegrableOn.congr_fun hf (fun t ht ↦ by
      rw [smul_eq_mul, Real.norm_of_nonneg (hf_nn t ht)]) measurableSet_Ioi
  exact weylIntegrableRightAt_weylIntegralRight hα hβ hf.aestronglyMeasurable hnorm

/-- Specialized right-sided half-line Weyl semigroup law for nonnegative real-valued functions
$f : \mathbb{R} \to \mathbb{R}$ on $(x, \infty)$ assuming `WeylIntegrableRightAt (α + β) f x`. -/
theorem weylIntegralRight_semigroup_of_nonneg {α β x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hf_nn : ∀ t ∈ Ioi x, 0 ≤ f t)
    (hf : WeylIntegrableRightAt (α + β) f x) :
    weylIntegralRight α (weylIntegralRight β f) x = weylIntegralRight (α + β) f x := by
  have hnorm : IntegrableOn (fun t ↦ (t - x) ^ (α + β - 1) * ‖f t‖) (Ioi x) :=
    IntegrableOn.congr_fun hf (fun t ht ↦ by
      rw [smul_eq_mul, Real.norm_of_nonneg (hf_nn t ht)]) measurableSet_Ioi
  exact weylIntegralRight_semigroup hα hβ hf.aestronglyMeasurable hnorm

end MeasureTheory
