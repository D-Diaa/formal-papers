module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Symmetric Sub-Markov Semigroup Calculus and Tent Mollification

standard Lean axioms $L^2$ semigroup calculus for symmetric sub-Markov transition densities,
midpoint-to-convex
upgrade on $[0, \infty)$, and tent-kernel mollification (`tentMollify`).

## Main declarations

* `ProbabilityTheory.subMarkovOp`: kernel semigroup operator
  $(P_t^D f)(x) = \int_D p(t, x, y)\,f(y)\,\mu(\mathrm{d}y)$ for $t > 0$ and $\mathbf{1}_D f$ for
  $t \le 0$, with $L^1$/$L^2$/$L^\infty$ contraction, symmetry, Chapman–Kolmogorov semigroup law,
  exact energy-plus-killing identity, Beurling–Deny contraction, and midpoint convexity.
* `ProbabilityTheory.convexOn_Ici_of_continuousOn_of_midpoint`: continuity plus midpoint convexity
  on $[0, \infty)$ implies convexity.
* `ProbabilityTheory.tentMass`, `ProbabilityTheory.tentMollify`: normalized mollifier against
  `unitTentProfile` with Lipschitz regularity, uniform approximation, and support control.

## Source correspondence

* Supports the pure-proof under standard Lean axioms of
  `ProbabilityTheory.chenKumagai_ballExit_scaleBound` in
  `PaperLib/Probability/JumpDirichletHeatKernel/WholeSpaceAronson.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Kernel Semigroup Operator for Symmetric Sub-Markov Densities -/

section SubMarkovOperator

variable {E : Type*} [MeasurableSpace E]

/-- Kernel semigroup operator $(P_t^D f)(x) = \int_D p(t, x, y)\,f(y)\,\mu(\mathrm{d}y)$ for
$t > 0$, totalized to $\mathbf{1}_D(x)\,f(x)$ for $t \le 0$. -/
noncomputable def subMarkovOp (D : Set E) (p : ℝ → E → E → ℝ) (t : ℝ) (f : E → ℝ)
    (μ : Measure E := by volume_tac) (x : E) : ℝ :=
  if 0 < t then ∫ y in D, p t x y * f y ∂μ else D.indicator f x

/-- Definitional unfolding of `subMarkovOp`. -/
lemma subMarkovOp_def (D : Set E) (p : ℝ → E → E → ℝ) (t : ℝ) (f : E → ℝ) (μ : Measure E)
    (x : E) :
    subMarkovOp D p t f μ x = if 0 < t then ∫ y in D, p t x y * f y ∂μ else D.indicator f x := rfl

/-- Evaluation of `subMarkovOp` at positive times $t > 0$. -/
@[simp, grind =]
lemma subMarkovOp_of_pos (D : Set E) (p : ℝ → E → E → ℝ) {t : ℝ} (ht : 0 < t) (f : E → ℝ)
    (μ : Measure E) (x : E) :
    subMarkovOp D p t f μ x = ∫ y in D, p t x y * f y ∂μ := by
  simp [subMarkovOp_def, ht]

/-- Evaluation of `subMarkovOp` at $t = 0$. -/
@[simp, grind =]
lemma subMarkovOp_zero (D : Set E) (p : ℝ → E → E → ℝ) (f : E → ℝ) (μ : Measure E) (x : E) :
    subMarkovOp D p 0 f μ x = D.indicator f x := by
  simp [subMarkovOp_def]

/-- Evaluation of `subMarkovOp` at $t \le 0$. -/
lemma subMarkovOp_of_nonpos (D : Set E) (p : ℝ → E → E → ℝ) {t : ℝ} (ht : t ≤ 0) (f : E → ℝ)
    (μ : Measure E) (x : E) :
    subMarkovOp D p t f μ x = D.indicator f x := by
  simp [subMarkovOp_def, not_lt.mpr ht]

/-- `subMarkovOp` applied to the zero function vanishes identically. -/
@[simp]
lemma subMarkovOp_zero_fun (D : Set E) (p : ℝ → E → E → ℝ) (t : ℝ) (μ : Measure E) :
    subMarkovOp D p t 0 μ = 0 := by
  ext x; by_cases ht : 0 < t <;> simp [subMarkovOp_def, ht]

/-- `subMarkovOp` vanishes outside $D$ for every symmetric sub-Markov transition density. -/
lemma subMarkovOp_of_notMem {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) (f : E → ℝ) {x : E} (hx : x ∉ D) :
    subMarkovOp D p t f μ x = 0 := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht f μ x]
    have h0 : ∀ y, p t x y * f y = 0 := fun y ↦ by
      rw [hp.eq_zero_of_notMem ht (Or.inl hx), zero_mul]
    simp [h0]
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht) f μ x, indicator_of_notMem hx]

/-- Scalar homogeneity of `subMarkovOp`. -/
lemma subMarkovOp_const_mul (D : Set E) (p : ℝ → E → E → ℝ) (t : ℝ) (c : ℝ) (f : E → ℝ)
    (μ : Measure E) (x : E) :
    subMarkovOp D p t (fun y ↦ c * f y) μ x = c * subMarkovOp D p t f μ x := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht), subMarkovOp_of_nonpos D p (not_lt.mp ht)]
    by_cases hx : x ∈ D <;> simp [hx]

/-- Nonnegativity preservation of `subMarkovOp`. -/
lemma subMarkovOp_nonneg {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) {f : E → ℝ} (hf : ∀ y ∈ D, 0 ≤ f y) (x : E) :
    0 ≤ subMarkovOp D p t f μ x := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht]
    refine setIntegral_nonneg hp.measurableSet fun y hy ↦ mul_nonneg (hp.nonneg ht x y) (hf y hy)
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht)]
    exact indicator_nonneg hf x

/-- Evaluation of `subMarkovOp` on the constant function $1$ at positive times equals
`survivalProb`. -/
lemma subMarkovOp_one {D : Set E} {p : ℝ → E → E → ℝ} {t : ℝ} (ht : 0 < t) (μ : Measure E)
    (x : E) :
    subMarkovOp D p t (fun _ ↦ 1) μ x = survivalProb p D t x μ := by
  simp [subMarkovOp_of_pos D p ht, survivalProb_apply]

/-- Evaluation of `subMarkovOp` on the domain indicator $\mathbf{1}_D$ at positive times equals
`survivalProb`. -/
lemma subMarkovOp_indicator_self {D : Set E} (hD : MeasurableSet D) {p : ℝ → E → E → ℝ} {t : ℝ}
    (ht : 0 < t) (μ : Measure E) (x : E) :
    subMarkovOp D p t (D.indicator (fun _ ↦ (1 : ℝ))) μ x = survivalProb p D t x μ := by
  rw [subMarkovOp_of_pos D p ht, survivalProb_apply]
  exact setIntegral_congr_fun hD fun y hy ↦ by simp [hy]

private lemma kernel_measurable_slice {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) (x : E) :
    Measurable (fun y ↦ p t x y) :=
  hp.measurable.comp ((measurable_const (a := t)).prodMk
    ((measurable_const (a := x)).prodMk measurable_id))

private lemma kernel_measurable_pair {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) :
    Measurable (fun q : E × E ↦ p t q.1 q.2) :=
  hp.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)

/-- Each spatial slice $y \mapsto p(t, x, y)$ belongs to $L^2(D, \mu)$ for $t > 0$. -/
theorem IsSymmetricSubMarkovDensity.memLp_two_slice {D : Set E} {p : ℝ → E → E → ℝ}
    {μ : Measure E} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E) :
    MemLp (fun y ↦ p t x y) 2 (μ.restrict D) := by
  rw [memLp_two_iff_integrable_sq (kernel_measurable_slice hp t x).aestronglyMeasurable]
  refine (hp.integrableOn_mul ht ht x x).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [hp.symm ht y x, sq]

/-- For every $f \in L^2(D, \mu)$ and $t > 0$, $y \mapsto p(t, x, y)\,f(y)$ is integrable on $D$. -/
theorem IsSymmetricSubMarkovDensity.integrableOn_mul_of_memLp_two {D : Set E} {p : ℝ → E → E → ℝ}
    {μ : Measure E} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E)
    {f : E → ℝ} (hf : MemLp f 2 (μ.restrict D)) :
    IntegrableOn (fun y ↦ p t x y * f y) D μ :=
  (hp.memLp_two_slice ht x).integrable_mul hf

/-- For every bounded measurable $f$ and $t > 0$, $y \mapsto p(t, x, y)\,f(y)$ is integrable on
$D$. -/
theorem IsSymmetricSubMarkovDensity.integrableOn_mul_of_bdd {D : Set E} {p : ℝ → E → E → ℝ}
    {μ : Measure E} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) (x : E)
    {f : E → ℝ} (hf_m : AEStronglyMeasurable f (μ.restrict D)) {M : ℝ}
    (hf_b : ∀ᵐ y ∂(μ.restrict D), |f y| ≤ M) :
    IntegrableOn (fun y ↦ p t x y * f y) D μ := by
  refine ((hp.integrableOn ht x).const_mul (max M 0)).mono'
    ((kernel_measurable_slice hp t x).aestronglyMeasurable.mul hf_m) ?_
  filter_upwards [hf_b] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg ht x y), mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (hp.nonneg ht x y)

/-- Pointwise $L^\infty$ contraction of `subMarkovOp` for bounded measurable functions. -/
theorem abs_subMarkovOp_le_of_bdd {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ y ∈ D, |f y| ≤ M) (x : E) :
    |subMarkovOp D p t f μ x| ≤ M := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht]
    calc |∫ y in D, p t x y * f y ∂μ|
        ≤ ∫ y in D, |p t x y * f y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y in D, M * p t x y ∂μ := by
          by_cases hint : IntegrableOn (fun y ↦ |p t x y * f y|) D μ
          · refine setIntegral_mono_on hint ((hp.integrableOn ht x).const_mul M)
              hp.measurableSet fun y hy ↦ ?_
            rw [abs_mul, abs_of_nonneg (hp.nonneg ht x y), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hf y hy) (hp.nonneg ht x y)
          · rw [integral_undef hint]
            exact setIntegral_nonneg hp.measurableSet fun y _ ↦ mul_nonneg hM (hp.nonneg ht x y)
      _ = M * survivalProb p D t x μ := by rw [integral_const_mul, survivalProb_apply]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (hp.survivalProb_le_one ht x) hM
      _ = M := mul_one M
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht)]
    by_cases hx : x ∈ D
    · simpa [hx] using hf x hx
    · simpa [hx] using hM

/-- Pointwise monotonicity of `subMarkovOp` for integrable kernel products. -/
theorem subMarkovOp_mono {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} {f g : E → ℝ} (x : E)
    (hfg : ∀ y ∈ D, f y ≤ g y)
    (hf : 0 < t → IntegrableOn (fun y ↦ p t x y * f y) D μ)
    (hg : 0 < t → IntegrableOn (fun y ↦ p t x y * g y) D μ) :
    subMarkovOp D p t f μ x ≤ subMarkovOp D p t g μ x := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht]
    exact setIntegral_mono_on (hf ht) (hg ht) hp.measurableSet fun y hy ↦
      mul_le_mul_of_nonneg_left (hfg y hy) (hp.nonneg ht x y)
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht), subMarkovOp_of_nonpos D p (not_lt.mp ht)]
    by_cases hx : x ∈ D <;> simp [hx, hfg]

/-- Additivity of `subMarkovOp` for integrable kernel products. -/
lemma subMarkovOp_add {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E} (t : ℝ)
    {f g : E → ℝ} (x : E)
    (hf : 0 < t → IntegrableOn (fun y ↦ p t x y * f y) D μ)
    (hg : 0 < t → IntegrableOn (fun y ↦ p t x y * g y) D μ) :
    subMarkovOp D p t (fun y ↦ f y + g y) μ x =
      subMarkovOp D p t f μ x + subMarkovOp D p t g μ x := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht,
      ← integral_add (hf ht) (hg ht)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ mul_add _ _ _)
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht), subMarkovOp_of_nonpos D p (not_lt.mp ht),
      subMarkovOp_of_nonpos D p (not_lt.mp ht)]
    by_cases hx : x ∈ D <;> simp [hx]

/-- Subtraction linearity of `subMarkovOp` for integrable kernel products. -/
lemma subMarkovOp_sub {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E} (t : ℝ)
    {f g : E → ℝ} (x : E)
    (hf : 0 < t → IntegrableOn (fun y ↦ p t x y * f y) D μ)
    (hg : 0 < t → IntegrableOn (fun y ↦ p t x y * g y) D μ) :
    subMarkovOp D p t (fun y ↦ f y - g y) μ x =
      subMarkovOp D p t f μ x - subMarkovOp D p t g μ x := by
  by_cases ht : 0 < t
  · rw [subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht,
      ← integral_sub (hf ht) (hg ht)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ mul_sub _ _ _)
  · rw [subMarkovOp_of_nonpos D p (not_lt.mp ht), subMarkovOp_of_nonpos D p (not_lt.mp ht),
      subMarkovOp_of_nonpos D p (not_lt.mp ht)]
    by_cases hx : x ∈ D <;> simp [hx]

/-- Measurability of $x \mapsto (P_t^D f)(x)$ whenever $f$ is measurable and $\mu$ is s-finite. -/
theorem measurable_subMarkovOp {μ : Measure E} [SFinite μ] {D : Set E} {p : ℝ → E → E → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) {f : E → ℝ} (hf : Measurable f) :
    Measurable (subMarkovOp D p t f μ) := by
  by_cases ht : 0 < t
  · have heq : subMarkovOp D p t f μ = fun x ↦ ∫ y in D, p t x y * f y ∂μ :=
      funext fun x ↦ subMarkovOp_of_pos D p ht f μ x
    rw [heq]
    have hsm : StronglyMeasurable (fun q : E × E ↦ p t q.1 q.2 * f q.2) :=
      ((kernel_measurable_pair hp t).mul (hf.comp measurable_snd)).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  · have heq : subMarkovOp D p t f μ = D.indicator f :=
      funext fun x ↦ subMarkovOp_of_nonpos D p (not_lt.mp ht) f μ x
    rw [heq]; exact hf.indicator hp.measurableSet

/-- Almost-everywhere congruence of `subMarkovOp` at positive times $t > 0$. -/
lemma subMarkovOp_congr_ae {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E} {t : ℝ} (ht : 0 < t)
    {f g : E → ℝ} (hfg : f =ᵐ[μ.restrict D] g) (x : E) :
    subMarkovOp D p t f μ x = subMarkovOp D p t g μ x := by
  rw [subMarkovOp_of_pos D p ht, subMarkovOp_of_pos D p ht]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy; rw [hy]

/-- Pointwise Cauchy–Schwarz / Jensen bound $(P_t^D f(x))^2 \le \int_D p(t, x, y)\,f(y)^2\,\mu(dy)$
for $f \in L^2(D, \mu)$ and $t > 0$. -/
theorem sq_subMarkovOp_le {D : Set E} {p : ℝ → E → E → ℝ} {μ : Measure E}
    (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) (x : E)
    (hf2 : IntegrableOn (fun y ↦ p t x y * f y ^ 2) D μ) :
    subMarkovOp D p t f μ x ^ 2 ≤ ∫ y in D, p t x y * f y ^ 2 ∂μ := by
  rw [subMarkovOp_of_pos D p ht]
  have hsqrt_m : AEStronglyMeasurable (fun y ↦ Real.sqrt (p t x y)) (μ.restrict D) :=
    (Real.continuous_sqrt.measurable.comp (kernel_measurable_slice hp t x)).aestronglyMeasurable
  have hu : MemLp (fun y ↦ Real.sqrt (p t x y)) 2 (μ.restrict D) := by
    rw [memLp_two_iff_integrable_sq hsqrt_m]
    exact (hp.integrableOn ht x).congr (ae_of_all _ fun y ↦ (Real.sq_sqrt (hp.nonneg ht x y)).symm)
  have hv : MemLp (fun y ↦ Real.sqrt (p t x y) * f y) 2 (μ.restrict D) := by
    have hmul_m : AEStronglyMeasurable (fun y ↦ Real.sqrt (p t x y) * f y) (μ.restrict D) :=
      hsqrt_m.mul hf.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmul_m]
    exact hf2.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [mul_pow, Real.sq_sqrt (hp.nonneg ht x y)])
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hv
  have hprod : (fun y ↦ Real.sqrt (p t x y) * (Real.sqrt (p t x y) * f y)) =
      fun y ↦ p t x y * f y := funext fun y ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (hp.nonneg ht x y)]
  have hu2 : (fun y ↦ Real.sqrt (p t x y) ^ 2) = fun y ↦ p t x y := funext fun y ↦
    Real.sq_sqrt (hp.nonneg ht x y)
  have hv2 : (fun y ↦ (Real.sqrt (p t x y) * f y) ^ 2) = fun y ↦ p t x y * f y ^ 2 :=
    funext fun y ↦ by rw [mul_pow, Real.sq_sqrt (hp.nonneg ht x y)]
  rw [hprod, hu2, hv2] at hcs
  have hnn : 0 ≤ ∫ y in D, p t x y * f y ^ 2 ∂μ :=
    setIntegral_nonneg hp.measurableSet fun y _ ↦ mul_nonneg (hp.nonneg ht x y) (sq_nonneg _)
  exact hcs.trans ((mul_le_mul_of_nonneg_right (hp.survivalProb_le_one ht x) hnn).trans_eq
    (one_mul _))

/-- Product integrability of $(x, y) \mapsto p(t, x, y)\,g(y)$ over $D \times D$ whenever $g$ is
integrable on $D$. -/
theorem IsSymmetricSubMarkovDensity.integrableOn_prod_mul_snd {μ : Measure E} [SFinite μ]
    {D : Set E} {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    {g : E → ℝ} (hg : IntegrableOn g D μ) :
    Integrable (fun q : E × E ↦ p t q.1 q.2 * g q.2) ((μ.restrict D).prod (μ.restrict D)) := by
  have hsm : AEStronglyMeasurable (fun q : E × E ↦ p t q.1 q.2 * g q.2)
      ((μ.restrict D).prod (μ.restrict D)) :=
    (kernel_measurable_pair hp t).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff' hsm]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · have hsym : (fun x ↦ p t x y * g y) = fun x ↦ g y * p t y x := funext fun x ↦ by
      rw [hp.symm ht x y, mul_comm]
    rw [hsym]; exact (hp.integrableOn ht y).const_mul (g y)
  · have hnorm : ∀ y, ∫ x in D, ‖p t x y * g y‖ ∂μ = |g y| * survivalProb p D t y μ := fun y ↦ by
      have heq : (fun x ↦ ‖p t x y * g y‖) = fun x ↦ |g y| * p t y x := funext fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg ht x y), hp.symm ht x y, mul_comm]
      rw [heq, integral_const_mul, survivalProb_apply]
    have hsurv_m : AEStronglyMeasurable (fun y ↦ survivalProb p D t y μ) (μ.restrict D) := by
      simpa only [survivalProb_apply] using
        (kernel_measurable_pair hp t).aestronglyMeasurable.integral_prod_right'
          (μ := μ.restrict D) (ν := μ.restrict D)
    have hsm_int : AEStronglyMeasurable (fun y ↦ ∫ x in D, ‖p t x y * g y‖ ∂μ) (μ.restrict D) := by
      simp_rw [hnorm]
      exact hg.norm.aestronglyMeasurable.mul hsurv_m
    refine hg.norm.mono' hsm_int (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hp.survivalProb_le_one ht y) (abs_nonneg _)).trans_eq
      (mul_one _)

/-- $L^1$ integrability and contraction of `subMarkovOp`:
$\int_D |(P_t^D f)(x)|\,\mu(\mathrm{d}x) \le \int_D |f(y)|\,\mu(\mathrm{d}y)$. -/
theorem integrableOn_subMarkovOp_and_le {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) {f : E → ℝ}
    (hf : IntegrableOn f D μ) :
    IntegrableOn (subMarkovOp D p t f μ) D μ ∧
      ∫ x in D, |subMarkovOp D p t f μ x| ∂μ ≤ ∫ y in D, |f y| ∂μ := by
  by_cases ht : 0 < t
  · have hprod := hp.integrableOn_prod_mul_snd ht hf
    have heq : subMarkovOp D p t f μ = fun x ↦ ∫ y in D, p t x y * f y ∂μ :=
      funext fun x ↦ subMarkovOp_of_pos D p ht f μ x
    rw [heq]
    have hint : Integrable (fun x ↦ ∫ y in D, p t x y * f y ∂μ) (μ.restrict D) :=
      hprod.integral_prod_left
    refine ⟨hint, ?_⟩
    have hprod_abs : Integrable (fun q : E × E ↦ p t q.1 q.2 * |f q.2|)
        ((μ.restrict D).prod (μ.restrict D)) :=
      hp.integrableOn_prod_mul_snd ht hf.norm
    have hle : ∫ x in D, |∫ y in D, p t x y * f y ∂μ| ∂μ ≤
        ∫ x in D, ∫ y in D, p t x y * |f y| ∂μ ∂μ := by
      refine integral_mono hint.norm hprod_abs.integral_prod_left fun x ↦ ?_
      calc |∫ y in D, p t x y * f y ∂μ|
          ≤ ∫ y in D, |p t x y * f y| ∂μ := abs_integral_le_integral_abs
        _ = ∫ y in D, p t x y * |f y| ∂μ := integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (hp.nonneg ht x y)])
    refine hle.trans ?_
    rw [integral_integral_swap hprod_abs]
    have hswap : ∀ y, ∫ x in D, p t x y * |f y| ∂μ = |f y| * survivalProb p D t y μ := fun y ↦ by
      have heq' : (fun x ↦ p t x y * |f y|) = fun x ↦ |f y| * p t y x := funext fun x ↦ by
        rw [hp.symm ht x y, mul_comm]
      rw [heq', integral_const_mul, survivalProb_apply]
    have hswap_int : Integrable (fun y ↦ |f y| * survivalProb p D t y μ) (μ.restrict D) :=
      hprod_abs.swap.integral_prod_left.congr (ae_of_all _ fun y ↦ by
        dsimp only [Function.comp_apply, Prod.swap]; exact hswap y)
    simp_rw [hswap]
    refine integral_mono hswap_int hf.norm fun y ↦ ?_
    exact (mul_le_mul_of_nonneg_left (hp.survivalProb_le_one ht y) (abs_nonneg _)).trans_eq
      (mul_one _)
  · have heq : subMarkovOp D p t f μ = D.indicator f :=
      funext fun x ↦ subMarkovOp_of_nonpos D p (not_lt.mp ht) f μ x
    rw [heq]
    have hind : D.indicator f =ᵐ[μ.restrict D] f :=
      indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
    refine ⟨hf.congr hind.symm, le_of_eq ?_⟩
    exact integral_congr_ae (hind.mono fun x hx ↦ by dsimp only; rw [hx])

/-- $L^2$ membership and contraction of `subMarkovOp`:
$\int_D (P_t^D f(x))^2\,\mu(\mathrm{d}x) \le \int_D f(y)^2\,\mu(\mathrm{d}y)$
for $f \in L^2(D, \mu)$. -/
theorem memLp_two_subMarkovOp_and_le {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) {f : E → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) :
    MemLp (subMarkovOp D p t f μ) 2 (μ.restrict D) ∧
      ∫ x in D, subMarkovOp D p t f μ x ^ 2 ∂μ ≤ ∫ y in D, f y ^ 2 ∂μ := by
  by_cases ht : 0 < t
  · have hf2 : IntegrableOn (fun y ↦ f y ^ 2) D μ :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hprod2 := hp.integrableOn_prod_mul_snd ht hf2
    have hprod2_ae : ∀ᵐ x ∂(μ.restrict D), IntegrableOn (fun y ↦ p t x y * f y ^ 2) D μ :=
      (integrable_prod_iff hprod2.aestronglyMeasurable).mp hprod2 |>.1
    have hsm_op : AEStronglyMeasurable (subMarkovOp D p t f μ) (μ.restrict D) := by
      have heq : subMarkovOp D p t f μ = fun x ↦ ∫ y in D, p t x y * f y ∂μ :=
        funext fun x ↦ subMarkovOp_of_pos D p ht f μ x
      rw [heq]
      exact ((kernel_measurable_pair hp t).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd).integral_prod_right'
    have hsq_int : IntegrableOn (fun x ↦ subMarkovOp D p t f μ x ^ 2) D μ := by
      refine hprod2.integral_prod_left.mono' (hsm_op.pow 2) ?_
      filter_upwards [hprod2_ae] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_subMarkovOp_le hp ht hf x hx
    refine ⟨(memLp_two_iff_integrable_sq hsm_op).mpr hsq_int, ?_⟩
    have hle1 : ∫ x in D, subMarkovOp D p t f μ x ^ 2 ∂μ ≤
        ∫ x in D, ∫ y in D, p t x y * f y ^ 2 ∂μ ∂μ := by
      refine integral_mono_ae hsq_int hprod2.integral_prod_left ?_
      filter_upwards [hprod2_ae] with x hx
      exact sq_subMarkovOp_le hp ht hf x hx
    refine hle1.trans ?_
    rw [integral_integral_swap hprod2]
    have hswap : ∀ y, ∫ x in D, p t x y * f y ^ 2 ∂μ =
        f y ^ 2 * survivalProb p D t y μ := fun y ↦ by
      have heq' : (fun x ↦ p t x y * f y ^ 2) = fun x ↦ f y ^ 2 * p t y x := funext fun x ↦ by
        rw [hp.symm ht x y, mul_comm]
      rw [heq', integral_const_mul, survivalProb_apply]
    have hswap_int : Integrable (fun y ↦ f y ^ 2 * survivalProb p D t y μ) (μ.restrict D) :=
      hprod2.swap.integral_prod_left.congr (ae_of_all _ fun y ↦ by
        dsimp only [Function.comp_apply, Prod.swap]; exact hswap y)
    simp_rw [hswap]
    exact integral_mono hswap_int hf2 fun y ↦
      (mul_le_mul_of_nonneg_left (hp.survivalProb_le_one ht y) (sq_nonneg _)).trans_eq (mul_one _)
  · have heq : subMarkovOp D p t f μ = D.indicator f :=
      funext fun x ↦ subMarkovOp_of_nonpos D p (not_lt.mp ht) f μ x
    rw [heq]
    have hind : D.indicator f =ᵐ[μ.restrict D] f :=
      indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
    refine ⟨hf.ae_eq hind.symm, le_of_eq ?_⟩
    exact integral_congr_ae (hind.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Product integrability of $(x, y) \mapsto u(x)\,p(t, x, y)\,v(y)$ on $D \times D$ for
$u, v \in L^2(D, \mu)$. -/
theorem IsSymmetricSubMarkovDensity.integrable_prod_mul_kernel_mul {μ : Measure E} [SFinite μ]
    {D : Set E} {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    {u v : E → ℝ} (hu : MemLp u 2 (μ.restrict D)) (hv : MemLp v 2 (μ.restrict D)) :
    Integrable (fun q : E × E ↦ u q.1 * p t q.1 q.2 * v q.2)
      ((μ.restrict D).prod (μ.restrict D)) := by
  have hu2 : IntegrableOn (fun x ↦ u x ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hv2 : IntegrableOn (fun y ↦ v y ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have h1 : Integrable (fun q : E × E ↦ p t q.1 q.2 * u q.1 ^ 2)
      ((μ.restrict D).prod (μ.restrict D)) := by
    have hsw := (hp.integrableOn_prod_mul_snd ht hu2).swap
    exact hsw.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
  have h2 : Integrable (fun q : E × E ↦ p t q.1 q.2 * v q.2 ^ 2)
      ((μ.restrict D).prod (μ.restrict D)) := hp.integrableOn_prod_mul_snd ht hv2
  have hsm : AEStronglyMeasurable (fun q : E × E ↦ u q.1 * p t q.1 q.2 * v q.2)
      ((μ.restrict D).prod (μ.restrict D)) :=
    (hu.aestronglyMeasurable.comp_fst.mul (kernel_measurable_pair hp t).aestronglyMeasurable).mul
      hv.aestronglyMeasurable.comp_snd
  refine (h1.add h2).mono' hsm (ae_of_all _ fun q ↦ ?_)
  have hp_nn := hp.nonneg ht q.1 q.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp_nn]
  have hab : |u q.1| * |v q.2| ≤ u q.1 ^ 2 + v q.2 ^ 2 := by
    nlinarith [sq_nonneg (|u q.1| - |v q.2|), sq_abs (u q.1), sq_abs (v q.2)]
  calc |u q.1| * p t q.1 q.2 * |v q.2|
      = p t q.1 q.2 * (|u q.1| * |v q.2|) := by ring
    _ ≤ p t q.1 q.2 * (u q.1 ^ 2 + v q.2 ^ 2) := mul_le_mul_of_nonneg_left hab hp_nn
    _ = p t q.1 q.2 * u q.1 ^ 2 + p t q.1 q.2 * v q.2 ^ 2 := by ring

/-- Symmetry of `subMarkovOp` on $L^2(D, \mu)$:
$\int_D u(x)\,(P_t^D v)(x)\,\mu(\mathrm{d}x) = \int_D (P_t^D u)(x)\,v(x)\,\mu(\mathrm{d}x)$. -/
theorem integral_mul_subMarkovOp_eq {μ : Measure E} [SFinite μ] {D : Set E} {p : ℝ → E → E → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p μ) (t : ℝ) {u v : E → ℝ}
    (hu : MemLp u 2 (μ.restrict D)) (hv : MemLp v 2 (μ.restrict D)) :
    ∫ x in D, u x * subMarkovOp D p t v μ x ∂μ =
      ∫ x in D, subMarkovOp D p t u μ x * v x ∂μ := by
  by_cases ht : 0 < t
  · have hprod := hp.integrable_prod_mul_kernel_mul ht hu hv
    calc ∫ x in D, u x * subMarkovOp D p t v μ x ∂μ
        = ∫ x in D, ∫ y in D, u x * p t x y * v y ∂μ ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only; rw [subMarkovOp_of_pos D p ht, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
      _ = ∫ y in D, ∫ x in D, u x * p t x y * v y ∂μ ∂μ := integral_integral_swap hprod
      _ = ∫ y in D, subMarkovOp D p t u μ y * v y ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only; rw [subMarkovOp_of_pos D p ht, ← integral_mul_const]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht x y]; ring)
  · have heq_u : subMarkovOp D p t u μ =ᵐ[μ.restrict D] u := by
      have : subMarkovOp D p t u μ = D.indicator u :=
        funext fun x ↦ subMarkovOp_of_nonpos D p (not_lt.mp ht) u μ x
      rw [this]; exact indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
    have heq_v : subMarkovOp D p t v μ =ᵐ[μ.restrict D] v := by
      have : subMarkovOp D p t v μ = D.indicator v :=
        funext fun x ↦ subMarkovOp_of_nonpos D p (not_lt.mp ht) v μ x
      rw [this]; exact indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
    exact integral_congr_ae (by
      filter_upwards [heq_u, heq_v] with x hxu hxv; rw [hxu, hxv])

/-- Chapman–Kolmogorov semigroup identity $P_{s+t}^D f(x) = P_s^D (P_t^D f)(x)$ for $s, t > 0$ and
$f \in L^2(D, \mu)$. -/
theorem subMarkovOp_add_time {μ : Measure E} [SFinite μ] {D : Set E} {p : ℝ → E → E → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : E → ℝ} (hf : MemLp f 2 (μ.restrict D)) (x : E) :
    subMarkovOp D p (s + t) f μ x = subMarkovOp D p s (subMarkovOp D p t f μ) μ x := by
  have hprod : Integrable (fun q : E × E ↦ p s x q.1 * p t q.1 q.2 * f q.2)
      ((μ.restrict D).prod (μ.restrict D)) :=
    hp.integrable_prod_mul_kernel_mul ht (hp.memLp_two_slice hs x) hf
  rw [subMarkovOp_of_pos D p (add_pos hs ht), subMarkovOp_of_pos D p hs]
  calc ∫ y in D, p (s + t) x y * f y ∂μ
      = ∫ y in D, ∫ z in D, p s x z * p t z y * f y ∂μ ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [hp.chapmanKolmogorov hs ht x y, ← integral_mul_const]
    _ = ∫ z in D, ∫ y in D, p s x z * p t z y * f y ∂μ ∂μ := (integral_integral_swap hprod).symm
    _ = ∫ z in D, p s x z * subMarkovOp D p t f μ z ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only; rw [subMarkovOp_of_pos D p ht, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)

/-- Chapman–Kolmogorov semigroup identity $P_{s+t}^D f(x) = P_s^D (P_t^D f)(x)$ for $s, t > 0$ and
bounded measurable $f$. -/
theorem subMarkovOp_add_time_of_bdd {μ : Measure E} [SFinite μ] {D : Set E} {p : ℝ → E → E → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : E → ℝ} (hf_m : Measurable f) {M : ℝ} (hf_b : ∀ y ∈ D, |f y| ≤ M) (x : E) :
    subMarkovOp D p (s + t) f μ x = subMarkovOp D p s (subMarkovOp D p t f μ) μ x := by
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hprod_nn : Integrable (fun q : E × E ↦ p t q.1 q.2 * p s x q.1)
      ((μ.restrict D).prod (μ.restrict D)) := by
    have hsw := (hp.integrableOn_prod_mul_snd ht (hp.integrableOn hs x)).swap
    exact hsw.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
  have hsm : AEStronglyMeasurable (fun q : E × E ↦ p s x q.1 * p t q.1 q.2 * f q.2)
      ((μ.restrict D).prod (μ.restrict D)) :=
    (((kernel_measurable_slice hp s x).comp measurable_fst).mul
      (kernel_measurable_pair hp t)).aestronglyMeasurable.mul hf_m.aestronglyMeasurable.comp_snd
  have hprod : Integrable (fun q : E × E ↦ p s x q.1 * p t q.1 q.2 * f q.2)
      ((μ.restrict D).prod (μ.restrict D)) := by
    refine (hprod_nn.const_mul (max M 0)).mono' hsm ?_
    have hmem : ∀ᵐ q : E × E ∂((μ.restrict D).prod (μ.restrict D)), q.2 ∈ D :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hp.measurableSet)
    filter_upwards [hmem] with q hq2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp.nonneg hs x q.1),
      abs_of_nonneg (hp.nonneg ht q.1 q.2)]
    calc p s x q.1 * p t q.1 q.2 * |f q.2|
        ≤ p s x q.1 * p t q.1 q.2 * max M 0 :=
          mul_le_mul_of_nonneg_left ((hf_b q.2 hq2).trans (le_max_left M 0))
            (mul_nonneg (hp.nonneg hs x q.1) (hp.nonneg ht q.1 q.2))
      _ = max M 0 * (p t q.1 q.2 * p s x q.1) := by ring
  rw [subMarkovOp_of_pos D p (add_pos hs ht), subMarkovOp_of_pos D p hs]
  calc ∫ y in D, p (s + t) x y * f y ∂μ
      = ∫ y in D, ∫ z in D, p s x z * p t z y * f y ∂μ ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [hp.chapmanKolmogorov hs ht x y, ← integral_mul_const]
    _ = ∫ z in D, ∫ y in D, p s x z * p t z y * f y ∂μ ∂μ := (integral_integral_swap hprod).symm
    _ = ∫ z in D, p s x z * subMarkovOp D p t f μ z ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only; rw [subMarkovOp_of_pos D p ht, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)

/-- Exact Dirichlet energy-plus-killing decomposition of $\langle f, (I - P_t^D) f \rangle$:
$\int_D f(x)\,(f(x) - P_t^D f(x))\,\mu(\mathrm{d}x) =
\frac{1}{2}\iint_{D \times D} (f(x) - f(y))^2 p(t, x, y)\,\mathrm{d}(\mu \times \mu) +
\int_D f(x)^2 (1 - \mathrm{survivalProb}\,p\,D\,t\,x\,\mu)\,\mu(\mathrm{d}x)$. -/
theorem integral_mul_sub_subMarkovOp_eq {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) :
    ∫ x in D, f x * (f x - subMarkovOp D p t f μ x) ∂μ =
      (1 / 2 : ℝ) * ∫ q, (f q.1 - f q.2) ^ 2 * p t q.1 q.2
          ∂((μ.restrict D).prod (μ.restrict D)) +
        ∫ x in D, f x ^ 2 * (1 - survivalProb p D t x μ) ∂μ := by
  have hf2 : IntegrableOn (fun x ↦ f x ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hpf := (memLp_two_subMarkovOp_and_le hp t hf).1
  have hfp : IntegrableOn (fun x ↦ f x * subMarkovOp D p t f μ x) D μ := hf.integrable_mul hpf
  have h1 : Integrable (fun q : E × E ↦ p t q.1 q.2 * f q.1 ^ 2)
      ((μ.restrict D).prod (μ.restrict D)) := by
    have hsw := (hp.integrableOn_prod_mul_snd ht hf2).swap
    exact hsw.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
  have h2 : Integrable (fun q : E × E ↦ p t q.1 q.2 * f q.2 ^ 2)
      ((μ.restrict D).prod (μ.restrict D)) := hp.integrableOn_prod_mul_snd ht hf2
  have hcross : Integrable (fun q : E × E ↦ f q.1 * p t q.1 q.2 * f q.2)
      ((μ.restrict D).prod (μ.restrict D)) := hp.integrable_prod_mul_kernel_mul ht hf hf
  have h1_eq : ∫ q, p t q.1 q.2 * f q.1 ^ 2 ∂((μ.restrict D).prod (μ.restrict D)) =
      ∫ x in D, f x ^ 2 * survivalProb p D t x μ ∂μ := by
    rw [integral_prod _ h1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have heq : (fun y ↦ p t x y * f x ^ 2) = fun y ↦ f x ^ 2 * p t x y :=
      funext fun y ↦ mul_comm _ _
    rw [heq, integral_const_mul, survivalProb_apply]
  have h2_eq : ∫ q, p t q.1 q.2 * f q.2 ^ 2 ∂((μ.restrict D).prod (μ.restrict D)) =
      ∫ x in D, f x ^ 2 * survivalProb p D t x μ ∂μ := by
    rw [integral_prod_symm _ h2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have heq : (fun x ↦ p t x y * f y ^ 2) = fun x ↦ f y ^ 2 * p t y x := funext fun x ↦ by
      rw [hp.symm ht x y, mul_comm]
    rw [heq, integral_const_mul, survivalProb_apply]
  have hcross_eq : ∫ q, f q.1 * p t q.1 q.2 * f q.2 ∂((μ.restrict D).prod (μ.restrict D)) =
      ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ := by
    rw [integral_prod _ hcross]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [subMarkovOp_of_pos D p ht, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hsq_expand : (fun q : E × E ↦ (f q.1 - f q.2) ^ 2 * p t q.1 q.2) =
      fun q ↦ (p t q.1 q.2 * f q.1 ^ 2 + p t q.1 q.2 * f q.2 ^ 2) -
        2 * (f q.1 * p t q.1 q.2 * f q.2) := funext fun q ↦ by ring
  have hpair_eval : ∫ q, (f q.1 - f q.2) ^ 2 * p t q.1 q.2
      ∂((μ.restrict D).prod (μ.restrict D)) =
      2 * ∫ x in D, f x ^ 2 * survivalProb p D t x μ ∂μ -
        2 * ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ := by
    have h12 : Integrable (fun q : E × E ↦ p t q.1 q.2 * f q.1 ^ 2 + p t q.1 q.2 * f q.2 ^ 2)
        ((μ.restrict D).prod (μ.restrict D)) := h1.add h2
    rw [hsq_expand, integral_sub h12 (hcross.const_mul 2), integral_add h1 h2,
      integral_const_mul, h1_eq, h2_eq, hcross_eq]
    ring
  have hsurv_int : IntegrableOn (fun x ↦ f x ^ 2 * survivalProb p D t x μ) D μ := by
    refine h1.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have heq : (fun y ↦ p t x y * f x ^ 2) = fun y ↦ f x ^ 2 * p t x y :=
      funext fun y ↦ mul_comm _ _
    rw [heq, integral_const_mul, survivalProb_apply]
  have hkill_eval : ∫ x in D, f x ^ 2 * (1 - survivalProb p D t x μ) ∂μ =
      ∫ x in D, f x ^ 2 ∂μ - ∫ x in D, f x ^ 2 * survivalProb p D t x μ ∂μ := by
    rw [← integral_sub hf2 hsurv_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hlhs_eval : ∫ x in D, f x * (f x - subMarkovOp D p t f μ x) ∂μ =
      ∫ x in D, f x ^ 2 ∂μ - ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ := by
    rw [← integral_sub hf2 hfp]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [hlhs_eval, hpair_eval, hkill_eval]; ring

/-- Nonnegativity of the quadratic form $\langle f, (I - P_t^D) f \rangle \ge 0$ for
$f \in L^2(D, \mu)$. -/
theorem integral_mul_sub_subMarkovOp_nonneg {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : MemLp f 2 (μ.restrict D)) :
    0 ≤ ∫ x in D, f x * (f x - subMarkovOp D p t f μ x) ∂μ := by
  rw [integral_mul_sub_subMarkovOp_eq hp ht hf]
  refine add_nonneg (mul_nonneg (by norm_num) ?_) ?_
  · exact integral_nonneg fun q ↦ mul_nonneg (sq_nonneg _) (hp.nonneg ht q.1 q.2)
  · exact setIntegral_nonneg hp.measurableSet fun x _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hp.survivalProb_le_one ht x))

/-- Beurling–Deny normal contraction inequality for `subMarkovOp`: for any normal contraction
$\varphi$ (`IsNormalContraction φ`) and $f \in L^2(D, \mu)$,
$\langle \varphi \circ f, (I - P_t^D)(\varphi \circ f) \rangle \le
\langle f, (I - P_t^D) f \rangle$. -/
theorem integral_mul_sub_subMarkovOp_comp_le {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : IsNormalContraction φ) {f : E → ℝ} (hf : MemLp f 2 (μ.restrict D)) :
    ∫ x in D, φ (f x) * (φ (f x) - subMarkovOp D p t (φ ∘ f) μ x) ∂μ ≤
      ∫ x in D, f x * (f x - subMarkovOp D p t f μ x) ∂μ := by
  have hφ_abs := (isNormalContraction_iff_abs_sub_le φ).mp hφ
  have hφ_le_abs : ∀ r : ℝ, |φ r| ≤ |r| := fun r ↦ by
    have h := hφ_abs.2 r 0; rw [hφ_abs.1, sub_zero, sub_zero] at h; exact h
  have hφf : MemLp (φ ∘ f) 2 (μ.restrict D) := by
    have hcont : Continuous φ := ((isNormalContraction_iff φ).mp hφ).2.continuous
    refine hf.mono (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Function.comp_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hφ_le_abs (f x)
  have hlhs := integral_mul_sub_subMarkovOp_eq hp ht hφf
  simp only [Function.comp_apply] at hlhs
  rw [hlhs, integral_mul_sub_subMarkovOp_eq hp ht hf]
  have hf2 : IntegrableOn (fun x ↦ f x ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hφf2 : IntegrableOn (fun x ↦ (φ ∘ f) x ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hφf.aestronglyMeasurable).mp hφf
  have hint_pair : ∀ {g : E → ℝ}, MemLp g 2 (μ.restrict D) →
      Integrable (fun q : E × E ↦ (g q.1 - g q.2) ^ 2 * p t q.1 q.2)
        ((μ.restrict D).prod (μ.restrict D)) := fun {g} hg ↦ by
    have hg2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
    have h1 : Integrable (fun q : E × E ↦ p t q.1 q.2 * g q.1 ^ 2)
        ((μ.restrict D).prod (μ.restrict D)) := by
      have hsw := (hp.integrableOn_prod_mul_snd ht hg2).swap
      exact hsw.congr (ae_of_all _ fun q ↦ by
        dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
    have h2 := hp.integrableOn_prod_mul_snd ht hg2
    have hcr := hp.integrable_prod_mul_kernel_mul ht hg hg
    have heq : (fun q : E × E ↦ (g q.1 - g q.2) ^ 2 * p t q.1 q.2) =
        fun q ↦ (p t q.1 q.2 * g q.1 ^ 2 + p t q.1 q.2 * g q.2 ^ 2) -
          2 * (g q.1 * p t q.1 q.2 * g q.2) := funext fun q ↦ by ring
    rw [heq]; exact (h1.add h2).sub (hcr.const_mul 2)
  have hint_kill : ∀ {g : E → ℝ}, IntegrableOn (fun x ↦ g x ^ 2) D μ →
      IntegrableOn (fun x ↦ g x ^ 2 * (1 - survivalProb p D t x μ)) D μ := fun {g} hg2 ↦ by
    have h1 : Integrable (fun q : E × E ↦ p t q.1 q.2 * g q.1 ^ 2)
        ((μ.restrict D).prod (μ.restrict D)) := by
      have hsw := (hp.integrableOn_prod_mul_snd ht hg2).swap
      exact hsw.congr (ae_of_all _ fun q ↦ by
        dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
    have hsurv : IntegrableOn (fun x ↦ g x ^ 2 * survivalProb p D t x μ) D μ := by
      refine h1.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have heq : (fun y ↦ p t x y * g x ^ 2) = fun y ↦ g x ^ 2 * p t x y :=
        funext fun y ↦ mul_comm _ _
      rw [heq, integral_const_mul, survivalProb_apply]
    exact (hg2.sub hsurv).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · refine integral_mono (hint_pair hφf) (hint_pair hf) fun q ↦ ?_
    have hsq : (φ (f q.1) - φ (f q.2)) ^ 2 ≤ (f q.1 - f q.2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ_abs.2 (f q.1) (f q.2)) 2
    exact mul_le_mul_of_nonneg_right hsq (hp.nonneg ht q.1 q.2)
  · refine integral_mono (hint_kill hφf2) (hint_kill hf2) fun x ↦ ?_
    have hsq : φ (f x) ^ 2 ≤ f x ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ_le_abs (f x)) 2
    exact mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr (hp.survivalProb_le_one ht x))

/-- Semigroup inner-product identity
$\int_D (P_s^D f)(x)\,(P_t^D f)(x)\,\mu(\mathrm{d}x) =
\int_D f(x)\,(P_{s+t}^D f)(x)\,\mu(\mathrm{d}x)$
for $s, t \ge 0$ and $f \in L^2(D, \mu)$. -/
theorem integral_subMarkovOp_mul_subMarkovOp_eq {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) {f : E → ℝ} (hf : MemLp f 2 (μ.restrict D)) :
    ∫ x in D, subMarkovOp D p s f μ x * subMarkovOp D p t f μ x ∂μ =
      ∫ x in D, f x * subMarkovOp D p (s + t) f μ x ∂μ := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [zero_add]
    have h0 : subMarkovOp D p 0 f μ =ᵐ[μ.restrict D] f := by
      have : subMarkovOp D p 0 f μ = D.indicator f := funext fun x ↦ subMarkovOp_zero D p f μ x
      rw [this]; exact indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
    exact integral_congr_ae (h0.mono fun x hx ↦ by dsimp only; rw [hx])
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [add_zero]
      have h0 : subMarkovOp D p 0 f μ =ᵐ[μ.restrict D] f := by
        have : subMarkovOp D p 0 f μ = D.indicator f := funext fun x ↦ subMarkovOp_zero D p f μ x
        rw [this]; exact indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
      calc ∫ x in D, subMarkovOp D p s f μ x * subMarkovOp D p 0 f μ x ∂μ
          = ∫ x in D, subMarkovOp D p s f μ x * f x ∂μ :=
            integral_congr_ae (h0.mono fun x hx ↦ by dsimp only; rw [hx])
        _ = ∫ x in D, f x * subMarkovOp D p s f μ x ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    · rw [← integral_mul_subMarkovOp_eq hp s hf (memLp_two_subMarkovOp_and_le hp t hf).1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [subMarkovOp_add_time hp hs_pos ht_pos hf x])

/-- Midpoint convexity of $t \mapsto \int_D f(x)\,(P_t^D f)(x)\,\mu(\mathrm{d}x)$ on $[0, \infty)$.
-/
theorem midpoint_le_integral_mul_subMarkovOp {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) {f : E → ℝ} (hf : MemLp f 2 (μ.restrict D)) :
    ∫ x in D, f x * subMarkovOp D p ((s + t) / 2) f μ x ∂μ ≤
      (1 / 2 : ℝ) * (∫ x in D, f x * subMarkovOp D p s f μ x ∂μ +
        ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ) := by
  have hs2 : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
  have ht2 : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
  have hps := (memLp_two_subMarkovOp_and_le hp (s / 2) hf).1
  have hpt := (memLp_two_subMarkovOp_and_le hp (t / 2) hf).1
  have hsq_s : ∫ x in D, subMarkovOp D p (s / 2) f μ x ^ 2 ∂μ =
      ∫ x in D, f x * subMarkovOp D p s f μ x ∂μ := by
    have h := integral_subMarkovOp_mul_subMarkovOp_eq hp hs2 hs2 hf
    rw [add_halves] at h; simpa only [sq] using h
  have hsq_t : ∫ x in D, subMarkovOp D p (t / 2) f μ x ^ 2 ∂μ =
      ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ := by
    have h := integral_subMarkovOp_mul_subMarkovOp_eq hp ht2 ht2 hf
    rw [add_halves] at h; simpa only [sq] using h
  have hmid : ∫ x in D, subMarkovOp D p (s / 2) f μ x * subMarkovOp D p (t / 2) f μ x ∂μ =
      ∫ x in D, f x * subMarkovOp D p ((s + t) / 2) f μ x ∂μ := by
    have h := integral_subMarkovOp_mul_subMarkovOp_eq hp hs2 ht2 hf
    rwa [← add_div] at h
  have hmul_int : IntegrableOn (fun x ↦ subMarkovOp D p (s / 2) f μ x *
      subMarkovOp D p (t / 2) f μ x) D μ := hps.integrable_mul hpt
  have hs2_int : IntegrableOn (fun x ↦ subMarkovOp D p (s / 2) f μ x ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hps.aestronglyMeasurable).mp hps
  have ht2_int : IntegrableOn (fun x ↦ subMarkovOp D p (t / 2) f μ x ^ 2) D μ :=
    (memLp_two_iff_integrable_sq hpt.aestronglyMeasurable).mp hpt
  rw [← hmid, ← hsq_s, ← hsq_t, ← integral_add hs2_int ht2_int, ← integral_const_mul]
  refine integral_mono hmul_int ((hs2_int.add ht2_int).const_mul (1 / 2)) fun x ↦ ?_
  dsimp only
  nlinarith [sq_nonneg (subMarkovOp D p (s / 2) f μ x - subMarkovOp D p (t / 2) f μ x)]

/-- Time-monotonicity of $t \mapsto \int_D f(x)\,(P_t^D f)(x)\,\mu(\mathrm{d}x)$ on
$[0, \infty)$. -/
theorem antitoneOn_integral_mul_subMarkovOp {μ : Measure E} [SFinite μ] {D : Set E}
    {p : ℝ → E → E → ℝ} (hp : IsSymmetricSubMarkovDensity D p μ) {f : E → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) :
    AntitoneOn (fun t ↦ ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ) (Ici 0) := by
  intro s hs t ht hst
  dsimp only
  have hs2 : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
  have ht2 : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
  have hhalf : ∫ x in D, f x * subMarkovOp D p s f μ x ∂μ =
      ∫ x in D, subMarkovOp D p (s / 2) f μ x ^ 2 ∂μ := by
    have h := integral_subMarkovOp_mul_subMarkovOp_eq hp hs2 hs2 hf
    rw [add_halves] at h; simpa only [sq] using h.symm
  have hdt : 0 ≤ (t - s) / 2 := div_nonneg (sub_nonneg.mpr hst) (by norm_num)
  have hps := (memLp_two_subMarkovOp_and_le hp (s / 2) hf).1
  have hcontr := (memLp_two_subMarkovOp_and_le hp ((t - s) / 2) hps).2
  have hcomp : ∫ x in D, subMarkovOp D p ((t - s) / 2) (subMarkovOp D p (s / 2) f μ) μ x ^ 2 ∂μ =
      ∫ x in D, f x * subMarkovOp D p t f μ x ∂μ := by
    rcases hs2.eq_or_lt with hs0 | hs_pos
    · have hs_eq : s = 0 := by linarith
      subst hs_eq; simp only [sub_zero, zero_div]
      have h0 : subMarkovOp D p 0 f μ =ᵐ[μ.restrict D] f := by
        have : subMarkovOp D p 0 f μ = D.indicator f := funext fun x ↦ subMarkovOp_zero D p f μ x
        rw [this]; exact indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
      rcases hdt.eq_or_lt with ht0 | ht_pos
      · have ht_eq : t = 0 := by linarith
        subst ht_eq
        have h00 : subMarkovOp D p 0 (subMarkovOp D p 0 f μ) μ =ᵐ[μ.restrict D] f := by
          have : subMarkovOp D p 0 (subMarkovOp D p 0 f μ) μ =
              D.indicator (subMarkovOp D p 0 f μ) :=
            funext fun x ↦ subMarkovOp_zero D p _ μ x
          rw [this]; exact (indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet).trans h0
        exact integral_congr_ae (by
          filter_upwards [h0, h00] with x hx1 hx2
          rw [zero_div, hx1, hx2, sq])
      · have ht_pos' : 0 < t / 2 := by simpa only [sub_zero] using ht_pos
        have hcongr : ∀ x, subMarkovOp D p (t / 2) (subMarkovOp D p 0 f μ) μ x =
            subMarkovOp D p (t / 2) f μ x := fun x ↦ subMarkovOp_congr_ae ht_pos' h0 x
        simp_rw [hcongr]
        have h := integral_subMarkovOp_mul_subMarkovOp_eq hp ht2 ht2 hf
        rw [add_halves] at h; simpa only [sq] using h
    · rcases hdt.eq_or_lt with hdt0 | hdt_pos
      · have hts : t = s := by linarith
        subst hts; rw [sub_self, zero_div]
        have h0 : subMarkovOp D p 0 (subMarkovOp D p (t / 2) f μ) μ =ᵐ[μ.restrict D]
            subMarkovOp D p (t / 2) f μ := by
          have : subMarkovOp D p 0 (subMarkovOp D p (t / 2) f μ) μ =
              D.indicator (subMarkovOp D p (t / 2) f μ) :=
            funext fun x ↦ subMarkovOp_zero D p _ μ x
          rw [this]; exact indicator_ae_eq_restrict hp.measurableSet.nullMeasurableSet
        rw [hhalf]
        exact integral_congr_ae (h0.mono fun x hx ↦ by dsimp only; rw [hx])
      · have hadd : ∀ x, subMarkovOp D p ((t - s) / 2) (subMarkovOp D p (s / 2) f μ) μ x =
            subMarkovOp D p (t / 2) f μ x := fun x ↦ by
          rw [← subMarkovOp_add_time hp hdt_pos hs_pos hf x]; ring_nf
        simp_rw [hadd]
        have h := integral_subMarkovOp_mul_subMarkovOp_eq hp ht2 ht2 hf
        rw [add_halves] at h; simpa only [sq] using h
  rw [hhalf, ← hcomp]; exact hcontr

end SubMarkovOperator

/-! ### 2. Midpoint Convexity Upgrade and Tent Mollification -/

section ConvexityAndMollification

/-- A function that is continuous and midpoint-convex on $[0, \infty)$ is convex on $[0, \infty)$.
-/
theorem convexOn_Ici_of_continuousOn_of_midpoint {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ici 0))
    (hmid : ∀ s ≥ 0, ∀ t ≥ 0, g ((s + t) / 2) ≤ (1 / 2 : ℝ) * (g s + g t)) :
    ConvexOn ℝ (Ici 0) g := by
  have hdyad : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ s ≥ 0, ∀ t ≥ 0,
      g ((1 - (k : ℝ) / (2 : ℝ) ^ n) * s + ((k : ℝ) / (2 : ℝ) ^ n) * t) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * g s + ((k : ℝ) / (2 : ℝ) ^ n) * g t := by
    intro n
    induction n with
    | zero =>
      intro k hk s _ t _
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> norm_num
    | succ n ih =>
      intro k hk s hs t ht
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      by_cases hle : k ≤ 2 ^ n
      · let θ : ℝ := (k : ℝ) / (2 : ℝ) ^ n
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ ≤ 1 := (div_le_one h2n_pos).mpr (by exact_mod_cast hle)
        let u : ℝ := (1 - θ) * s + θ * t
        have hu0 : 0 ≤ u := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hs) (mul_nonneg hθ0 ht)
        have harg : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * s +
            ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * t = (s + u) / 2 := by
          dsimp only [u, θ]; rw [pow_succ]; field_simp; ring
        rw [harg]
        have h1 := hmid s hs u hu0
        have h2 := ih k hle s hs t ht
        have hrhs : (1 / 2 : ℝ) * (g s + ((1 - θ) * g s + θ * g t)) =
            (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * g s +
              ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * g t := by
          dsimp only [θ]; rw [pow_succ]; field_simp; ring
        linarith
      · let m : ℕ := k - 2 ^ n
        have hm_le : m ≤ 2 ^ n := by omega
        have hk_eq : (k : ℝ) = (m : ℝ) + (2 : ℝ) ^ n := by
          have : k = m + 2 ^ n := by omega
          exact_mod_cast this
        let θ : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ ≤ 1 := (div_le_one h2n_pos).mpr (by exact_mod_cast hm_le)
        let v : ℝ := (1 - θ) * s + θ * t
        have hv0 : 0 ≤ v := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hs) (mul_nonneg hθ0 ht)
        have harg : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * s +
            ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * t = (v + t) / 2 := by
          dsimp only [v, θ]; rw [hk_eq, pow_succ]; field_simp; ring
        rw [harg]
        have h1 := hmid v hv0 t ht
        have h2 := ih m hm_le s hs t ht
        have hrhs : (1 / 2 : ℝ) * (((1 - θ) * g s + θ * g t) + g t) =
            (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * g s +
              ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * g t := by
          dsimp only [θ]; rw [hk_eq, pow_succ]; field_simp; ring
        linarith
  refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb1 : b ≤ 1 := by linarith
  let k : ℕ → ℕ := fun n ↦ Nat.floor (b * (2 : ℝ) ^ n)
  let θ : ℕ → ℝ := fun n ↦ (k n : ℝ) / (2 : ℝ) ^ n
  have hk_le : ∀ n, k n ≤ 2 ^ n := fun n ↦ by
    have hmul : b * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    exact Nat.floor_le_of_le hmul
  have hθ_tendsto : Tendsto θ atTop (nhds b) := by
    have hlow : ∀ n, b - (1 / 2 : ℝ) ^ n ≤ θ n := fun n ↦ by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl : b * (2 : ℝ) ^ n - 1 < (k n : ℝ) := by
        have := Nat.lt_floor_add_one (b * (2 : ℝ) ^ n); linarith
      have hdiv : (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n ≤ θ n :=
        (div_le_div_iff_of_pos_right h2n).mpr hfl.le
      have heq : (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = b - (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow]; field_simp
      linarith
    have hhigh : ∀ n, θ n ≤ b := fun n ↦ by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact (div_le_iff₀ h2n).mpr (Nat.floor_le (mul_nonneg hb h2n.le))
    have hlo_lim : Tendsto (fun n : ℕ ↦ b - (1 / 2 : ℝ) ^ n) atTop (nhds b) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [sub_zero] using tendsto_const_nhds.sub hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlow hhigh
  have harg_mem : ∀ n, (1 - θ n) * s + θ n * t ∈ Ici (0 : ℝ) := fun n ↦ by
    have hθ0 : 0 ≤ θ n := by positivity
    have hθ1 : θ n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk_le n)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hs) (mul_nonneg hθ0 ht)
  have harg_lim : Tendsto (fun n ↦ (1 - θ n) * s + θ n * t) atTop (nhds ((1 - b) * s + b * t)) :=
    ((tendsto_const_nhds.sub hθ_tendsto).mul tendsto_const_nhds).add
      (hθ_tendsto.mul tendsto_const_nhds)
  have hlim_mem : (1 - b) * s + b * t ∈ Ici (0 : ℝ) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hb1) hs) (mul_nonneg hb ht)
  have hlhs_lim : Tendsto (fun n ↦ g ((1 - θ n) * s + θ n * t)) atTop
      (nhds (g ((1 - b) * s + b * t))) :=
    (hcont.continuousWithinAt hlim_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_lim
        (Eventually.of_forall harg_mem))
  have hrhs_lim : Tendsto (fun n ↦ (1 - θ n) * g s + θ n * g t) atTop
      (nhds ((1 - b) * g s + b * g t)) :=
    ((tendsto_const_nhds.sub hθ_tendsto).mul tendsto_const_nhds).add
      (hθ_tendsto.mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Eventually.of_forall fun n ↦ hdyad n (k n) (hk_le n) s hs t ht)

/-- Total Lebesgue mass $\int_{\mathbb{R}^d} \mathrm{unitTentProfile}\,d\,z\,\mathrm{d}z$ of the
unit tent kernel. -/
noncomputable def tentMass (d : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), unitTentProfile d z

/-- Definitional unfolding of `tentMass`. -/
lemma tentMass_def (d : ℕ) :
    tentMass d = ∫ z : EuclideanSpace ℝ (Fin d), unitTentProfile d z := rfl

/-- Integrability of `unitTentProfile d` on $\mathbb{R}^d$. -/
theorem integrable_unitTentProfile (d : ℕ) : Integrable (unitTentProfile d) volume :=
  (lipschitzWith_unitTentProfile d).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_unitTentProfile d)

/-- Strict positivity of `tentMass d` for every dimension $d \in \mathbb{N}$. -/
theorem tentMass_pos (d : ℕ) : 0 < tentMass d := by
  have hnn : 0 ≤ᵐ[volume] unitTentProfile d := ae_of_all _ (unitTentProfile_nonneg d)
  have hint := integrable_unitTentProfile d
  have hge : 0 ≤ tentMass d := integral_nonneg (unitTentProfile_nonneg d)
  rcases hge.eq_or_lt with h0 | hpos
  · exfalso
    exact not_ae_eq_zero_unitTentProfile d
      ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm)
  · exact hpos

/-- Normalized mollifier of $f$ at radius $\rho$ against `unitTentProfile`:
$(M_\rho f)(x) = c_d^{-1} \int_{\mathbb{R}^d} \mathrm{unitTentProfile}\,d\,z \, f(x - \rho z)\,
\mathrm{d}z$. -/
noncomputable def tentMollify (d : ℕ) (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * f (x - ρ • z)

/-- Definitional unfolding of `tentMollify`. -/
lemma tentMollify_def (d : ℕ) (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tentMollify d ρ f x = (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * f (x - ρ • z) := rfl

/-- Change-of-variables representation of `tentMollify` for $\rho > 0$. -/
theorem tentMollify_eq_integral_sub {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tentMollify d ρ f x =
      (tentMass d)⁻¹ * (ρ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
        ∫ y, unitTentProfile d (ρ⁻¹ • (x - y)) * f y := by
  rw [tentMollify_def]
  have h1 : (fun z : EuclideanSpace ℝ (Fin d) ↦ unitTentProfile d z * f (x - ρ • z)) =
      fun z ↦ (fun w ↦ unitTentProfile d (ρ⁻¹ • w) * f (x - w)) (ρ • z) := by
    ext z; dsimp only; rw [inv_smul_smul₀ hρ.ne']
  have hsc := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun w ↦ unitTentProfile d (ρ⁻¹ • w) * f (x - w)) ρ (hR := hρ.le)
  have hsub : ∫ w, unitTentProfile d (ρ⁻¹ • w) * f (x - w) =
      ∫ y, unitTentProfile d (ρ⁻¹ • (x - y)) * f y := by
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self (fun y ↦ unitTentProfile d (ρ⁻¹ • (x - y)) * f y) volume x
  rw [h1, hsc, smul_eq_mul, hsub, mul_assoc]

/-- `tentMollify d ρ f` is Lipschitz whenever $f \in L^1(\mathbb{R}^d)$ and $\rho > 0$. -/
theorem exists_lipschitzWith_tentMollify {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∃ K : ℝ≥0, LipschitzWith K (tentMollify d ρ f) := by
  let C : ℝ := (tentMass d)⁻¹ * (ρ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
    ρ⁻¹ * ∫ y, |f y|
  have hC : 0 ≤ C := by
    have htm := (tentMass_pos d).le
    have hint_nn : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ ↦ abs_nonneg _
    positivity
  refine ⟨⟨C, hC⟩, lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, tentMollify_eq_integral_sub hρ f x₁,
    tentMollify_eq_integral_sub hρ f x₂, ← mul_sub]
  have hint_fn : ∀ x, Integrable (fun y ↦ unitTentProfile d (ρ⁻¹ • (x - y)) * f y) volume := by
    intro x
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        unitTentProfile d (ρ⁻¹ • (x - y))) :=
      (lipschitzWith_unitTentProfile d).continuous.comp
        ((continuous_const.sub continuous_id').const_smul ρ⁻¹)
    refine hf.norm.mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    have hub : unitTentProfile d (ρ⁻¹ • (x - y)) ≤ 1 := by
      rw [unitTentProfile_apply]
      exact max_le (by linarith [norm_nonneg (ρ⁻¹ • (x - y))]) zero_le_one
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitTentProfile_nonneg d _), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hub (abs_nonneg _)).trans_eq (one_mul _)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (tentMass_pos d).le)
    (inv_nonneg.mpr (pow_nonneg hρ.le _))), ← integral_sub (hint_fn x₁) (hint_fn x₂)]
  have hdiff_int : Integrable (fun y ↦ ρ⁻¹ * ‖x₁ - x₂‖ * |f y|) volume :=
    hf.norm.const_mul (ρ⁻¹ * ‖x₁ - x₂‖)
  have hle_int : |∫ y, (unitTentProfile d (ρ⁻¹ • (x₁ - y)) * f y -
      unitTentProfile d (ρ⁻¹ • (x₂ - y)) * f y)| ≤ ∫ y, ρ⁻¹ * ‖x₁ - x₂‖ * |f y| := by
    refine abs_integral_le_integral_abs.trans (integral_mono ((hint_fn x₁).sub (hint_fn x₂)).norm
      hdiff_int fun y ↦ ?_)
    have hfac : unitTentProfile d (ρ⁻¹ • (x₁ - y)) * f y -
        unitTentProfile d (ρ⁻¹ • (x₂ - y)) * f y =
        (unitTentProfile d (ρ⁻¹ • (x₁ - y)) - unitTentProfile d (ρ⁻¹ • (x₂ - y))) * f y := by ring
    rw [hfac, abs_mul]
    have hlip := (lipschitzWith_unitTentProfile d).dist_le_mul (ρ⁻¹ • (x₁ - y)) (ρ⁻¹ • (x₂ - y))
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub,
      show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hρ.le)] at hlip
    exact mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
  have heq_rhs : (tentMass d)⁻¹ * (ρ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
      ∫ y, ρ⁻¹ * ‖x₁ - x₂‖ * |f y| = C * ‖x₁ - x₂‖ := by
    rw [integral_const_mul]; dsimp only [C]; ring
  exact (mul_le_mul_of_nonneg_left hle_int (mul_nonneg (inv_nonneg.mpr (tentMass_pos d).le)
    (inv_nonneg.mpr (pow_nonneg hρ.le _)))).trans_eq heq_rhs

/-- Pointwise deviation bound for `tentMollify` on bounded continuous functions. -/
theorem abs_tentMollify_sub_le {d : ℕ} {ρ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    {η : ℝ} (hosc : ∀ x z, ‖z‖ ≤ 1 → |f (x - ρ • z) - f x| ≤ η)
    (x : EuclideanSpace ℝ (Fin d)) :
    |tentMollify d ρ f x - f x| ≤ η := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hint_prod : Integrable (fun z ↦ unitTentProfile d z * f (x - ρ • z)) volume := by
    have hcont_prod : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        unitTentProfile d z * f (x - ρ • z)) :=
      (lipschitzWith_unitTentProfile d).continuous.mul
        (hf_cont.comp (continuous_const.sub (continuous_id'.const_smul ρ)))
    refine ((integrable_unitTentProfile d).const_mul (max M 0)).mono'
      hcont_prod.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitTentProfile_nonneg d z)]
    calc unitTentProfile d z * |f (x - ρ • z)|
        ≤ unitTentProfile d z * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (unitTentProfile_nonneg d z)
      _ = max M 0 * unitTentProfile d z := mul_comm _ _
  have hint_fx : Integrable (fun z ↦ unitTentProfile d z * f x) volume :=
    (integrable_unitTentProfile d).mul_const (f x)
  have hsub : tentMollify d ρ f x - f x =
      (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * (f (x - ρ • z) - f x) := by
    rw [tentMollify_def]
    have hmul : (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * f x = f x := by
      rw [integral_mul_const, ← tentMass_def, inv_mul_cancel_left₀ (tentMass_pos d).ne']
    conv_lhs => rw [← hmul]
    rw [← mul_sub, ← integral_sub hint_prod hint_fx]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (tentMass_pos d).le)]
  have hint_diff : Integrable (fun z ↦ unitTentProfile d z * (f (x - ρ • z) - f x)) volume :=
    (hint_prod.sub hint_fx).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
  have hle : |∫ z, unitTentProfile d z * (f (x - ρ • z) - f x)| ≤ η * tentMass d := by
    calc |∫ z, unitTentProfile d z * (f (x - ρ • z) - f x)|
        ≤ ∫ z, |unitTentProfile d z * (f (x - ρ • z) - f x)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, η * unitTentProfile d z := by
          refine integral_mono hint_diff.norm
            ((integrable_unitTentProfile d).const_mul η) fun z ↦ ?_
          rw [abs_mul, abs_of_nonneg (unitTentProfile_nonneg d z)]
          by_cases hz : ‖z‖ ≤ 1
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hosc x z hz) (unitTentProfile_nonneg d z)
          · push Not at hz
            rw [unitTentProfile_eq_zero_of_one_le hz.le, zero_mul, mul_zero]
      _ = η * tentMass d := by rw [integral_const_mul, tentMass_def]
  calc (tentMass d)⁻¹ * |∫ z, unitTentProfile d z * (f (x - ρ • z) - f x)|
      ≤ (tentMass d)⁻¹ * (η * tentMass d) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (tentMass_pos d).le)
    _ = η := by rw [mul_comm η, inv_mul_cancel_left₀ (tentMass_pos d).ne']

/-- Support control for `tentMollify`: if `f` vanishes on `Metric.closedBall x ρ` (for `ρ > 0`),
then `tentMollify d ρ f x = 0`. -/
theorem tentMollify_eq_zero_of_vanish_closedBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hvan : ∀ y ∈ Metric.closedBall x ρ, f y = 0) :
    tentMollify d ρ f x = 0 := by
  rw [tentMollify_def]
  have hzero : ∀ z, unitTentProfile d z * f (x - ρ • z) = 0 := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · have hmem : x - ρ • z ∈ Metric.closedBall x ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm, show x - ρ • z - x = -(ρ • z) by abel, norm_neg,
          norm_smul, Real.norm_of_nonneg hρ]
        exact (mul_le_mul_of_nonneg_left hz hρ).trans_eq (mul_one _)
      rw [hvan _ hmem, mul_zero]
    · push Not at hz
      rw [unitTentProfile_eq_zero_of_one_le hz.le, zero_mul]
  simp_rw [hzero]
  rw [integral_zero, mul_zero]

end ConvexityAndMollification

end ProbabilityTheory
