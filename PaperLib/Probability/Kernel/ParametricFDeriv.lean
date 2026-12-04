module

public import PaperLib.Probability.Kernel.ParametricExpectation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Parametric Kernel Fréchet Differentiation and Quadratic Taylor Remainder

This module establishes measure-level and kernel-level Leibniz Fréchet differentiation under the
integral sign, Lipschitz Fréchet-derivative bounds, mean-value increments, sharp quadratic
first-order Taylor remainder bounds, and composition-product $(\mu \otimes_{\mathrm{m}} \kappa)$
integrated estimates for parametric integrands satisfying
`ProbabilityTheory.HasDominatedLipschitzFDeriv`:

- Measure-level nonnegativity of the derivative norm bound $L_0$ and Lipschitz modulus $L_1$,
  Bochner integrability of $y \mapsto D_\beta h(y, \beta)$, Fréchet differentiability and
  derivative interchange $D_\beta(\int h(y, \beta)\,\mathrm{d}\nu(y)) =
  \int D_\beta h(y, \beta)\,\mathrm{d}\nu(y)$, operator-norm and Lipschitz bounds on the integral
  derivative, mean-value Lipschitz bounds on $\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$,
  and the sharp $\frac{1}{2}(\int L_1\,\mathrm{d}\nu)\lVert\beta - \beta_0\rVert^2$ quadratic
  first-order Taylor remainder estimate into any complete normed space.
- Kernel-level counterparts for `ProbabilityTheory.Kernel.parametricExpectation`
  ($F_\kappa(x, \beta) = \int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$), identifying
  $D_\beta F_\kappa(x, \beta_0)$ with the parametric kernel expectation of the slice Fréchet
  derivatives and deriving pointwise derivative, Lipschitz, and quadratic Taylor remainder bounds.
- Composition-product $(\mu \otimes_{\mathrm{m}} \kappa)$ measurability, integrability, Fubini
  derivative-expectation interchange, and integrated operator-norm, Lipschitz, and quadratic Taylor
  remainder bounds across the state space.

## Main declarations

- `ProbabilityTheory.HasDominatedLipschitzFDeriv.hasFDerivAt_integral`,
  `ProbabilityTheory.HasDominatedLipschitzFDeriv.fderiv_integral`: Leibniz Fréchet differentiation
  under a general measure $\nu$.
- `ProbabilityTheory.HasDominatedLipschitzFDeriv.norm_fderiv_integral_le`,
  `ProbabilityTheory.HasDominatedLipschitzFDeriv.norm_fderiv_integral_sub_le`,
  `ProbabilityTheory.HasDominatedLipschitzFDeriv.norm_integral_sub_le`: operator-norm, derivative
  Lipschitz, and integral Lipschitz bounds under `HasDominatedLipschitzFDeriv`.
- `ProbabilityTheory.HasDominatedLipschitzFDeriv.norm_integral_taylor_sub_le`: sharp $\frac{1}{2}$
  quadratic first-order Taylor remainder bound for Bochner integrals into a Banach space.
- `ProbabilityTheory.Kernel.hasFDerivAt_parametricExpectation`,
  `ProbabilityTheory.Kernel.fderiv_parametricExpectation`,
  `ProbabilityTheory.Kernel.norm_parametricExpectation_taylor_sub_le`: kernel-level Leibniz
  differentiation and quadratic Taylor remainder bounds for
  `ProbabilityTheory.Kernel.parametricExpectation`.
- `ProbabilityTheory.Kernel.integral_norm_fderiv_parametricExpectation_le`,
  `ProbabilityTheory.Kernel.integral_norm_parametricExpectation_taylor_sub_le`: integrated
  composition-product $(\mu \otimes_{\mathrm{m}} \kappa)$ Fréchet-derivative and Taylor remainder
  bounds.
-/

@[expose] public section

section MeasureParametricFDeriv

open MeasureTheory Filter Set

namespace ProbabilityTheory

variable {𝒴 E F : Type*} [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $0 \le L_0(y)$ for $\nu$-almost every $y$. -/
lemma HasDominatedLipschitzFDeriv.ae_nonneg_bound {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    0 ≤ᵐ[ν] L₀ :=
  H.ae_norm_fderiv_le.mono fun _ hy ↦ (norm_nonneg _).trans (hy 0)

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $0 \le \int L_0(y)\,\mathrm{d}\nu(y)$. -/
lemma HasDominatedLipschitzFDeriv.integral_bound_nonneg {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    0 ≤ ∫ y, L₀ y ∂ν :=
  integral_nonneg_of_ae H.ae_nonneg_bound

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $0 \le L_1(y)\lVert\beta - \beta'\rVert$ for $\nu$-almost every $y$ and all
$\beta, \beta' \in E$. -/
lemma HasDominatedLipschitzFDeriv.ae_nonneg_lipBound_mul_norm {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β β' : E) :
    0 ≤ᵐ[ν] fun y ↦ L₁ y * ‖β - β'‖ :=
  H.ae_norm_fderiv_sub_le.mono fun _ hy ↦ (norm_nonneg _).trans (hy β β')

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $0 \le (\int L_1(y)\,\mathrm{d}\nu(y))\lVert\beta - \beta'\rVert$ for all
$\beta, \beta' \in E$ without any nontriviality assumption on $E$. -/
lemma HasDominatedLipschitzFDeriv.integral_lipBound_mul_norm_nonneg {ν : Measure 𝒴}
    {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β β' : E) :
    0 ≤ (∫ y, L₁ y ∂ν) * ‖β - β'‖ := by
  by_cases hβ : β = β'
  · rw [hβ, sub_self, norm_zero, mul_zero]
  · rw [← integral_mul_const]
    exact integral_nonneg_of_ae (H.ae_nonneg_lipBound_mul_norm β β')

/-- Over a nontrivial real normed space $E$, if $h$ satisfies
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants $(L_0, L_1)$, then
$0 \le L_1(y)$ for $\nu$-almost every $y$. -/
lemma HasDominatedLipschitzFDeriv.ae_nonneg_lipBound [Nontrivial E] {ν : Measure 𝒴}
    {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    0 ≤ᵐ[ν] L₁ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  filter_upwards [H.ae_norm_fderiv_sub_le] with _ hy
  have hle : 0 ≤ L₁ _ * ‖v - 0‖ := (norm_nonneg _).trans (hy v 0)
  rw [sub_zero] at hle
  exact nonneg_of_mul_nonneg_left hle hv_pos

/-- Over a nontrivial real normed space $E$, if $h$ satisfies
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants $(L_0, L_1)$, then
$0 \le \int L_1(y)\,\mathrm{d}\nu(y)$. -/
lemma HasDominatedLipschitzFDeriv.integral_lipBound_nonneg [Nontrivial E] {ν : Measure 𝒴}
    {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    0 ≤ ∫ y, L₁ y ∂ν :=
  integral_nonneg_of_ae H.ae_nonneg_lipBound

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $y \mapsto D_\beta h(y, \beta)$ is Bochner integrable under $\nu$ for every
$\beta \in E$. -/
lemma HasDominatedLipschitzFDeriv.integrable_fderiv {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β : E) :
    Integrable (fun y ↦ fderiv ℝ (h y) β) ν :=
  H.integrable_bound.mono' (H.aestronglyMeasurable_fderiv β)
    (H.ae_norm_fderiv_le.mono fun _ hy ↦ hy β)

/-- **Measure-level Leibniz Fréchet differentiation**: if $h$ satisfies
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants $(L_0, L_1)$, then at
every $\beta_0 \in E$ the Bochner integral $\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$ has
Fréchet derivative $\int D_\beta h(y, \beta_0)\,\mathrm{d}\nu(y)$. -/
theorem HasDominatedLipschitzFDeriv.hasFDerivAt_integral {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β₀ : E) :
    HasFDerivAt (fun β ↦ ∫ y, h y β ∂ν) (∫ y, fderiv ℝ (h y) β₀ ∂ν) β₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) Filter.univ_mem
    (Eventually.of_forall fun β ↦ H.aestronglyMeasurable β)
    (H.integrable β₀)
    (H.aestronglyMeasurable_fderiv β₀)
    (H.ae_norm_fderiv_le.mono fun _ hy β _ ↦ hy β)
    H.integrable_bound
    (H.ae_differentiable.mono fun _ hy β _ ↦ (hy β).hasFDerivAt)

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$, then
$\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$ is Fréchet differentiable at every
$\beta_0 \in E$. -/
lemma HasDominatedLipschitzFDeriv.differentiableAt_integral {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β₀ : E) :
    DifferentiableAt ℝ (fun β ↦ ∫ y, h y β ∂ν) β₀ :=
  (H.hasFDerivAt_integral β₀).differentiableAt

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$, then
$\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$ is everywhere Fréchet differentiable on $E$. -/
theorem HasDominatedLipschitzFDeriv.differentiable_integral {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    Differentiable ℝ (fun β ↦ ∫ y, h y β ∂ν) :=
  fun β₀ ↦ H.differentiableAt_integral β₀

/-- **Leibniz Fréchet derivative interchange**: under
`ProbabilityTheory.HasDominatedLipschitzFDeriv`, the Fréchet derivative of
$\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$ at $\beta_0$ equals
$\int D_\beta h(y, \beta_0)\,\mathrm{d}\nu(y)$. -/
theorem HasDominatedLipschitzFDeriv.fderiv_integral {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β₀ : E) :
    fderiv ℝ (fun β ↦ ∫ y, h y β ∂ν) β₀ = ∫ y, fderiv ℝ (h y) β₀ ∂ν :=
  (H.hasFDerivAt_integral β₀).fderiv

/-- Evaluating the Fréchet derivative of $\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$ at
$\beta_0$ in direction $v \in E$ commutes with integration:
$D_\beta(\int h(y, \beta)\,\mathrm{d}\nu(y))(\beta_0)(v) =
\int D_\beta h(y, \beta_0)(v)\,\mathrm{d}\nu(y)$. -/
lemma HasDominatedLipschitzFDeriv.fderiv_integral_apply {ν : Measure 𝒴}
    {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β₀ v : E) :
    (fderiv ℝ (fun β ↦ ∫ y, h y β ∂ν) β₀) v = ∫ y, (fderiv ℝ (h y) β₀) v ∂ν := by
  rw [H.fderiv_integral β₀, ContinuousLinearMap.integral_apply (H.integrable_fderiv β₀) v]

/-- Operator-norm bound on the Fréchet derivative of the Bochner integral:
$\lVert D_\beta(\int h(y, \beta)\,\mathrm{d}\nu(y))(\beta_0)\rVert \le
\int L_0(y)\,\mathrm{d}\nu(y)$. -/
theorem HasDominatedLipschitzFDeriv.norm_fderiv_integral_le {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β₀ : E) :
    ‖fderiv ℝ (fun β ↦ ∫ y, h y β ∂ν) β₀‖ ≤ ∫ y, L₀ y ∂ν := by
  rw [H.fderiv_integral β₀]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (H.integrable_fderiv β₀).norm H.integrable_bound
      (H.ae_norm_fderiv_le.mono fun _ hy ↦ hy β₀))

/-- Global Lipschitz bound on the Fréchet derivative of the Bochner integral:
$\lVert D_\beta(\int h(y, \cdot)\,\mathrm{d}\nu)(\beta) -
D_\beta(\int h(y, \cdot)\,\mathrm{d}\nu)(\beta')\rVert \le
(\int L_1(y)\,\mathrm{d}\nu(y))\lVert\beta - \beta'\rVert$. -/
theorem HasDominatedLipschitzFDeriv.norm_fderiv_integral_sub_le {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β β' : E) :
    ‖fderiv ℝ (fun b ↦ ∫ y, h y b ∂ν) β - fderiv ℝ (fun b ↦ ∫ y, h y b ∂ν) β'‖ ≤
      (∫ y, L₁ y ∂ν) * ‖β - β'‖ := by
  rw [H.fderiv_integral β, H.fderiv_integral β',
    ← integral_sub (H.integrable_fderiv β) (H.integrable_fderiv β')]
  calc
    ‖∫ y, fderiv ℝ (h y) β - fderiv ℝ (h y) β' ∂ν‖
      ≤ ∫ y, ‖fderiv ℝ (h y) β - fderiv ℝ (h y) β'‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, L₁ y * ‖β - β'‖ ∂ν :=
        integral_mono_ae ((H.integrable_fderiv β).sub (H.integrable_fderiv β')).norm
          (H.integrable_lipBound.mul_const ‖β - β'‖)
          (H.ae_norm_fderiv_sub_le.mono fun _ hy ↦ hy β β')
    _ = (∫ y, L₁ y ∂ν) * ‖β - β'‖ := integral_mul_const _ _

private lemma continuous_of_norm_sub_le_mul {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] {g : α → β} {C : ℝ} (hg : ∀ x y, ‖g x - g y‖ ≤ C * ‖x - y‖) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hle : ‖g y - g x‖ ≤ M * ‖y - x‖ :=
    (hg y x).trans (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith))
      (norm_nonneg _))
  calc
    ‖g y - g x‖ ≤ M * ‖y - x‖ := hle
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hy hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Under `ProbabilityTheory.HasDominatedLipschitzFDeriv`, the Fréchet derivative map
$\beta \mapsto D_\beta(\int h(y, \cdot)\,\mathrm{d}\nu)(\beta)$ is continuous on $E$. -/
lemma HasDominatedLipschitzFDeriv.continuous_fderiv_integral {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    Continuous (fun β ↦ fderiv ℝ (fun b ↦ ∫ y, h y b ∂ν) β) :=
  continuous_of_norm_sub_le_mul H.norm_fderiv_integral_sub_le

/-- Global Lipschitz bound on the Bochner integral:
$\lVert(\int h(y, \beta)\,\mathrm{d}\nu(y)) - \int h(y, \beta')\,\mathrm{d}\nu(y)\rVert \le
(\int L_0(y)\,\mathrm{d}\nu(y))\lVert\beta - \beta'\rVert$. -/
theorem HasDominatedLipschitzFDeriv.norm_integral_sub_le {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β β' : E) :
    ‖(∫ y, h y β ∂ν) - ∫ y, h y β' ∂ν‖ ≤ (∫ y, L₀ y ∂ν) * ‖β - β'‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun b _ ↦ H.differentiableAt_integral b)
    (fun b _ ↦ H.norm_fderiv_integral_le b)
    (mem_univ β') (mem_univ β)

/-- Under `ProbabilityTheory.HasDominatedLipschitzFDeriv`, the parametric Bochner integral
$\beta \mapsto \int h(y, \beta)\,\mathrm{d}\nu(y)$ is continuous on $E$. -/
lemma HasDominatedLipschitzFDeriv.continuous_integral {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    Continuous (fun β ↦ ∫ y, h y β ∂ν) :=
  H.differentiable_integral.continuous

private lemma intervalIntegral_zero_one_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s * s) / 2) t t := fun t ↦ by
    have hdiv := ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2
    have hderiv_eq : (1 * t + t * 1) / 2 = t := by ring
    simpa only [hderiv_eq] using hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- **Sharp quadratic first-order Taylor remainder bound for parametric Bochner integrals**:
into a complete normed space $F$, if $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv`
under $\nu$ with majorants $(L_0, L_1)$, then for all $\beta, \beta_0 \in E$,
$\left\lVert \int h(y, \beta)\,\mathrm{d}\nu(y) - \int h(y, \beta_0)\,\mathrm{d}\nu(y)
  - D_\beta\!\left(\int h(y, \cdot)\,\mathrm{d}\nu(y)\right)(\beta_0)(\beta - \beta_0)\right\rVert
  \le \frac{1}{2}\left(\int L_1(y)\,\mathrm{d}\nu(y)\right)\lVert\beta - \beta_0\rVert^2.$ -/
theorem HasDominatedLipschitzFDeriv.norm_integral_taylor_sub_le [CompleteSpace F] {ν : Measure 𝒴}
    {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β β₀ : E) :
    ‖(∫ y, h y β ∂ν) - (∫ y, h y β₀ ∂ν) -
        (fderiv ℝ (fun b ↦ ∫ y, h y b ∂ν) β₀) (β - β₀)‖ ≤
      (1 / 2) * (∫ y, L₁ y ∂ν) * ‖β - β₀‖ ^ 2 := by
  let G : E → F := fun b ↦ ∫ y, h y b ∂ν
  let v : E := β - β₀
  have hG_fderiv : ∀ b, HasFDerivAt G (fderiv ℝ G b) b :=
    fun b ↦ (H.differentiableAt_integral b).hasFDerivAt
  let φ : ℝ → F := fun t ↦ G (β₀ + t • v) - t • (fderiv ℝ G β₀ v)
  let φ' : ℝ → F := fun t ↦ (fderiv ℝ G (β₀ + t • v) - fderiv ℝ G β₀) v
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ β₀ + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add β₀
    have hcomp : HasDerivAt (fun s : ℝ ↦ G (β₀ + s • v)) (fderiv ℝ G (β₀ + t • v) v) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) t (hG_fderiv (β₀ + t • v)) hpath
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G β₀ v) (fderiv ℝ G β₀ v) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (fderiv ℝ G β₀ v)
    simpa only [φ, φ', FunLike.coe_sub, Pi.sub_apply] using hcomp.fun_sub hlin
  have hφ'_cont : Continuous φ' := by
    have hdiff_cont : Continuous (fun t : ℝ ↦ fderiv ℝ G (β₀ + t • v) - fderiv ℝ G β₀) :=
      (H.continuous_fderiv_integral.comp
        (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
    exact hdiff_cont.clm_apply continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
      (hφ'_cont.intervalIntegrable 0 1)
  have hφ_diff : φ 1 - φ 0 = G β - G β₀ - fderiv ℝ G β₀ v := by
    simp only [φ, v, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]
    abel
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖φ' t‖ ≤ ((∫ y, L₁ y ∂ν) * ‖v‖ ^ 2) * t := fun t ht ↦ by
    calc
      ‖φ' t‖ ≤ ‖fderiv ℝ G (β₀ + t • v) - fderiv ℝ G β₀‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((∫ y, L₁ y ∂ν) * ‖(β₀ + t • v) - β₀‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (H.norm_fderiv_integral_sub_le _ _) (norm_nonneg v)
      _ = ((∫ y, L₁ y ∂ν) * ‖v‖ ^ 2) * t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        ring
  have hint_le : ‖∫ t in (0 : ℝ)..1, φ' t‖ ≤ ∫ t in (0 : ℝ)..1, ((∫ y, L₁ y ∂ν) * ‖v‖ ^ 2) * t :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hbound)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  have hint_eval : ∫ t in (0 : ℝ)..1, ((∫ y, L₁ y ∂ν) * ‖v‖ ^ 2) * t =
      (1 / 2) * (∫ y, L₁ y ∂ν) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_zero_one_id]
    ring
  rw [hftc, hφ_diff, hint_eval] at hint_le
  exact hint_le

end ProbabilityTheory

end MeasureParametricFDeriv

section KernelParametricFDeriv

open MeasureTheory

namespace ProbabilityTheory

namespace Kernel

variable {𝒳 𝒴 E F : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the slice $f(x, \cdot, \cdot)$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv`
under $\kappa(x)$, then $y \mapsto D_\beta(f(x, y, \cdot))(\beta)$ is Bochner integrable under
$\kappa(x)$ for every $\beta \in E$. -/
lemma integrable_fderiv_of_hasDominatedLipschitzFDeriv {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β : E) :
    Integrable (fun y ↦ fderiv ℝ (f x y) β) (κ x) :=
  H.integrable_fderiv β

/-- **Kernel-level Leibniz Fréchet differentiation**: if $f(x, \cdot, \cdot)$ satisfies
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\kappa(x)$ with majorants
$(L_0(x, \cdot), L_1(x, \cdot))$, then `κ.parametricExpectation f x` has Fréchet derivative
`κ.parametricExpectation (fun x' y b ↦ fderiv ℝ (f x' y) b) x β₀` at $\beta_0 \in E$. -/
theorem hasFDerivAt_parametricExpectation {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β₀ : E) :
    HasFDerivAt (κ.parametricExpectation f x)
      (κ.parametricExpectation (fun x' y b ↦ fderiv ℝ (f x' y) b) x β₀) β₀ := by
  simpa only [parametricExpectation_def, parametricExpectation_apply] using
    H.hasFDerivAt_integral β₀

/-- Pointwise Fréchet differentiability at $\beta_0$ of `κ.parametricExpectation f x` under slice
`ProbabilityTheory.HasDominatedLipschitzFDeriv`. -/
lemma differentiableAt_parametricExpectation {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β₀ : E) :
    DifferentiableAt ℝ (κ.parametricExpectation f x) β₀ :=
  (hasFDerivAt_parametricExpectation H β₀).differentiableAt

/-- Global Fréchet differentiability on $E$ of `κ.parametricExpectation f x` under slice
`ProbabilityTheory.HasDominatedLipschitzFDeriv`. -/
theorem differentiable_parametricExpectation {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)) :
    Differentiable ℝ (κ.parametricExpectation f x) :=
  fun β₀ ↦ differentiableAt_parametricExpectation H β₀

/-- **Kernel-level Fréchet derivative interchange**: under slice
`ProbabilityTheory.HasDominatedLipschitzFDeriv`, the Fréchet derivative of
`κ.parametricExpectation f x` at $\beta_0$ equals the parametric kernel expectation of the slice
Fréchet derivatives. -/
theorem fderiv_parametricExpectation {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β₀ : E) :
    fderiv ℝ (κ.parametricExpectation f x) β₀ =
      κ.parametricExpectation (fun x' y b ↦ fderiv ℝ (f x' y) b) x β₀ :=
  (hasFDerivAt_parametricExpectation H β₀).fderiv

/-- Applying `fderiv ℝ (κ.parametricExpectation f x) β₀` to a direction $v \in E$ commutes with
`ProbabilityTheory.Kernel.parametricExpectation`. -/
lemma fderiv_parametricExpectation_apply {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β₀ v : E) :
    (fderiv ℝ (κ.parametricExpectation f x) β₀) v =
      κ.parametricExpectation (fun x' y b ↦ (fderiv ℝ (f x' y) b) v) x β₀ := by
  simpa only [parametricExpectation_def, parametricExpectation_apply] using
    H.fderiv_integral_apply β₀ v

/-- Pointwise operator-norm bound on `fderiv ℝ (κ.parametricExpectation f x) β₀`:
$\lVert D_\beta F_\kappa(x, \beta_0)\rVert \le \int L_0(x, y)\,\mathrm{d}(\kappa(x))(y)$. -/
theorem norm_fderiv_parametricExpectation_le {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β₀ : E) :
    ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖ ≤ ∫ y, L₀ x y ∂(κ x) := by
  simpa only [parametricExpectation_def] using H.norm_fderiv_integral_le β₀

/-- Pointwise Lipschitz bound on $\beta \mapsto D_\beta F_\kappa(x, \beta)$:
$\lVert D_\beta F_\kappa(x, \beta) - D_\beta F_\kappa(x, \beta')\rVert \le
(\int L_1(x, y)\,\mathrm{d}(\kappa(x))(y))\lVert\beta - \beta'\rVert$. -/
theorem norm_fderiv_parametricExpectation_sub_le {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β β' : E) :
    ‖fderiv ℝ (κ.parametricExpectation f x) β - fderiv ℝ (κ.parametricExpectation f x) β'‖ ≤
      (∫ y, L₁ x y ∂(κ x)) * ‖β - β'‖ := by
  simpa only [parametricExpectation_def] using H.norm_fderiv_integral_sub_le β β'

/-- Continuity of $\beta \mapsto D_\beta F_\kappa(x, \beta)$ under slice
`ProbabilityTheory.HasDominatedLipschitzFDeriv`. -/
lemma continuous_fderiv_parametricExpectation {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)) :
    Continuous (fun β ↦ fderiv ℝ (κ.parametricExpectation f x) β) := by
  simpa only [parametricExpectation_def] using H.continuous_fderiv_integral

/-- Pointwise Lipschitz bound on $\beta \mapsto F_\kappa(x, \beta)$:
$\lVert F_\kappa(x, \beta) - F_\kappa(x, \beta')\rVert \le
(\int L_0(x, y)\,\mathrm{d}(\kappa(x))(y))\lVert\beta - \beta'\rVert$. -/
theorem norm_parametricExpectation_sub_le {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (β β' : E) :
    ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β'‖ ≤
      (∫ y, L₀ x y ∂(κ x)) * ‖β - β'‖ := by
  simpa only [parametricExpectation_apply] using H.norm_integral_sub_le β β'

/-- Continuity of $\beta \mapsto F_\kappa(x, \beta)$ under slice
`ProbabilityTheory.HasDominatedLipschitzFDeriv`. -/
lemma continuous_parametricExpectation {κ : Kernel 𝒳 𝒴} {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳} (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)) :
    Continuous (κ.parametricExpectation f x) :=
  (differentiable_parametricExpectation H).continuous

/-- **Kernel-level sharp quadratic Taylor remainder bound**: into a complete normed space $F$, if
$f(x, \cdot, \cdot)$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\kappa(x)$
with majorants $(L_0(x, \cdot), L_1(x, \cdot))$, then for all $\beta, \beta_0 \in E$,
$\left\lVert F_\kappa(x, \beta) - F_\kappa(x, \beta_0)
  - D_\beta F_\kappa(x, \beta_0)(\beta - \beta_0)\right\rVert
  \le \frac{1}{2}\left(\int L_1(x, y)\,\mathrm{d}(\kappa(x))(y)\right)
  \lVert\beta - \beta_0\rVert^2.$ -/
theorem norm_parametricExpectation_taylor_sub_le [CompleteSpace F] {κ : Kernel 𝒳 𝒴}
    {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {x : 𝒳}
    (H : HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)) (β β₀ : E) :
    ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖ ≤
      (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2 := by
  simpa only [parametricExpectation_def, parametricExpectation_apply] using
    H.norm_integral_taylor_sub_le β β₀

end Kernel

end ProbabilityTheory

end KernelParametricFDeriv

section CompProdParametricFDeriv

open MeasureTheory

namespace ProbabilityTheory

namespace Kernel

variable {𝒳 𝒴 E F : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma integrable_integral_of_compProd_ae_nonneg {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {L : 𝒳 → 𝒴 → ℝ}
    (hL_nonneg : ∀ᵐ x ∂μ, 0 ≤ᵐ[κ x] L x)
    (hL_int : Integrable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, L x y ∂(κ x)) μ := by
  have hnorm := ((Measure.integrable_compProd_iff hL_int.aestronglyMeasurable).mp hL_int).2
  refine hnorm.congr ?_
  filter_upwards [hL_nonneg] with x hx
  exact integral_congr_ae (hx.mono fun _ hy ↦ Real.norm_of_nonneg hy)

private lemma integrable_integral_bound_of_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, L₀ x y ∂(κ x)) μ :=
  integrable_integral_of_compProd_ae_nonneg κ (hH.mono fun _ hx ↦ hx.ae_nonneg_bound) hL₀

private lemma integrable_integral_lipBound_mul_norm_of_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) (β β' : E) :
    Integrable (fun x ↦ (∫ y, L₁ x y ∂(κ x)) * ‖β - β'‖) μ := by
  have hmul : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2 * ‖β - β'‖) (μ ⊗ₘ κ) :=
    hL₁.mul_const ‖β - β'‖
  have hint := integrable_integral_of_compProd_ae_nonneg κ
    (hH.mono fun _ hx ↦ hx.ae_nonneg_lipBound_mul_norm β β') hmul
  exact hint.congr (ae_of_all _ fun x ↦ integral_mul_const ‖β - β'‖ (L₁ x))

/-- For an $s$-finite measure $\mu$ and an $s$-finite transition kernel $\kappa$, if
`HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds for $\mu$-almost every $x$ and
$(x, y) \mapsto D_\beta(f(x, y, \cdot))(\beta_0)$ is almost everywhere strongly measurable under
$\mu \otimes_{\mathrm{m}} \kappa$, then $x \mapsto D_\beta(F_\kappa(x, \cdot))(\beta_0)$ is
$\mu$-almost everywhere strongly measurable. -/
lemma aestronglyMeasurable_fderiv_parametricExpectation {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf'_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ)) :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ (κ.parametricExpectation f x) β₀) μ := by
  refine (aestronglyMeasurable_parametricExpectation (E := E) κ
    (f := fun x' y b ↦ fderiv ℝ (f x' y) b) (β := β₀) hf'_meas).congr ?_
  filter_upwards [hH] with x hx
  exact (fderiv_parametricExpectation hx β₀).symm

/-- If `HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds $\mu$-almost everywhere,
$(x, y) \mapsto D_\beta(f(x, y, \cdot))(\beta_0)$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-almost
everywhere strongly measurable, and $L_0$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-integrable, then
$x \mapsto D_\beta(F_\kappa(x, \cdot))(\beta_0)$ is Bochner integrable under $\mu$. -/
lemma integrable_fderiv_parametricExpectation {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf'_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ fderiv ℝ (κ.parametricExpectation f x) β₀) μ := by
  refine (integrable_integral_bound_of_compProd κ hH hL₀).mono'
    (aestronglyMeasurable_fderiv_parametricExpectation κ hH hf'_meas) ?_
  filter_upwards [hH] with x hx
  exact norm_fderiv_parametricExpectation_le hx β₀

/-- **Composition-product Fréchet derivative disintegration**: if
`HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds $\mu$-almost everywhere,
$(x, y) \mapsto D_\beta(f(x, y, \cdot))(\beta_0)$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-almost
everywhere strongly measurable, and $L_0$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-integrable, then
$\int D_\beta F_\kappa(x, \beta_0)\,\mathrm{d}\mu(x) =
\int D_\beta(f(x, y, \cdot))(\beta_0)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
theorem integral_fderiv_parametricExpectation_eq_integral_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf'_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, fderiv ℝ (κ.parametricExpectation f x) β₀ ∂μ =
      ∫ z, fderiv ℝ (f z.1 z.2) β₀ ∂(μ ⊗ₘ κ) := by
  have hf'_int : Integrable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hf'_meas]
    refine ⟨hH.mono fun _ hx ↦ hx.integrable_fderiv β₀, ?_⟩
    refine (integrable_integral_bound_of_compProd κ hH hL₀).mono'
      hf'_meas.norm.integral_kernel_compProd ?_
    filter_upwards [hH] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_mono_ae (hx.integrable_fderiv β₀).norm hx.integrable_bound
      (hx.ae_norm_fderiv_le.mono fun _ hy ↦ hy β₀)
  calc
    ∫ x, fderiv ℝ (κ.parametricExpectation f x) β₀ ∂μ
      = ∫ x, κ.parametricExpectation (fun x' y b ↦ fderiv ℝ (f x' y) b) x β₀ ∂μ :=
        integral_congr_ae (hH.mono fun _ hx ↦ fderiv_parametricExpectation hx β₀)
    _ = ∫ z, fderiv ℝ (f z.1 z.2) β₀ ∂(μ ⊗ₘ κ) :=
        integral_parametricExpectation_eq_integral_compProd κ hf'_int

/-- Integrability of $x \mapsto \lVert D_\beta F_\kappa(x, \beta_0)\rVert$ under $\mu$ when it is
$\mu$-almost everywhere strongly measurable and $L_0$ is
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrable. -/
lemma integrable_norm_fderiv_parametricExpectation {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hmeas : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖) μ)
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖) μ := by
  refine (integrable_integral_bound_of_compProd κ hH hL₀).mono' hmeas ?_
  filter_upwards [hH] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_fderiv_parametricExpectation_le hx β₀

/-- **Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ Fréchet-derivative norm bound** (assuming
$\mu$-almost everywhere strong measurability of the norm on the left-hand side): for any $s$-finite
measure $\mu$ and $s$-finite transition kernel $\kappa$, if
`HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds $\mu$-almost everywhere and $L_0$ is
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrable, then
$\int \lVert D_\beta F_\kappa(x, \beta_0)\rVert\,\mathrm{d}\mu(x) \le
\int L_0(x, y)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
theorem integral_norm_fderiv_parametricExpectation_le_of_measurable
    {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hmeas : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖) μ)
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖ ∂μ ≤ ∫ z, L₀ z.1 z.2 ∂(μ ⊗ₘ κ) :=
  (integral_mono_ae (integrable_norm_fderiv_parametricExpectation κ hH hmeas hL₀)
    (integrable_integral_bound_of_compProd κ hH hL₀)
    (hH.mono fun _ hx ↦ norm_fderiv_parametricExpectation_le hx β₀)).trans_eq
    (Measure.integral_compProd hL₀).symm

/-- **Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ Fréchet-derivative norm bound for Markov
kernels** (unconditional in the measurability of the left-hand side, handling the non-integrable
Bochner fallback via $0 \le \int L_0\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)$): for any
$s$-finite measure $\mu$ and Markov kernel $\kappa$, if
`HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds $\mu$-almost everywhere and $L_0$ is
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrable, then
$\int \lVert D_\beta F_\kappa(x, \beta_0)\rVert\,\mathrm{d}\mu(x) \le
\int L_0(x, y)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
theorem integral_norm_fderiv_parametricExpectation_le {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖ ∂μ ≤ ∫ z, L₀ z.1 z.2 ∂(μ ⊗ₘ κ) := by
  by_cases hint : Integrable (fun x ↦ ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖) μ
  · exact integral_norm_fderiv_parametricExpectation_le_of_measurable κ hH
      hint.aestronglyMeasurable hL₀
  · rw [integral_undef hint, Measure.integral_compProd hL₀]
    exact integral_nonneg_of_ae (hH.mono fun _ hx ↦ hx.integral_bound_nonneg)

/-- **Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ Fréchet-derivative norm bound** from joint
$(\mu \otimes_{\mathrm{m}} \kappa)$-measurability of
$(x, y) \mapsto D_\beta(f(x, y, \cdot))(\beta_0)$: both integrability of the left-hand side and
the composition-product bound follow automatically. -/
theorem integral_norm_fderiv_parametricExpectation_le_of_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf'_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖fderiv ℝ (κ.parametricExpectation f x) β₀‖ ∂μ ≤ ∫ z, L₀ z.1 z.2 ∂(μ ⊗ₘ κ) :=
  integral_norm_fderiv_parametricExpectation_le_of_measurable κ hH
    (aestronglyMeasurable_fderiv_parametricExpectation κ hH hf'_meas).norm hL₀

/-- Integrability of $x \mapsto \lVert D_\beta F_\kappa(x, \beta) -
D_\beta F_\kappa(x, \beta')\rVert$ under $\mu$ from joint derivative measurability at
$\beta, \beta'$ and $(\mu \otimes_{\mathrm{m}} \kappa)$-integrability of $L_1$. -/
lemma integrable_norm_fderiv_parametricExpectation_sub {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β' : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf'_β : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β) (μ ⊗ₘ κ))
    (hf'_β' : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β') (μ ⊗ₘ κ))
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable
      (fun x ↦ ‖fderiv ℝ (κ.parametricExpectation f x) β -
        fderiv ℝ (κ.parametricExpectation f x) β'‖) μ := by
  have hmeas := ((aestronglyMeasurable_fderiv_parametricExpectation κ hH hf'_β).sub
    (aestronglyMeasurable_fderiv_parametricExpectation κ hH hf'_β')).norm
  refine (integrable_integral_lipBound_mul_norm_of_compProd κ hH hL₁ β β').mono' hmeas ?_
  filter_upwards [hH] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_fderiv_parametricExpectation_sub_le hx β β'

/-- Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ Lipschitz bound on the Fréchet derivative of
`κ.parametricExpectation f`:
$\int \lVert D_\beta F_\kappa(x, \beta) - D_\beta F_\kappa(x, \beta')\rVert\,\mathrm{d}\mu(x) \le
(\int L_1(x, y)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y))\lVert\beta - \beta'\rVert$. -/
theorem integral_norm_fderiv_parametricExpectation_sub_le {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β' : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖fderiv ℝ (κ.parametricExpectation f x) β -
        fderiv ℝ (κ.parametricExpectation f x) β'‖ ∂μ ≤
      (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β'‖ := by
  have hrhs_eq : ∫ x, (∫ y, L₁ x y ∂(κ x)) * ‖β - β'‖ ∂μ =
      (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β'‖ := by
    rw [integral_mul_const, Measure.integral_compProd hL₁]
  by_cases hint : Integrable (fun x ↦ ‖fderiv ℝ (κ.parametricExpectation f x) β -
      fderiv ℝ (κ.parametricExpectation f x) β'‖) μ
  · exact (integral_mono_ae hint
      (integrable_integral_lipBound_mul_norm_of_compProd κ hH hL₁ β β')
      (hH.mono fun _ hx ↦ norm_fderiv_parametricExpectation_sub_le hx β β')).trans_eq hrhs_eq
  · rw [integral_undef hint, ← hrhs_eq]
    exact integral_nonneg_of_ae (hH.mono fun _ hx ↦ hx.integral_lipBound_mul_norm_nonneg β β')

/-- Integrability of $x \mapsto \lVert F_\kappa(x, \beta) - F_\kappa(x, \beta')\rVert$ under $\mu$
from joint measurability of $f(\cdot, \cdot, \beta)$ and $f(\cdot, \cdot, \beta')$ and
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrability of $L_0$. -/
lemma integrable_norm_parametricExpectation_sub {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β' : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf_β : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf_β' : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β') (μ ⊗ₘ κ))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β'‖) μ := by
  have hmeas := ((aestronglyMeasurable_parametricExpectation κ hf_β).sub
    (aestronglyMeasurable_parametricExpectation κ hf_β')).norm
  refine ((integrable_integral_bound_of_compProd κ hH hL₀).mul_const ‖β - β'‖).mono' hmeas ?_
  filter_upwards [hH] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_parametricExpectation_sub_le hx β β'

/-- Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ Lipschitz increment bound on
`κ.parametricExpectation f`:
$\int \lVert F_\kappa(x, \beta) - F_\kappa(x, \beta')\rVert\,\mathrm{d}\mu(x) \le
(\int L_0(x, y)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y))\lVert\beta - \beta'\rVert$. -/
theorem integral_norm_parametricExpectation_sub_le {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β' : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₀ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β'‖ ∂μ ≤
      (∫ z, L₀ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β'‖ := by
  have hrhs_int : Integrable (fun x ↦ (∫ y, L₀ x y ∂(κ x)) * ‖β - β'‖) μ :=
    (integrable_integral_bound_of_compProd κ hH hL₀).mul_const ‖β - β'‖
  have hrhs_eq : ∫ x, (∫ y, L₀ x y ∂(κ x)) * ‖β - β'‖ ∂μ =
      (∫ z, L₀ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β'‖ := by
    rw [integral_mul_const, Measure.integral_compProd hL₀]
  by_cases hint : Integrable
      (fun x ↦ ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β'‖) μ
  · exact (integral_mono_ae hint hrhs_int
      (hH.mono fun _ hx ↦ norm_parametricExpectation_sub_le hx β β')).trans_eq hrhs_eq
  · rw [integral_undef hint, ← hrhs_eq]
    exact integral_nonneg_of_ae
      (hH.mono fun _ hx ↦ mul_nonneg hx.integral_bound_nonneg (norm_nonneg _))

/-- Almost everywhere strong measurability under $\mu$ of the first-order Taylor remainder
$x \mapsto F_\kappa(x, \beta) - F_\kappa(x, \beta_0) -
D_\beta F_\kappa(x, \beta_0)(\beta - \beta_0)$ from $(\mu \otimes_{\mathrm{m}} \kappa)$-almost
everywhere strong measurability of $f$ at $\beta, \beta_0$ and of $D_\beta f$ at $\beta_0$. -/
lemma aestronglyMeasurable_parametricExpectation_taylor_sub {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf_β : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf_β₀ : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β₀) (μ ⊗ₘ κ))
    (hf'_β₀ : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ)) :
    AEStronglyMeasurable
      (fun x ↦ κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)) μ := by
  have hlin : AEStronglyMeasurable
      (fun x ↦ (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)) μ :=
    (ContinuousLinearMap.apply ℝ F (β - β₀)).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_parametricExpectation κ hH hf'_β₀)
  exact ((aestronglyMeasurable_parametricExpectation κ hf_β).sub
    (aestronglyMeasurable_parametricExpectation κ hf_β₀)).sub hlin

private lemma integrable_taylor_majorant_of_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) (β β₀ : E) :
    Integrable (fun x ↦ (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2) μ := by
  have h1 := ((integrable_integral_lipBound_mul_norm_of_compProd κ hH hL₁ β β₀).mul_const
    ‖β - β₀‖).const_mul (1 / 2)
  exact h1.congr (ae_of_all _ fun x ↦ by dsimp only; ring)

/-- Integrability under $\mu$ of the norm of the kernel-level first-order Taylor remainder when it
is $\mu$-almost everywhere strongly measurable and $L_1$ is
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrable. -/
lemma integrable_norm_parametricExpectation_taylor_sub [CompleteSpace F] {μ : Measure 𝒳}
    [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hmeas : AEStronglyMeasurable
      (fun x ↦ ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖) μ)
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable
      (fun x ↦ ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖) μ := by
  refine (integrable_taylor_majorant_of_compProd κ hH hL₁ β β₀).mono' hmeas ?_
  filter_upwards [hH] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_parametricExpectation_taylor_sub_le hx β β₀

/-- **Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ quadratic Taylor remainder bound** (under
$\mu$-almost everywhere strong measurability of the left-hand side): into a complete normed space
$F$, for any $s$-finite measure $\mu$ and $s$-finite transition kernel $\kappa$, if
`HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds $\mu$-almost everywhere and $L_1$ is
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrable, then
$\int \left\lVert F_\kappa(x, \beta) - F_\kappa(x, \beta_0)
  - D_\beta F_\kappa(x, \beta_0)(\beta - \beta_0)\right\rVert\,\mathrm{d}\mu(x)
  \le \frac{1}{2}\left(\int L_1(x, y)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)\right)
  \lVert\beta - \beta_0\rVert^2.$ -/
theorem integral_norm_parametricExpectation_taylor_sub_le_of_measurable [CompleteSpace F]
    {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hmeas : AEStronglyMeasurable
      (fun x ↦ ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖) μ)
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖ ∂μ ≤
      (1 / 2) * (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β₀‖ ^ 2 := by
  have hrhs_eq : ∫ x, (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2 ∂μ =
      (1 / 2) * (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β₀‖ ^ 2 := by
    have hcongr : (fun x ↦ (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2) =
        fun x ↦ ((1 / 2) * ‖β - β₀‖ ^ 2) * ∫ y, L₁ x y ∂(κ x) := by ext x; ring
    rw [hcongr, integral_const_mul, Measure.integral_compProd hL₁]
    ring
  exact (integral_mono_ae (integrable_norm_parametricExpectation_taylor_sub κ hH hmeas hL₁)
    (integrable_taylor_majorant_of_compProd κ hH hL₁ β β₀)
    (hH.mono fun _ hx ↦ norm_parametricExpectation_taylor_sub_le hx β β₀)).trans_eq hrhs_eq

/-- **Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ quadratic Taylor remainder bound for Markov
kernels** (unconditional in the measurability of the left-hand side): into a complete normed space
$F$, for any $s$-finite measure $\mu$ and Markov kernel $\kappa$, if
`HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x)` holds $\mu$-almost everywhere and $L_1$ is
$(\mu \otimes_{\mathrm{m}} \kappa)$-integrable, then
$\int \left\lVert F_\kappa(x, \beta) - F_\kappa(x, \beta_0)
  - D_\beta F_\kappa(x, \beta_0)(\beta - \beta_0)\right\rVert\,\mathrm{d}\mu(x)
  \le \frac{1}{2}\left(\int L_1(x, y)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)\right)
  \lVert\beta - \beta_0\rVert^2.$ -/
theorem integral_norm_parametricExpectation_taylor_sub_le [CompleteSpace F] {μ : Measure 𝒳}
    [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖ ∂μ ≤
      (1 / 2) * (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β₀‖ ^ 2 := by
  by_cases hint : Integrable
      (fun x ↦ ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖) μ
  · exact integral_norm_parametricExpectation_taylor_sub_le_of_measurable κ hH
      hint.aestronglyMeasurable hL₁
  · rw [integral_undef hint]
    have hrhs_eq : ∫ x, (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2 ∂μ =
        (1 / 2) * (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β₀‖ ^ 2 := by
      have hcongr : (fun x ↦ (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2) =
          fun x ↦ ((1 / 2) * ‖β - β₀‖ ^ 2) * ∫ y, L₁ x y ∂(κ x) := by ext x; ring
      rw [hcongr, integral_const_mul, Measure.integral_compProd hL₁]
      ring
    rw [← hrhs_eq]
    refine integral_nonneg_of_ae (hH.mono fun x hx ↦ ?_)
    dsimp only [Pi.zero_apply]
    have h1 := hx.integral_lipBound_mul_norm_nonneg β β₀
    have h2 : 0 ≤ ((∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖) * ‖β - β₀‖ :=
      mul_nonneg h1 (norm_nonneg _)
    linarith [show (1 / 2) * (∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖ ^ 2 =
      (1 / 2) * (((∫ y, L₁ x y ∂(κ x)) * ‖β - β₀‖) * ‖β - β₀‖) by ring]

/-- **Integrated $(\mu \otimes_{\mathrm{m}} \kappa)$ quadratic Taylor remainder bound** from joint
$(\mu \otimes_{\mathrm{m}} \kappa)$-measurability of $f(\cdot, \cdot, \beta)$,
$f(\cdot, \cdot, \beta_0)$, and $D_\beta(f(\cdot, \cdot, \cdot))(\beta_0)$. -/
theorem integral_norm_parametricExpectation_taylor_sub_le_of_compProd [CompleteSpace F]
    {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F}
    {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β β₀ : E}
    (hH : ∀ᵐ x ∂μ, HasDominatedLipschitzFDeriv (κ x) (f x) (L₀ x) (L₁ x))
    (hf_β : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf_β₀ : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β₀) (μ ⊗ₘ κ))
    (hf'_β₀ : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β₀) (μ ⊗ₘ κ))
    (hL₁ : Integrable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β - κ.parametricExpectation f x β₀ -
        (fderiv ℝ (κ.parametricExpectation f x) β₀) (β - β₀)‖ ∂μ ≤
      (1 / 2) * (∫ z, L₁ z.1 z.2 ∂(μ ⊗ₘ κ)) * ‖β - β₀‖ ^ 2 :=
  integral_norm_parametricExpectation_taylor_sub_le_of_measurable κ hH
    (aestronglyMeasurable_parametricExpectation_taylor_sub κ hH hf_β hf_β₀ hf'_β₀).norm hL₁

end Kernel

end ProbabilityTheory

end CompProdParametricFDeriv
