module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Markov and Bistochastic Transition Density Operators

This module develops Markov and bistochastic transition density operators on general measure spaces
`(α, μ)`, inducing genuine `ProbabilityTheory.Kernel` Markov transition kernels via
`MeasureTheory.Measure.withDensity`, and proving Fubini–Tonelli $L^1(\mu)$ mass conservation, weak
observable duality, pointwise $L^\infty$ contraction, Schur / double Cauchy–Schwarz $L^2(\mu)$
contraction, and separation witnesses on $(\mathbb{R}, \mathrm{Leb})$.

## Main declarations

- `ProbabilityTheory.IsMarkovTransitionDensity`, `ProbabilityTheory.IsBistochasticDensity`,
  `ProbabilityTheory.markovDensityOp`: Markov and bistochastic transition density predicates and
  the associated integral operator $(\mathcal{T}_{\mu, K} f)(v) = \int K(v, w) f(w)\,d\mu(w)$ on a
  measure space `(α, μ)`.
- `ProbabilityTheory.IsMarkovTransitionDensity.toKernel`,
  `ProbabilityTheory.IsMarkovTransitionDensity.isMarkovKernel_toKernel`: Markov transition kernel
  `(Kernel.const α μ).withDensity (fun w v ↦ ENNReal.ofReal (K v w))` induced by a Markov
  transition density.
- `ProbabilityTheory.IsMarkovTransitionDensity.integrable_markovDensityOp`,
  `ProbabilityTheory.IsMarkovTransitionDensity.integral_markovDensityOp`,
  `ProbabilityTheory.IsMarkovTransitionDensity.integral_mul_markovDensityOp`,
  `ProbabilityTheory.IsBistochasticDensity.abs_markovDensityOp_le`,
  `ProbabilityTheory.IsBistochasticDensity.abs_integral_mul_mul_le`,
  `ProbabilityTheory.IsBistochasticDensity.integral_mul_self_le`: Fubini–Tonelli $L^1$ mass
  conservation, weak observable duality, pointwise $L^\infty$ contraction, and double
  Cauchy–Schwarz $L^2(\mu)$ bilinear contraction.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

section MarkovDensityDefinitions

variable {α : Type*} [MeasurableSpace α]

/-- A function $K : \alpha \to \alpha \to \mathbb{R}$ is a Markov transition density with respect
to $\mu$ if $(v, w) \mapsto K(v, w)$ is product-measurable on $\alpha \times \alpha$, $K(v, w) \ge
0$ everywhere, and each outgoing fiber $v \mapsto K(v, w)$ is $\mu$-integrable with integral $1$. -/
def IsMarkovTransitionDensity (μ : Measure α) (K : α → α → ℝ) : Prop :=
  Measurable (Function.uncurry K) ∧ (∀ v w, 0 ≤ K v w) ∧
    (∀ w, Integrable (fun v ↦ K v w) μ) ∧ ∀ w, ∫ v, K v w ∂μ = 1

/-- Definitional unfolding of `ProbabilityTheory.IsMarkovTransitionDensity`. -/
lemma isMarkovTransitionDensity_def (μ : Measure α) (K : α → α → ℝ) :
    IsMarkovTransitionDensity μ K = (Measurable (Function.uncurry K) ∧ (∀ v w, 0 ≤ K v w) ∧
      (∀ w, Integrable (fun v ↦ K v w) μ) ∧ ∀ w, ∫ v, K v w ∂μ = 1) := rfl

/-- Unfolding characterization of `ProbabilityTheory.IsMarkovTransitionDensity`. -/
@[simp, grind =]
lemma isMarkovTransitionDensity_iff {μ : Measure α} {K : α → α → ℝ} :
    IsMarkovTransitionDensity μ K ↔ Measurable (Function.uncurry K) ∧ (∀ v w, 0 ≤ K v w) ∧
      (∀ w, Integrable (fun v ↦ K v w) μ) ∧ ∀ w, ∫ v, K v w ∂μ = 1 := Iff.rfl

/-- Product measurability of `Function.uncurry K` from `IsMarkovTransitionDensity`. -/
lemma IsMarkovTransitionDensity.measurable_uncurry {μ : Measure α} {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) : Measurable (Function.uncurry K) := hK.1

/-- Pointwise nonnegativity $0 \le K(v, w)$ from `IsMarkovTransitionDensity`. -/
lemma IsMarkovTransitionDensity.nonneg {μ : Measure α} {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) (v w : α) : 0 ≤ K v w := hK.2.1 v w

/-- Outgoing fiber integrability $K(\cdot, w) \in L^1(\mu)$ from `IsMarkovTransitionDensity`. -/
lemma IsMarkovTransitionDensity.integrable_fst {μ : Measure α} {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) (w : α) : Integrable (fun v ↦ K v w) μ := hK.2.2.1 w

/-- Outgoing unit mass $\int K(v, w)\,d\mu(v) = 1$ from `IsMarkovTransitionDensity`. -/
lemma IsMarkovTransitionDensity.integral_fst {μ : Measure α} {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) (w : α) : ∫ v, K v w ∂μ = 1 := hK.2.2.2 w

/-- The transition kernel from $\alpha$ to $\alpha$ induced by weighting $\mu$ with the outgoing
fiber density $v \mapsto K(v, w)$. -/
noncomputable def IsMarkovTransitionDensity.toKernel (μ : Measure α) [SFinite μ]
    (K : α → α → ℝ) : Kernel α α :=
  (Kernel.const α μ).withDensity (fun w v ↦ ENNReal.ofReal (K v w))

/-- Definitional unfolding of `ProbabilityTheory.IsMarkovTransitionDensity.toKernel`. -/
lemma IsMarkovTransitionDensity.toKernel_def (μ : Measure α) [SFinite μ] (K : α → α → ℝ) :
    IsMarkovTransitionDensity.toKernel μ K =
      (Kernel.const α μ).withDensity (fun w v ↦ ENNReal.ofReal (K v w)) := rfl

/-- For any product-measurable $K : \alpha \to \alpha \to \mathbb{R}$ on an `SFinite` measure
space, `toKernel μ K` evaluates at $w$ to
$\mu.\mathrm{withDensity}\,(v \mapsto \mathrm{ENNReal.ofReal}\,(K(v, w)))$. -/
@[simp, grind =]
theorem IsMarkovTransitionDensity.toKernel_apply_of_measurable {μ : Measure α} [SFinite μ]
    {K : α → α → ℝ} (hK : Measurable (Function.uncurry K)) (w : α) :
    IsMarkovTransitionDensity.toKernel μ K w =
      μ.withDensity (fun v ↦ ENNReal.ofReal (K v w)) := by
  have hm : Measurable (Function.uncurry fun w v ↦ ENNReal.ofReal (K v w)) :=
    (hK.comp measurable_swap).ennreal_ofReal
  rw [IsMarkovTransitionDensity.toKernel, Kernel.withDensity_apply _ hm w, Kernel.const_apply]

/-- Under `ProbabilityTheory.IsMarkovTransitionDensity`, `toKernel μ K` evaluates at $w$ to
$\mu.\mathrm{withDensity}\,(v \mapsto \mathrm{ENNReal.ofReal}\,(K(v, w)))$. -/
@[grind =]
theorem IsMarkovTransitionDensity.toKernel_apply {μ : Measure α} [SFinite μ] {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) (w : α) :
    IsMarkovTransitionDensity.toKernel μ K w =
      μ.withDensity (fun v ↦ ENNReal.ofReal (K v w)) :=
  IsMarkovTransitionDensity.toKernel_apply_of_measurable hK.measurable_uncurry w

/-- Every Markov transition density on an `SFinite` measure space induces a genuine Markov
transition kernel (`ProbabilityTheory.IsMarkovKernel`). -/
theorem IsMarkovTransitionDensity.isMarkovKernel_toKernel {μ : Measure α} [SFinite μ]
    {K : α → α → ℝ} (hK : IsMarkovTransitionDensity μ K) :
    IsMarkovKernel (IsMarkovTransitionDensity.toKernel μ K) := by
  refine ⟨fun w ↦ ⟨?_⟩⟩
  rw [hK.toKernel_apply w, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hK.integrable_fst w)
      (ae_of_all _ fun v ↦ hK.nonneg v w),
    hK.integral_fst w, ENNReal.ofReal_one]

/-- A function $K : \alpha \to \alpha \to \mathbb{R}$ is a bistochastic transition density with
respect to $\mu$ if $K$ is a Markov transition density and each incoming fiber $w \mapsto K(v, w)$
is $\mu$-integrable with integral $1$. -/
def IsBistochasticDensity (μ : Measure α) (K : α → α → ℝ) : Prop :=
  IsMarkovTransitionDensity μ K ∧ (∀ v, Integrable (fun w ↦ K v w) μ) ∧ ∀ v, ∫ w, K v w ∂μ = 1

/-- Definitional unfolding of `ProbabilityTheory.IsBistochasticDensity`. -/
lemma isBistochasticDensity_def (μ : Measure α) (K : α → α → ℝ) :
    IsBistochasticDensity μ K = (IsMarkovTransitionDensity μ K ∧
      (∀ v, Integrable (fun w ↦ K v w) μ) ∧ ∀ v, ∫ w, K v w ∂μ = 1) := rfl

/-- Unfolding characterization of `ProbabilityTheory.IsBistochasticDensity`. -/
@[simp, grind =]
lemma isBistochasticDensity_iff {μ : Measure α} {K : α → α → ℝ} :
    IsBistochasticDensity μ K ↔ IsMarkovTransitionDensity μ K ∧
      (∀ v, Integrable (fun w ↦ K v w) μ) ∧ ∀ v, ∫ w, K v w ∂μ = 1 := Iff.rfl

/-- Underlying `IsMarkovTransitionDensity` of a bistochastic transition density. -/
lemma IsBistochasticDensity.isMarkovTransitionDensity {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) : IsMarkovTransitionDensity μ K := hK.1

/-- Product measurability of `Function.uncurry K` from `IsBistochasticDensity`. -/
lemma IsBistochasticDensity.measurable_uncurry {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) : Measurable (Function.uncurry K) := hK.1.measurable_uncurry

/-- Pointwise nonnegativity $0 \le K(v, w)$ from `IsBistochasticDensity`. -/
lemma IsBistochasticDensity.nonneg {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) (v w : α) : 0 ≤ K v w := hK.1.nonneg v w

/-- Outgoing fiber integrability $v \mapsto K(v, w) \in L^1(\mu)$ from `IsBistochasticDensity`. -/
lemma IsBistochasticDensity.integrable_fst {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) (w : α) : Integrable (fun v ↦ K v w) μ := hK.1.integrable_fst w

/-- Outgoing unit-mass normalization $\int K(v, w)\,d\mu(v) = 1$ from `IsBistochasticDensity`. -/
lemma IsBistochasticDensity.integral_fst {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) (w : α) : ∫ v, K v w ∂μ = 1 := hK.1.integral_fst w

/-- Incoming fiber integrability $w \mapsto K(v, w) \in L^1(\mu)$ from `IsBistochasticDensity`. -/
lemma IsBistochasticDensity.integrable_snd {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) (v : α) : Integrable (fun w ↦ K v w) μ := hK.2.1 v

/-- Incoming unit-mass normalization $\int K(v, w)\,d\mu(w) = 1$ from `IsBistochasticDensity`. -/
lemma IsBistochasticDensity.integral_snd {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) (v : α) : ∫ w, K v w ∂μ = 1 := hK.2.2 v

/-- The Markov transition density integral operator $(\mathcal{T}_{\mu, K} f)(v) =
\int_\alpha K(v, w) f(w)\,d\mu(w)$. -/
noncomputable def markovDensityOp (μ : Measure α) (K : α → α → ℝ) (f : α → ℝ) (v : α) : ℝ :=
  ∫ w, K v w * f w ∂μ

/-- Pointwise evaluation of `ProbabilityTheory.markovDensityOp`. -/
@[simp, grind =]
lemma markovDensityOp_apply (μ : Measure α) (K : α → α → ℝ) (f : α → ℝ) (v : α) :
    markovDensityOp μ K f v = ∫ w, K v w * f w ∂μ := rfl

/-- Function-level unfolding of `ProbabilityTheory.markovDensityOp`. -/
lemma markovDensityOp_def (μ : Measure α) (K : α → α → ℝ) (f : α → ℝ) :
    markovDensityOp μ K f = fun v ↦ ∫ w, K v w * f w ∂μ := rfl

/-- `markovDensityOp` maps the zero function to zero at every point. -/
lemma markovDensityOp_zero (μ : Measure α) (K : α → α → ℝ) (v : α) :
    markovDensityOp μ K 0 v = 0 := by simp [markovDensityOp]

/-- Scalar homogeneity of `markovDensityOp`. -/
lemma markovDensityOp_const_mul (μ : Measure α) (K : α → α → ℝ) (c : ℝ) (f : α → ℝ) (v : α) :
    markovDensityOp μ K (fun w ↦ c * f w) v = c * markovDensityOp μ K f v := by
  rw [markovDensityOp_apply, markovDensityOp_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all μ fun w ↦ by ring)

/-- Negation equivariance of `markovDensityOp`. -/
lemma markovDensityOp_neg (μ : Measure α) (K : α → α → ℝ) (f : α → ℝ) (v : α) :
    markovDensityOp μ K (-f) v = -markovDensityOp μ K f v := by
  rw [markovDensityOp_apply, markovDensityOp_apply, ← integral_neg]
  exact integral_congr_ae (ae_of_all μ fun w ↦ by simp)

/-- Additivity of `markovDensityOp` on fiber-integrable inputs. -/
lemma markovDensityOp_add {μ : Measure α} {K : α → α → ℝ} {f g : α → ℝ} {v : α}
    (hf : Integrable (fun w ↦ K v w * f w) μ) (hg : Integrable (fun w ↦ K v w * g w) μ) :
    markovDensityOp μ K (f + g) v = markovDensityOp μ K f v + markovDensityOp μ K g v := by
  rw [markovDensityOp_apply, markovDensityOp_apply, markovDensityOp_apply, ← integral_add hf hg]
  exact integral_congr_ae (ae_of_all μ fun w ↦ by simp [mul_add])

/-- Subtractivity of `markovDensityOp` on fiber-integrable inputs. -/
lemma markovDensityOp_sub {μ : Measure α} {K : α → α → ℝ} {f g : α → ℝ} {v : α}
    (hf : Integrable (fun w ↦ K v w * f w) μ) (hg : Integrable (fun w ↦ K v w * g w) μ) :
    markovDensityOp μ K (f - g) v = markovDensityOp μ K f v - markovDensityOp μ K g v := by
  rw [markovDensityOp_apply, markovDensityOp_apply, markovDensityOp_apply, ← integral_sub hf hg]
  exact integral_congr_ae (ae_of_all μ fun w ↦ by simp [mul_sub])

/-- Non-negativity preservation of `markovDensityOp` on non-negative kernels and inputs. -/
lemma markovDensityOp_nonneg {μ : Measure α} {K : α → α → ℝ} {f : α → ℝ} {v : α}
    (hK : ∀ w, 0 ≤ K v w) (hf : ∀ w, 0 ≤ f w) : 0 ≤ markovDensityOp μ K f v :=
  integral_nonneg fun w ↦ mul_nonneg (hK w) (hf w)

/-- Pointwise $L^\infty$ contraction at $v \in \alpha$ under incoming sub-normalization. -/
theorem abs_markovDensityOp_le_of_integral_le_one {μ : Measure α} {K : α → α → ℝ} {f : α → ℝ}
    {v : α} {M : ℝ} (hK_nonneg : ∀ w, 0 ≤ K v w) (hK_int : Integrable (fun w ↦ K v w) μ)
    (hK_le : ∫ w, K v w ∂μ ≤ 1) (hM : 0 ≤ M) (hf_le : ∀ w, |f w| ≤ M) :
    |markovDensityOp μ K f v| ≤ M := by
  rw [markovDensityOp_apply]
  by_cases hint : Integrable (fun w ↦ K v w * f w) μ
  · calc
      |∫ w, K v w * f w ∂μ| ≤ ∫ w, |K v w * f w| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ w, M * K v w ∂μ := integral_mono hint.abs (hK_int.const_mul M) fun w ↦ by
        rw [abs_mul, abs_of_nonneg (hK_nonneg w), mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_le w) (hK_nonneg w)
      _ = M * ∫ w, K v w ∂μ := integral_const_mul M _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hK_le hM
      _ = M := mul_one M
  · rw [integral_undef hint, abs_zero]
    exact hM

/-- Fiber integrability of $w \mapsto K(v, w) f(w)$ when $w \mapsto K(v, w)$ is $\mu$-integrable
and $f$ is strongly measurable and uniformly bounded. -/
lemma integrable_fiber_mul_of_bounded {μ : Measure α} {K : α → α → ℝ} {f : α → ℝ} {v : α}
    {M : ℝ} (hK_int : Integrable (fun w ↦ K v w) μ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_le : ∀ w, |f w| ≤ M) : Integrable (fun w ↦ K v w * f w) μ := by
  refine (hK_int.norm.const_mul (max M 0)).mono'
    (hK_int.aestronglyMeasurable.mul hf_meas) (ae_of_all μ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hf_le w).trans (le_max_left M 0)) (abs_nonneg _)

/-- Fiber integrability of $w \mapsto K(v, w) f(w)$ for a bistochastic transition density $K$ and
strongly measurable bounded $f$. -/
theorem IsBistochasticDensity.integrable_fiber_mul {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) {f : α → ℝ} {M : ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_le : ∀ w, |f w| ≤ M) (v : α) : Integrable (fun w ↦ K v w * f w) μ :=
  integrable_fiber_mul_of_bounded (hK.integrable_snd v) hf_meas hf_le

/-- Pointwise $L^\infty$ contraction for a bistochastic transition density $K$. -/
theorem IsBistochasticDensity.abs_markovDensityOp_le {μ : Measure α} {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) {f : α → ℝ} {M : ℝ} (hf_le : ∀ w, |f w| ≤ M) (v : α) :
    |markovDensityOp μ K f v| ≤ M :=
  abs_markovDensityOp_le_of_integral_le_one (hK.nonneg v) (hK.integrable_snd v)
    (hK.integral_snd v).le ((abs_nonneg (f v)).trans (hf_le v)) hf_le

/-- Pointwise $L^\infty$ contraction for strongly measurable bounded $f$ under a bistochastic
transition density $K$. -/
theorem IsBistochasticDensity.abs_markovDensityOp_le_of_aestronglyMeasurable
    {μ : Measure α} {K : α → α → ℝ} (hK : IsBistochasticDensity μ K) {f : α → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_le : ∀ w, |f w| ≤ M) (v : α) :
    |markovDensityOp μ K f v| ≤ M := by
  have hint := hK.integrable_fiber_mul hf_meas hf_le v
  rw [markovDensityOp_apply]
  calc
    |∫ w, K v w * f w ∂μ| ≤ ∫ w, |K v w * f w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w, M * K v w ∂μ := integral_mono hint.abs ((hK.integrable_snd v).const_mul M) fun w ↦ by
      rw [abs_mul, abs_of_nonneg (hK.nonneg v w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_le w) (hK.nonneg v w)
    _ = M * ∫ w, K v w ∂μ := integral_const_mul M _
    _ = M := by rw [hK.integral_snd v, mul_one]

end MarkovDensityDefinitions

section L2Aux

private lemma integrable_sq_of_memLp_two {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : β → ℝ} (hf : MemLp f 2 ν) : Integrable (fun x ↦ f x ^ 2) ν := by
  simpa [← memLp_one_iff_integrable] using hf.norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_mul_le_sqrt_mul_sqrt_of_sq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {Φ Ψ : β → ℝ} (hΦΨ : Integrable (fun p ↦ Φ p * Ψ p) ν)
    (hΦ2 : Integrable (fun p ↦ Φ p ^ 2) ν) (hΨ2 : Integrable (fun p ↦ Ψ p ^ 2) ν) :
    ∫ p, Φ p * Ψ p ∂ν ≤ Real.sqrt (∫ p, Φ p ^ 2 ∂ν) * Real.sqrt (∫ p, Ψ p ^ 2 ∂ν) := by
  let A := ∫ p, Φ p ^ 2 ∂ν
  let B := ∫ p, Ψ p ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun p ↦ sq_nonneg (Φ p)
  have hB : 0 ≤ B := integral_nonneg fun p ↦ sq_nonneg (Ψ p)
  have h_eps : ∀ δ : ℝ, 0 < δ →
      ∫ p, Φ p * Ψ p ∂ν ≤ Real.sqrt (A + δ) * Real.sqrt (B + δ) := fun δ hδ ↦ by
    let a := Real.sqrt (A + δ)
    let b := Real.sqrt (B + δ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ht : 0 < b / a := div_pos hb ha
    have hdom : Integrable (fun p ↦ (b / a / 2) * Φ p ^ 2 + (a / b / 2) * Ψ p ^ 2) ν :=
      (hΦ2.const_mul _).add (hΨ2.const_mul _)
    have hle := integral_mono hΦΨ hdom fun p ↦ by
      dsimp only [Pi.add_apply]
      have hsq : 0 ≤ (Real.sqrt (b / a) * Φ p - Real.sqrt (a / b) * Ψ p) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (b / a) ^ 2 = b / a := Real.sq_sqrt ht.le
      have h2 : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
      have hprod_ab : b / a * (a / b) = 1 := by
        have ha' : a ≠ 0 := ha.ne'
        have hb' : b ≠ 0 := hb.ne'
        field_simp
      have h3 : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
        rw [← Real.sqrt_mul ht.le, hprod_ab, Real.sqrt_one]
      have hexp : (Real.sqrt (b / a) * Φ p - Real.sqrt (a / b) * Ψ p) ^ 2 =
          (b / a) * Φ p ^ 2 + (a / b) * Ψ p ^ 2 - 2 * (Φ p * Ψ p) := by
        calc
          (Real.sqrt (b / a) * Φ p - Real.sqrt (a / b) * Ψ p) ^ 2
            = Real.sqrt (b / a) ^ 2 * Φ p ^ 2 + Real.sqrt (a / b) ^ 2 * Ψ p ^ 2 -
                2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * (Φ p * Ψ p) := by ring
          _ = (b / a) * Φ p ^ 2 + (a / b) * Ψ p ^ 2 - 2 * (Φ p * Ψ p) := by rw [h1, h2, h3]; ring
      linarith
    have hadd_eq : ∫ x, (b / a / 2) * Φ x ^ 2 + (a / b / 2) * Ψ x ^ 2 ∂ν =
        (b / a / 2) * A + (a / b / 2) * B := by
      rw [integral_add (hΦ2.const_mul (b / a / 2)) (hΨ2.const_mul (a / b / 2)),
        integral_const_mul, integral_const_mul]
    rw [hadd_eq] at hle
    have hA_le : (b / a / 2) * A ≤ (b / a / 2) * a ^ 2 := by
      gcongr; rw [Real.sq_sqrt (by linarith)]; linarith
    have hB_le : (a / b / 2) * B ≤ (a / b / 2) * b ^ 2 := by
      gcongr; rw [Real.sq_sqrt (by linarith)]; linarith
    have hsum : (b / a / 2) * a ^ 2 + (a / b / 2) * b ^ 2 = a * b := by
      have ha' : a ≠ 0 := ha.ne'
      have hb' : b ≠ 0 := hb.ne'
      field_simp; ring
    linarith
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (A + 1 / ((n : ℝ) + 1)) * Real.sqrt (B + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (Real.sqrt A * Real.sqrt B)) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hA_in : Filter.Tendsto (fun n : ℕ ↦ A + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds A) := by
      simpa using (tendsto_const_nhds (x := A)).add h0
    have hB_in : Filter.Tendsto (fun n : ℕ ↦ B + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds B) := by
      simpa using (tendsto_const_nhds (x := B)).add h0
    exact ((Real.continuous_sqrt.tendsto A).comp hA_in).mul
      ((Real.continuous_sqrt.tendsto B).comp hB_in)
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    h_eps _ (one_div_pos.mpr (Nat.cast_add_one_pos n)))

end L2Aux

section MarkovDensitySigmaFinite

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

private lemma integrable_uncurry_nonneg_mul_right {K : α → α → ℝ} {h : α → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v w, 0 ≤ K v w)
    (hK_int : ∀ w, Integrable (fun v ↦ K v w) μ) (hK_le : ∀ w, ∫ v, K v w ∂μ ≤ 1)
    (hh_int : Integrable h μ) :
    Integrable (fun p : α × α ↦ K p.1 p.2 * h p.2) (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable (fun p : α × α ↦ K p.1 p.2 * h p.2) (μ.prod μ) :=
    hK_meas.aestronglyMeasurable.mul hh_int.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all μ fun w ↦ (hK_int w).mul_const (h w), ?_⟩
  refine hh_int.norm.mono' hmeas.norm.prod_swap.integral_prod_right' (ae_of_all μ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc
    ∫ v, ‖K v w * h w‖ ∂μ = ∫ v, K v w * ‖h w‖ ∂μ := integral_congr_ae (ae_of_all μ fun v ↦ by
      dsimp only; rw [norm_mul, Real.norm_of_nonneg (hK_nonneg v w)])
    _ = (∫ v, K v w ∂μ) * ‖h w‖ := integral_mul_const _ _
    _ ≤ 1 * ‖h w‖ := mul_le_mul_of_nonneg_right (hK_le w) (norm_nonneg _)
    _ = ‖h w‖ := one_mul _

private lemma integrable_uncurry_nonneg_mul_left {K : α → α → ℝ} {h : α → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v w, 0 ≤ K v w)
    (hK_int : ∀ v, Integrable (fun w ↦ K v w) μ) (hK_le : ∀ v, ∫ w, K v w ∂μ ≤ 1)
    (hh_int : Integrable h μ) :
    Integrable (fun p : α × α ↦ K p.1 p.2 * h p.1) (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable (fun p : α × α ↦ K p.1 p.2 * h p.1) (μ.prod μ) :=
    hK_meas.aestronglyMeasurable.mul hh_int.aestronglyMeasurable.comp_fst
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all μ fun v ↦ (hK_int v).mul_const (h v), ?_⟩
  refine hh_int.norm.mono' hmeas.norm.integral_prod_right' (ae_of_all μ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc
    ∫ w, ‖K v w * h v‖ ∂μ = ∫ w, K v w * ‖h v‖ ∂μ := integral_congr_ae (ae_of_all μ fun w ↦ by
      dsimp only; rw [norm_mul, Real.norm_of_nonneg (hK_nonneg v w)])
    _ = (∫ w, K v w ∂μ) * ‖h v‖ := integral_mul_const _ _
    _ ≤ 1 * ‖h v‖ := mul_le_mul_of_nonneg_right (hK_le v) (norm_nonneg _)
    _ = ‖h v‖ := one_mul _

/-- Product integrability of $(v, w) \mapsto K(v, w) f(w)$ on $\mu \otimes \mu$ for $f \in
L^1(\mu)$. -/
theorem IsMarkovTransitionDensity.integrable_uncurry_mul {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : α × α ↦ K p.1 p.2 * f p.2) (μ.prod μ) :=
  integrable_uncurry_nonneg_mul_right hK.measurable_uncurry hK.nonneg hK.integrable_fst
    (fun w ↦ (hK.integral_fst w).le) hf

/-- $L^1(\mu)$ preservation of `markovDensityOp` on a $\sigma$-finite measure space. -/
theorem IsMarkovTransitionDensity.integrable_markovDensityOp {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (markovDensityOp μ K f) μ :=
  (hK.integrable_uncurry_mul hf).integral_prod_left

/-- Total $L^1(\mu)$ mass conservation for a Markov transition density $K$. -/
theorem IsMarkovTransitionDensity.integral_markovDensityOp {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ v, markovDensityOp μ K f v ∂μ = ∫ w, f w ∂μ := by
  have hprod := hK.integrable_uncurry_mul hf
  calc
    ∫ v, markovDensityOp μ K f v ∂μ = ∫ v, ∫ w, K v w * f w ∂μ ∂μ := rfl
    _ = ∫ w, ∫ v, K v w * f w ∂μ ∂μ := integral_integral_swap hprod
    _ = ∫ w, (∫ v, K v w ∂μ) * f w ∂μ :=
      integral_congr_ae (ae_of_all μ fun w ↦ integral_mul_const (f w) (fun v ↦ K v w))
    _ = ∫ w, f w ∂μ := integral_congr_ae (ae_of_all μ fun w ↦ by
      dsimp only; rw [hK.integral_fst w, one_mul])

/-- Product integrability of $(v, w) \mapsto \varphi(v) K(v, w) f(w)$ for bounded measurable
$\varphi$ and $f \in L^1(\mu)$. -/
theorem IsMarkovTransitionDensity.integrable_uncurry_obs_mul {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) {f φ : α → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ v, |φ v| ≤ C) :
    Integrable (fun p : α × α ↦ φ p.1 * (K p.1 p.2 * f p.2)) (μ.prod μ) := by
  have hprod := hK.integrable_uncurry_mul hf
  refine (hprod.norm.const_mul (max C 0)).mono'
    (hφ_meas.comp_fst.mul hprod.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hφ_bdd p.1).trans (le_max_left C 0)) (abs_nonneg _)

/-- Weak observable duality for `markovDensityOp` on a $\sigma$-finite measure space. -/
theorem IsMarkovTransitionDensity.integral_mul_markovDensityOp {K : α → α → ℝ}
    (hK : IsMarkovTransitionDensity μ K) {f φ : α → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ v, |φ v| ≤ C) :
    ∫ v, φ v * markovDensityOp μ K f v ∂μ = ∫ w, (∫ v, φ v * K v w ∂μ) * f w ∂μ := by
  have hprod := hK.integrable_uncurry_obs_mul hf hφ_meas hφ_bdd
  calc
    ∫ v, φ v * markovDensityOp μ K f v ∂μ
      = ∫ v, ∫ w, φ v * (K v w * f w) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all μ fun v ↦ (integral_const_mul (φ v) _).symm)
    _ = ∫ w, ∫ v, φ v * (K v w * f w) ∂μ ∂μ := integral_integral_swap hprod
    _ = ∫ w, (∫ v, φ v * K v w ∂μ) * f w ∂μ := integral_congr_ae (ae_of_all μ fun w ↦ by
      dsimp only
      have hassoc : (fun v ↦ φ v * (K v w * f w)) = fun v ↦ (φ v * K v w) * f w := by ext v; ring
      rw [hassoc, integral_mul_const])

/-- Product integrability of $(v, w) \mapsto K(v, w) f(w) g(v)$ for a sub-bistochastic kernel $K$
and $f, g \in L^2(\mu)$. -/
theorem integrable_uncurry_kernel_mul_mul {K : α → α → ℝ} {f g : α → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v w, 0 ≤ K v w)
    (hK_fst_int : ∀ w, Integrable (fun v ↦ K v w) μ) (hK_fst_le : ∀ w, ∫ v, K v w ∂μ ≤ 1)
    (hK_snd_int : ∀ v, Integrable (fun w ↦ K v w) μ) (hK_snd_le : ∀ v, ∫ w, K v w ∂μ ≤ 1)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p : α × α ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  have h1 := integrable_uncurry_nonneg_mul_right hK_meas hK_nonneg hK_fst_int hK_fst_le
    (integrable_sq_of_memLp_two hf)
  have h2 := integrable_uncurry_nonneg_mul_left hK_meas hK_nonneg hK_snd_int hK_snd_le
    (integrable_sq_of_memLp_two hg)
  have hmeas : AEStronglyMeasurable (fun p : α × α ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) :=
    (hK_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
      hg.aestronglyMeasurable.comp_fst
  refine ((h1.add h2).const_mul (1 / 2)).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nonneg p.1 p.2)]
  have hfg : 2 * (|f p.2| * |g p.1|) ≤ f p.2 ^ 2 + g p.1 ^ 2 := by
    nlinarith [sq_nonneg (|f p.2| - |g p.1|), sq_abs (f p.2), sq_abs (g p.1)]
  dsimp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left hfg (hK_nonneg p.1 p.2)]

/-- Schur / double Cauchy–Schwarz $L^2(\mu)$ bilinear contraction for a sub-bistochastic kernel. -/
theorem abs_integral_kernel_mul_mul_le {K : α → α → ℝ} {f g : α → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v w, 0 ≤ K v w)
    (hK_fst_int : ∀ w, Integrable (fun v ↦ K v w) μ) (hK_fst_le : ∀ w, ∫ v, K v w ∂μ ≤ 1)
    (hK_snd_int : ∀ v, Integrable (fun w ↦ K v w) μ) (hK_snd_le : ∀ v, ∫ w, K v w ∂μ ≤ 1)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ v, ∫ w, K v w * f w * g v ∂μ ∂μ| ≤
      Real.sqrt (∫ w, f w ^ 2 ∂μ) * Real.sqrt (∫ v, g v ^ 2 ∂μ) := by
  have hf_sq := integrable_sq_of_memLp_two hf
  have hg_sq := integrable_sq_of_memLp_two hg
  have hprod := integrable_uncurry_kernel_mul_mul hK_meas hK_nonneg hK_fst_int hK_fst_le
    hK_snd_int hK_snd_le hf hg
  have h1 := integrable_uncurry_nonneg_mul_right hK_meas hK_nonneg hK_fst_int hK_fst_le hf_sq
  have h2 := integrable_uncurry_nonneg_mul_left hK_meas hK_nonneg hK_snd_int hK_snd_le hg_sq
  let Φ : α × α → ℝ := fun p ↦ Real.sqrt (K p.1 p.2) * |f p.2|
  let Ψ : α × α → ℝ := fun p ↦ Real.sqrt (K p.1 p.2) * |g p.1|
  have hΦ_sq : (fun p : α × α ↦ Φ p ^ 2) = fun p ↦ K p.1 p.2 * f p.2 ^ 2 := by
    ext p; dsimp only [Φ]; rw [mul_pow, Real.sq_sqrt (hK_nonneg p.1 p.2), sq_abs]
  have hΨ_sq : (fun p : α × α ↦ Ψ p ^ 2) = fun p ↦ K p.1 p.2 * g p.1 ^ 2 := by
    ext p; dsimp only [Ψ]; rw [mul_pow, Real.sq_sqrt (hK_nonneg p.1 p.2), sq_abs]
  have hΦΨ_eq : (fun p : α × α ↦ |K p.1 p.2 * f p.2 * g p.1|) = fun p ↦ Φ p * Ψ p := by
    ext p; dsimp only [Φ, Ψ]
    rw [abs_mul, abs_mul, abs_of_nonneg (hK_nonneg p.1 p.2)]
    calc
      K p.1 p.2 * |f p.2| * |g p.1|
        = (Real.sqrt (K p.1 p.2) * Real.sqrt (K p.1 p.2)) * |f p.2| * |g p.1| := by
          rw [Real.mul_self_sqrt (hK_nonneg p.1 p.2)]
      _ = (Real.sqrt (K p.1 p.2) * |f p.2|) * (Real.sqrt (K p.1 p.2) * |g p.1|) := by ring
  have hΦ_le : ∫ p, Φ p ^ 2 ∂(μ.prod μ) ≤ ∫ w, f w ^ 2 ∂μ := by
    rw [hΦ_sq, integral_prod_symm _ h1]
    exact integral_mono h1.integral_prod_right hf_sq fun w ↦ by
      dsimp only
      rw [integral_mul_const]; exact mul_le_of_le_one_left (sq_nonneg _) (hK_fst_le w)
  have hΨ_le : ∫ p, Ψ p ^ 2 ∂(μ.prod μ) ≤ ∫ v, g v ^ 2 ∂μ := by
    rw [hΨ_sq, integral_prod _ h2]
    exact integral_mono h2.integral_prod_left hg_sq fun v ↦ by
      dsimp only
      rw [integral_mul_const]; exact mul_le_of_le_one_left (sq_nonneg _) (hK_snd_le v)
  calc
    |∫ v, ∫ w, K v w * f w * g v ∂μ ∂μ|
      = |∫ p, K p.1 p.2 * f p.2 * g p.1 ∂(μ.prod μ)| := by rw [← integral_prod _ hprod]
    _ ≤ ∫ p, |K p.1 p.2 * f p.2 * g p.1| ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ = ∫ p, Φ p * Ψ p ∂(μ.prod μ) := by rw [hΦΨ_eq]
    _ ≤ Real.sqrt (∫ p, Φ p ^ 2 ∂(μ.prod μ)) * Real.sqrt (∫ p, Ψ p ^ 2 ∂(μ.prod μ)) :=
      integral_mul_le_sqrt_mul_sqrt_of_sq (hΦΨ_eq ▸ hprod.abs) (hΦ_sq ▸ h1) (hΨ_sq ▸ h2)
    _ ≤ Real.sqrt (∫ w, f w ^ 2 ∂μ) * Real.sqrt (∫ v, g v ^ 2 ∂μ) :=
      mul_le_mul (Real.sqrt_le_sqrt hΦ_le) (Real.sqrt_le_sqrt hΨ_le) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)

/-- Quadratic $L^2(\mu)$ contraction for a sub-bistochastic kernel. -/
theorem integral_kernel_mul_self_le {K : α → α → ℝ} {f : α → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v w, 0 ≤ K v w)
    (hK_fst_int : ∀ w, Integrable (fun v ↦ K v w) μ) (hK_fst_le : ∀ w, ∫ v, K v w ∂μ ≤ 1)
    (hK_snd_int : ∀ v, Integrable (fun w ↦ K v w) μ) (hK_snd_le : ∀ v, ∫ w, K v w ∂μ ≤ 1)
    (hf : MemLp f 2 μ) : ∫ v, ∫ w, K v w * f w * f v ∂μ ∂μ ≤ ∫ w, f w ^ 2 ∂μ := by
  have habs := abs_integral_kernel_mul_mul_le hK_meas hK_nonneg hK_fst_int hK_fst_le
    hK_snd_int hK_snd_le hf hf
  rw [Real.mul_self_sqrt (integral_nonneg fun w ↦ sq_nonneg (f w))] at habs
  exact (le_abs_self _).trans habs

/-- Product integrability of $(v, w) \mapsto K(v, w) f(w) g(v)$ for a bistochastic density $K$. -/
theorem IsBistochasticDensity.integrable_uncurry_mul_mul {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p : α × α ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) :=
  integrable_uncurry_kernel_mul_mul hK.measurable_uncurry hK.nonneg hK.integrable_fst
    (fun w ↦ (hK.integral_fst w).le) hK.integrable_snd (fun v ↦ (hK.integral_snd v).le) hf hg

/-- Bilinear $L^2(\mu)$ contraction for a bistochastic transition density $K$. -/
theorem IsBistochasticDensity.abs_integral_mul_mul_le {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ v, ∫ w, K v w * f w * g v ∂μ ∂μ| ≤
      Real.sqrt (∫ w, f w ^ 2 ∂μ) * Real.sqrt (∫ v, g v ^ 2 ∂μ) :=
  abs_integral_kernel_mul_mul_le hK.measurable_uncurry hK.nonneg hK.integrable_fst
    (fun w ↦ (hK.integral_fst w).le) hK.integrable_snd (fun v ↦ (hK.integral_snd v).le) hf hg

/-- Quadratic $L^2(\mu)$ contraction for a bistochastic transition density $K$. -/
theorem IsBistochasticDensity.integral_mul_self_le {K : α → α → ℝ}
    (hK : IsBistochasticDensity μ K) {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ v, ∫ w, K v w * f w * f v ∂μ ∂μ ≤ ∫ w, f w ^ 2 ∂μ :=
  integral_kernel_mul_self_le hK.measurable_uncurry hK.nonneg hK.integrable_fst
    (fun w ↦ (hK.integral_fst w).le) hK.integrable_snd (fun v ↦ (hK.integral_snd v).le) hf

end MarkovDensitySigmaFinite

section SeparationWitnesses

/-- Separation witness on $(\mathbb{R}, \mathrm{Leb})$: $K(v, w) = \mathbf{1}_{[0, 1]}(v)$ is a
Markov transition density that is not bistochastic. -/
theorem exists_nontrivial_isMarkovTransitionDensity_and_not_isBistochasticDensity :
    ∃ (α : Type) (_ : MeasurableSpace α) (_ : Nontrivial α) (μ : Measure α) (K : α → α → ℝ),
      IsMarkovTransitionDensity μ K ∧ ¬ IsBistochasticDensity μ K := by
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := by simp))
  have hg_mass : ∫ v, g v = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  refine ⟨ℝ, inferInstance, inferInstance, volume, fun v _ ↦ g v, ?_, fun hb ↦ ?_⟩
  · exact ⟨(measurable_const.indicator measurableSet_Icc).comp measurable_fst,
      fun v _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v,
      fun _ ↦ hg_int, fun _ ↦ hg_mass⟩
  have h0 := hb.integrable_snd 0
  have hg0 : g 0 = 1 := Set.indicator_of_mem (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) _
  simp only [hg0, integrable_const_iff] at h0
  rcases h0 with h1 | hfin
  · exact one_ne_zero h1
  · exact absurd hfin.measure_univ_lt_top (by simp)

/-- Non-vacuity witness on $(\mathbb{R}, \mathrm{Leb})$: $K(v, w) = \mathbf{1}_{[0, 1]}(v - w)$ is
bistochastic. -/
theorem exists_nontrivial_isBistochasticDensity :
    ∃ (α : Type) (_ : MeasurableSpace α) (_ : Nontrivial α) (μ : Measure α) (K : α → α → ℝ),
      IsBistochasticDensity μ K := by
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := by simp))
  have hg_mass : ∫ z, g z = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  refine ⟨ℝ, inferInstance, inferInstance, volume, fun v w ↦ g (v - w), ?_⟩
  refine ⟨⟨hg_meas.comp (measurable_fst.sub measurable_snd),
    fun v w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (v - w),
    fun w ↦ hg_int.comp_sub_right w,
    fun w ↦ by rw [integral_sub_right_eq_self g w, hg_mass]⟩,
    fun v ↦ ((hg_int.comp_div (by norm_num : (-1 : ℝ) ≠ 0)).comp_sub_right v).congr
      (ae_of_all _ fun w ↦ by dsimp only; congr 1; ring),
    fun v ↦ by
      have h1 : (fun w : ℝ ↦ g (v - w)) = fun w : ℝ ↦ (fun u : ℝ ↦ g (u / -1)) (w - v) := by
        ext w; dsimp only; congr 1; ring
      rw [h1, integral_sub_right_eq_self (fun u : ℝ ↦ g (u / -1)) v,
        Measure.integral_comp_div g (-1), abs_neg, abs_one, one_smul, hg_mass]⟩

/-- Non-tautology witness: the zero kernel on $(\mathbb{R}, \mathrm{Leb})$ is not Markov. -/
theorem exists_not_isMarkovTransitionDensity :
    ∃ K : ℝ → ℝ → ℝ, ¬ IsMarkovTransitionDensity volume K :=
  ⟨fun _ _ ↦ 0, fun h ↦ by have h0 := h.integral_fst 0; simp at h0⟩

/-- Non-tautology witness: the zero kernel on $(\mathbb{R}, \mathrm{Leb})$ is not bistochastic. -/
theorem exists_not_isBistochasticDensity :
    ∃ K : ℝ → ℝ → ℝ, ¬ IsBistochasticDensity volume K :=
  let ⟨K, hK⟩ := exists_not_isMarkovTransitionDensity
  ⟨K, fun h ↦ hK h.isMarkovTransitionDensity⟩

end SeparationWitnesses

end ProbabilityTheory
