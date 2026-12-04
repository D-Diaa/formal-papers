module

public import PaperLib.Dynamics.Flow.TimeChange.Cocycle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Ratner Class $\mathbf{K}(X)$, Effective Reparametrization Bounds, and Lusin Uniform Continuity

This module formalizes Ratner's class $\mathbf{K}(X)$ of observables with polynomial
autocorrelation decay, proves the Fubini sublinear variance estimate for time-change cocycles,
deduces almost-everywhere and high-measure Hölder deviation bounds
$|\xi(x, t) - t| \le |t|^{1 - \eta}$ and $|z(x, t) - t| \le |t|^{1 - \eta}$ via Chebyshev's
inequality and the Borel–Cantelli lemma, and bridges `TauCeti.MeasureTheory.Function.Lusin` to
establish uniform continuity on high-measure compact sets.

## Main declarations

- `PaperLib.Dynamics.MemRatnerClassK`, `PaperLib.Dynamics.memRatnerClassK_def`,
  `PaperLib.Dynamics.memRatnerClassK_iff`, `PaperLib.Dynamics.memRatnerClassK_const`,
  `PaperLib.Dynamics.MemRatnerClassK.const_mul`, `PaperLib.Dynamics.MemRatnerClassK.flow_shift`,
  `PaperLib.Dynamics.exists_nontrivial_memRatnerClassK`,
  `PaperLib.Dynamics.exists_nontrivial_not_memRatnerClassK`: Ratner's polynomial
  autocorrelation-decay class $\mathbf{K}(X)$, basic closure properties, and nontrivial positive and
  negative witnesses.
- `PaperLib.Dynamics.integral_sq_timeChangeCocycle_sub_le`: Fubini sublinear variance estimate
  $\int_X (\xi(x, T) - T \int \tau\,\mathrm{d}\mu)^2\,\mathrm{d}\mu \le C' T^{2 - \kappa'}$
  for $T \ge 1$ under polynomial autocorrelation decay.
- `PaperLib.Dynamics.ae_eventually_abs_timeChangeCocycle_sub_le_rpow`,
  `PaperLib.Dynamics.ae_eventually_abs_reparamCocycle_sub_le_rpow`: Borel–Cantelli almost-everywhere
  Hölder bounds $|\xi(x, t) - t| \le |t|^{1 - \eta}$ and $|z(x, t) - t| \le |t|^{1 - \eta}$ for
  large $|t|$.
- `PaperLib.Dynamics.exists_measurableSet_measureReal_gt_abs_reparamCocycle_sub_le_rpow`: uniform
  high-measure Hölder reparametrization bound on a measurable set $K$ with $\mu(K) > 1 - \delta$.
- `PaperLib.Dynamics.exists_isCompact_measure_sdiff_lt_uniformContinuousOn`,
  `PaperLib.Dynamics.exists_isCompact_measureReal_gt_uniformContinuousOn`: Lusin uniform continuity
  on compact sets of arbitrarily large measure via `TauCeti.MeasureTheory.Function.Lusin`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

section RatnerClassK

variable {X : Type*}

/-- Ratner's polynomial autocorrelation-decay class $\mathbf{K}(X)$ for a flow $\varphi$ on a
measure space $(X, \mu)$: a measurable observable $\tau : X \to \mathbb{R}$ belongs to
$\mathbf{K}(X)$ if $0 < c_1 \le \tau \le c_2$ for some constants $c_1, c_2$ and its centered
autocorrelation decays polynomially, i.e.
$\left|\int_X (\tau(x) - \bar{\tau})(\tau(\varphi_t(x)) - \bar{\tau})\,\mathrm{d}\mu(x)\right|
\le D t^{-\kappa}$ for all $t \ge 1$, where $\bar{\tau} = \int_X \tau\,\mathrm{d}\mu$. -/
def MemRatnerClassK [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X) (τ : X → ℝ) : Prop :=
  Measurable τ ∧
  (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x : X, c₁ ≤ τ x ∧ τ x ≤ c₂) ∧
  (∃ D > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
    |∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ| ≤ D * t ^ (-κ))

/-- Definitional equality for `PaperLib.Dynamics.MemRatnerClassK`. -/
lemma memRatnerClassK_def [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X) (τ : X → ℝ) :
    MemRatnerClassK φ μ τ =
      (Measurable τ ∧
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x : X, c₁ ≤ τ x ∧ τ x ≤ c₂) ∧
        (∃ D > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
          |∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ| ≤ D * t ^ (-κ))) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.MemRatnerClassK`. -/
@[grind =]
lemma memRatnerClassK_iff [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X} {τ : X → ℝ} :
    MemRatnerClassK φ μ τ ↔
      Measurable τ ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x : X, c₁ ≤ τ x ∧ τ x ≤ c₂) ∧
      (∃ D > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
        |∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ| ≤ D * t ^ (-κ)) := by
  rfl

private lemma integral_comp_measurePreserving [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hmp : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f) :
    ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have h := integral_map hmp.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map T μ))
  rw [hmp.map_eq] at h
  exact h.symm

/-- Centered autocorrelation identity on a probability space:
$\int_X (\tau(x) - \bar{\tau})(\tau(\varphi_t(x)) - \bar{\tau})\,\mathrm{d}\mu
= \int_X \tau(x)\tau(\varphi_t(x))\,\mathrm{d}\mu - \bar{\tau}^2$ when $\mu$ is
$\varphi_t$-invariant and $\tau$ is bounded measurable. -/
theorem centered_autocorrelation_eq_sub_sq [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {φ : ℝ → X → X} {τ : X → ℝ} {M : ℝ} (t : ℝ)
    (hmp : MeasurePreserving (φ t) μ μ) (hτ_meas : Measurable τ) (hbd : ∀ x, |τ x| ≤ M) :
    ∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ =
      (∫ x, τ x * τ (φ t x) ∂μ) - (∫ y, τ y ∂μ) ^ 2 := by
  set m := ∫ y, τ y ∂μ
  have hτ_int : Integrable τ μ :=
    Integrable.of_bound hτ_meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hbd x)
  have hτt_int : Integrable (fun x ↦ τ (φ t x)) μ :=
    hmp.integrable_comp_of_integrable hτ_int
  have hprod_int : Integrable (fun x ↦ τ x * τ (φ t x)) μ :=
    Integrable.of_bound
      (hτ_meas.mul (hτ_meas.comp hmp.measurable)).aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbd x) (hbd (φ t x)) (abs_nonneg _) (le_trans (abs_nonneg _) (hbd x)))
  have hτt_mean : ∫ x, τ (φ t x) ∂μ = m := integral_comp_measurePreserving hmp hτ_meas
  have h1 : Integrable (fun x ↦ m * τ (φ t x)) μ := hτt_int.const_mul m
  have h2 : Integrable (fun x ↦ m * τ x) μ := hτ_int.const_mul m
  have h3 : Integrable (fun x ↦ τ x * τ (φ t x) - m * τ (φ t x)) μ := hprod_int.sub h1
  have h4 : Integrable (fun x ↦ τ x * τ (φ t x) - m * τ (φ t x) - m * τ x) μ := h3.sub h2
  have hexp : (fun x ↦ (τ x - m) * (τ (φ t x) - m)) =
      fun x ↦ (τ x * τ (φ t x) - m * τ (φ t x) - m * τ x) + m * m := by
    ext x
    ring
  rw [hexp, integral_add h4 (integrable_const _), integral_sub h3 h2, integral_sub hprod_int h1,
    integral_const_mul, integral_const_mul, hτt_mean, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Every strictly positive constant function on a probability space lies in `MemRatnerClassK`. -/
theorem memRatnerClassK_const [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    MemRatnerClassK φ μ (fun _ ↦ c) := by
  refine ⟨measurable_const, ⟨c, c, hc, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, 1, zero_lt_one, 1, zero_lt_one,
    fun t ht ↦ ?_⟩
  have hmean : ∫ _ : X, c ∂μ = c := by simp
  rw [hmean]
  simp only [sub_self, mul_zero, integral_zero, abs_zero, one_mul]
  exact Real.rpow_nonneg (by linarith) _

/-- Closure of `MemRatnerClassK` under positive scalar multiplication. -/
theorem MemRatnerClassK.const_mul [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ : X → ℝ} (hτ : MemRatnerClassK φ μ τ) {a : ℝ} (ha : 0 < a) :
    MemRatnerClassK φ μ (fun x ↦ a * τ x) := by
  rcases hτ with ⟨hmeas, ⟨c₁, c₂, hc₁, hbd⟩, ⟨D, hD, κ, hκ, hdec⟩⟩
  refine ⟨hmeas.const_mul a,
    ⟨a * c₁, a * c₂, mul_pos ha hc₁, fun x ↦
      ⟨mul_le_mul_of_nonneg_left (hbd x).1 ha.le, mul_le_mul_of_nonneg_left (hbd x).2 ha.le⟩⟩,
    a ^ 2 * D, mul_pos (sq_pos_of_pos ha) hD, κ, hκ, fun t ht ↦ ?_⟩
  have hmean : ∫ y, a * τ y ∂μ = a * ∫ y, τ y ∂μ := integral_const_mul a τ
  have hfac : (fun x ↦ (a * τ x - ∫ y, a * τ y ∂μ) * (a * τ (φ t x) - ∫ y, a * τ y ∂μ)) =
      fun x ↦ a ^ 2 * ((τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ)) := by
    ext x
    rw [hmean]
    ring
  rw [hfac, integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdec t ht) (sq_nonneg a)

/-- Closure of `MemRatnerClassK` under shifting by a flow-preserving transformation $\varphi_{s_0}$
when $\varphi$ is a measurable one-parameter flow and $\mu$ is $\varphi_{s_0}$-invariant. -/
theorem MemRatnerClassK.flow_shift [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    (hφ : IsOneParamFlow φ) (hφ_meas : ∀ t : ℝ, Measurable (φ t)) {τ : X → ℝ}
    (hτ : MemRatnerClassK φ μ τ) (s₀ : ℝ) (hmp : MeasurePreserving (φ s₀) μ μ) :
    MemRatnerClassK φ μ (fun x ↦ τ (φ s₀ x)) := by
  rcases hτ with ⟨hmeas, ⟨c₁, c₂, hc₁, hbd⟩, ⟨D, hD, κ, hκ, hdec⟩⟩
  refine ⟨hmeas.comp hmp.measurable, ⟨c₁, c₂, hc₁, fun x ↦ hbd (φ s₀ x)⟩, D, hD, κ, hκ,
    fun t ht ↦ ?_⟩
  have hmean : ∫ y, τ (φ s₀ y) ∂μ = ∫ y, τ y ∂μ := integral_comp_measurePreserving hmp hmeas
  have hcomm : ∀ x, φ s₀ (φ t x) = φ t (φ s₀ x) := fun x ↦ by
    rw [← hφ.map_add, add_comm s₀ t, hφ.map_add]
  have hint : ∫ x, (τ (φ s₀ x) - ∫ y, τ (φ s₀ y) ∂μ) *
      (τ (φ s₀ (φ t x)) - ∫ y, τ (φ s₀ y) ∂μ) ∂μ =
      ∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ := by
    rw [hmean]
    have hfun : (fun x ↦ (τ (φ s₀ x) - ∫ y, τ y ∂μ) * (τ (φ s₀ (φ t x)) - ∫ y, τ y ∂μ)) =
        fun x ↦ ((τ (φ s₀ x) - ∫ y, τ y ∂μ) * (τ (φ t (φ s₀ x)) - ∫ y, τ y ∂μ)) := by
      ext x; rw [hcomm]
    rw [hfun]
    have hm_prod : Measurable fun x ↦ (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) :=
      (hmeas.sub measurable_const).mul ((hmeas.comp (hφ_meas t)).sub measurable_const)
    exact integral_comp_measurePreserving hmp hm_prod
  rw [hint]
  exact hdec t ht

/-- Nontrivial positive witness for `MemRatnerClassK`: the constant function $1$ on $\mathbb{R}$
with `Measure.dirac 0`. -/
theorem exists_nontrivial_memRatnerClassK :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ : X → ℝ), IsProbabilityMeasure μ ∧ MemRatnerClassK φ μ τ :=
  ⟨ℝ, inferInstance, inferInstance, fun _ x ↦ x, Measure.dirac 0, fun _ ↦ 1, inferInstance,
    memRatnerClassK_const zero_lt_one⟩

/-- Nontrivial negative witness for `MemRatnerClassK`: on `Bool` (a nontrivial two-point space)
with the trivial flow and uniform probability measure, a non-constant positive observable has
constant positive variance and therefore fails polynomial autocorrelation decay. -/
theorem exists_nontrivial_not_memRatnerClassK :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ : X → ℝ), IsProbabilityMeasure μ ∧ ¬ MemRatnerClassK φ μ τ := by
  let μ : Measure Bool := ((1 : ℝ≥0∞) / 2) • Measure.dirac true +
    ((1 : ℝ≥0∞) / 2) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1
  let τ : Bool → ℝ := fun b ↦ if b then 2 else 1
  refine ⟨Bool, inferInstance, inferInstance, fun _ b ↦ b, μ, τ, hprob, fun h ↦ ?_⟩
  rcases h with ⟨_, _, D, hD, κ, hκ, hdec⟩
  have hint_eval : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    have hfin1 : IsFiniteMeasure (((1 : ℝ≥0∞) / 2) • Measure.dirac true) :=
      ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (((1 : ℝ≥0∞) / 2) • Measure.dirac false) :=
      ⟨by simp⟩
    dsimp only [μ]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    simp
  have hmean : ∫ b, τ b ∂μ = 3 / 2 := by
    rw [hint_eval]
    norm_num [τ]
  have hvar : ∫ b, (τ b - ∫ y, τ y ∂μ) * (τ b - ∫ y, τ y ∂μ) ∂μ = 1 / 4 := by
    rw [hmean, hint_eval]
    norm_num [τ]
  let t : ℝ := max 1 ((4 * D + 1) ^ (1 / κ))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hbd := hdec t ht1
  rw [hvar, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hbd
  have hpow : (4 * D + 1) ≤ t ^ κ := by
    have hbase : 0 ≤ 4 * D + 1 := by linarith
    calc 4 * D + 1 = ((4 * D + 1) ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul hbase, one_div_mul_cancel hκ.ne', Real.rpow_one]
      _ ≤ t ^ κ := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) (le_max_right _ _) hκ.le
  have hinv : t ^ (-κ) ≤ (4 * D + 1)⁻¹ := by
    rw [Real.rpow_neg ht_pos.le]
    exact inv_anti₀ (by linarith) hpow
  have hcontra : D * t ^ (-κ) < 1 / 4 := by
    calc D * t ^ (-κ) ≤ D * (4 * D + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv hD.le
      _ = D / (4 * D + 1) := by rw [div_eq_mul_inv]
      _ < 1 / 4 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
  linarith

end RatnerClassK

section VarianceAndBorelCantelli

variable {X : Type*}

private lemma intervalIntegrable_of_abs_le {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hbd : ∀ u, |f u| ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hIoc : ∀ u v : ℝ, IntegrableOn f (Set.Ioc u v) volume := fun u v ↦ by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc u v)) := ⟨by simp⟩
    exact Integrable.of_bound hf.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hbd t)
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hIoc a b)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).2 (hIoc b a)).symm

private lemma integral_rpow_neg_kappa_le {D κ a : ℝ} (hκ : κ < 1) :
    ∫ v in (0 : ℝ)..a, D * v ^ (-κ) = (D / (1 - κ)) * a ^ (1 - κ) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -κ)),
    Real.zero_rpow (by linarith), sub_zero, show -κ + 1 = 1 - κ by ring]
  ring

private lemma abs_timeChangeCocycle_sub_le_mul {X : Type*} [MeasurableSpace X] {φ : ℝ → X → X}
    {τ : X → ℝ} {M : ℝ} (hφ_meas : Measurable (Function.uncurry φ)) (hτ_meas : Measurable τ)
    (hbd : ∀ y, |τ y| ≤ M) (x : X) {a b : ℝ} (hab : a ≤ b) :
    |timeChangeCocycle φ τ x b - timeChangeCocycle φ τ x a| ≤ M * (b - a) := by
  have hm_u : Measurable fun u ↦ τ (φ u x) :=
    hτ_meas.comp (hφ_meas.comp (measurable_id.prodMk measurable_const))
  have hbds := timeChangeCocycle_sub_bounds φ (fun y ↦ neg_le_of_abs_le (hbd y))
    (fun y ↦ le_of_abs_le (hbd y)) x hab (intervalIntegrable_of_abs_le hm_u (fun _ ↦ hbd _) 0 a)
    (intervalIntegrable_of_abs_le hm_u (fun _ ↦ hbd _) a b)
  exact abs_le.2 ⟨by linarith [hbds.1], hbds.2⟩

/-- Sublinear variance estimate from polynomial autocorrelation decay: if $\mu$ is a
$\varphi$-invariant probability measure, $\tau$ is bounded measurable with $|\tau| \le M$ and
centered autocorrelation bounded by $D t^{-\kappa}$ for $t \ge 1$ with $\kappa \in (0, 1)$, then
for all $T \ge 1$,
$\int_X (\xi(x, T) - T \bar{\tau})^2\,\mathrm{d}\mu(x) \le
\left(8 M^2 + \frac{2 D}{(1 - \kappa)(2 - \kappa)}\right) T^{2 - \kappa}$. -/
theorem integral_sq_timeChangeCocycle_sub_le [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ : X → ℝ} {M D κ : ℝ} (hτ_meas : Measurable τ)
    (hbd : ∀ x, |τ x| ≤ M) (hM : 0 ≤ M) (hD : 0 < D) (hκ_pos : 0 < κ) (hκ_lt : κ < 1)
    (hdec : ∀ t : ℝ, 1 ≤ t →
      |∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ| ≤ D * t ^ (-κ))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, (timeChangeCocycle φ τ x T - T * ∫ y, τ y ∂μ) ^ 2 ∂μ ≤
      (8 * M ^ 2 + 2 * D / ((1 - κ) * (2 - κ))) * T ^ (2 - κ) := by
  set m := ∫ y, τ y ∂μ
  let g : X → ℝ := fun x ↦ τ x - m
  have hm_bd : |m| ≤ M := by
    calc |∫ y, τ y ∂μ| ≤ ∫ y, |τ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, M ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const M) (Eventually.of_forall hbd)
      _ = M := by simp
  have hg_meas : Measurable g := hτ_meas.sub measurable_const
  have hg_bd : ∀ x, |g x| ≤ 2 * M := fun x ↦ by
    calc |τ x - m| ≤ |τ x| + |m| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbd x) hm_bd
      _ = 2 * M := by ring
  let νT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hνT_fin : IsFiniteMeasure νT := ⟨by simp [νT]⟩
  have hcoc_eq : ∀ x, timeChangeCocycle φ τ x T - T * m = ∫ s in Set.Ioc 0 T, g (φ s x) := by
    intro x
    rw [timeChangeCocycle_def, intervalIntegral.integral_of_le (by linarith)]
    have hint_τ : IntegrableOn (fun s ↦ τ (φ s x)) (Set.Ioc 0 T) volume :=
      Integrable.of_bound
        (hτ_meas.comp (hφ_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable M
        (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hbd (φ s x))
    rw [integral_sub hint_τ (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
    simp [smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith : (0 : ℝ) ≤ T)]
  have hprod_eq : ∀ x, (timeChangeCocycle φ τ x T - T * m) ^ 2 =
      ∫ q : ℝ × ℝ, g (φ q.1 x) * g (φ q.2 x) ∂(νT.prod νT) := by
    intro x
    have hm_x : Measurable fun q : ℝ × ℝ ↦ g (φ q.1 x) * g (φ q.2 x) :=
      (hg_meas.comp (hφ_meas.comp (measurable_fst.prodMk measurable_const))).mul
        (hg_meas.comp (hφ_meas.comp (measurable_snd.prodMk measurable_const)))
    have hint_x : Integrable (fun q : ℝ × ℝ ↦ g (φ q.1 x) * g (φ q.2 x)) (νT.prod νT) :=
      Integrable.of_bound hm_x.aestronglyMeasurable ((2 * M) * (2 * M))
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hg_bd _) (hg_bd _) (abs_nonneg _) (by positivity))
    rw [hcoc_eq x, sq, integral_prod _ hint_x]
    simp_rw [integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hprod_eq]
  have hF_int : Integrable (fun p : X × (ℝ × ℝ) ↦ g (φ p.2.1 p.1) * g (φ p.2.2 p.1))
      (μ.prod (νT.prod νT)) := by
    have hF_meas : Measurable fun p : X × (ℝ × ℝ) ↦ g (φ p.2.1 p.1) * g (φ p.2.2 p.1) :=
      (hg_meas.comp (hφ_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))).mul
        (hg_meas.comp (hφ_meas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((2 * M) * (2 * M))
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg_bd _) (hg_bd _) (abs_nonneg _) (by positivity)
  rw [integral_integral_swap hF_int]
  let B₁ : ℝ × ℝ → ℝ := fun q ↦ if |q.2 - q.1| < 1 then 4 * M ^ 2 else 0
  let B₂ : ℝ × ℝ → ℝ := fun q ↦ if 1 ≤ |q.2 - q.1| then D * |q.2 - q.1| ^ (-κ) else 0
  have hcorr_bd : ∀ q : ℝ × ℝ, ∫ x, g (φ q.1 x) * g (φ q.2 x) ∂μ ≤ B₁ q + B₂ q := by
    intro q
    dsimp only [B₁, B₂]
    by_cases hlt : |q.2 - q.1| < 1
    · simp only [hlt, not_le.mpr hlt, ↓reduceIte, add_zero]
      calc ∫ x, g (φ q.1 x) * g (φ q.2 x) ∂μ
          ≤ ∫ x, |g (φ q.1 x) * g (φ q.2 x)| ∂μ :=
            le_trans (le_abs_self _) abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, 4 * M ^ 2 ∂μ := integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
            (Eventually.of_forall fun x ↦ by
              dsimp only; rw [abs_mul]
              have h1 := mul_le_mul (hg_bd (φ q.1 x)) (hg_bd (φ q.2 x))
                (abs_nonneg _) (by positivity)
              linarith)
        _ = 4 * M ^ 2 := by simp
    · have hge : 1 ≤ |q.2 - q.1| := not_lt.mp hlt
      simp only [hlt, hge, ↓reduceIte, zero_add]
      have hshift : ∫ x, g (φ q.1 x) * g (φ q.2 x) ∂μ = ∫ x, g x * g (φ |q.2 - q.1| x) ∂μ := by
        rcases le_total q.1 q.2 with h12 | h21
        · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
          have hfun : (fun x ↦ g (φ q.1 x) * g (φ q.2 x)) =
              fun x ↦ g (φ q.1 x) * g (φ (q.2 - q.1) (φ q.1 x)) := by
            ext x; rw [← hφ.map_add, sub_add_cancel]
          rw [hfun]
          exact integral_comp_measurePreserving (hφ_mp q.1)
            (hg_meas.mul (hg_meas.comp (hφ_mp (q.2 - q.1)).measurable))
        · rw [abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
          have hfun : (fun x ↦ g (φ q.1 x) * g (φ q.2 x)) =
              fun x ↦ g (φ q.2 x) * g (φ (q.1 - q.2) (φ q.2 x)) := by
            ext x; rw [← hφ.map_add, sub_add_cancel, mul_comm]
          rw [hfun]
          exact integral_comp_measurePreserving (hφ_mp q.2)
            (hg_meas.mul (hg_meas.comp (hφ_mp (q.1 - q.2)).measurable))
      rw [hshift]
      exact (le_abs_self _).trans (hdec |q.2 - q.1| hge)
  have habs_sub_meas : Measurable fun q : ℝ × ℝ ↦ |q.2 - q.1| :=
    continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
  have hB₁_bd : ∀ q : ℝ × ℝ, ‖B₁ q‖ ≤ 4 * M ^ 2 := fun q ↦ by
    dsimp only [B₁]; split_ifs <;> simp [abs_of_nonneg, hM]
  have hB₂_bd : ∀ q : ℝ × ℝ, ‖B₂ q‖ ≤ D := fun q ↦ by
    dsimp only [B₂]; split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD.le (Real.rpow_nonneg (by linarith) _))]
      have hr : |q.2 - q.1| ^ (-κ) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h hκ_pos.le)
      nlinarith
    · simp [hD.le]
  have hB₁_int : Integrable B₁ (νT.prod νT) :=
    Integrable.of_bound (Measurable.ite (measurableSet_lt habs_sub_meas measurable_const)
      measurable_const measurable_const).aestronglyMeasurable (4 * M ^ 2)
      (Eventually.of_forall hB₁_bd)
  have hB₂_int : Integrable B₂ (νT.prod νT) :=
    Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const habs_sub_meas)
      (measurable_const.mul (habs_sub_meas.pow_const (-κ))) measurable_const).aestronglyMeasurable
      D (Eventually.of_forall hB₂_bd)
  have hstep1 : (∫ q : ℝ × ℝ, ∫ x, g (φ q.1 x) * g (φ q.2 x) ∂μ ∂(νT.prod νT)) ≤
      (∫ q : ℝ × ℝ, B₁ q ∂(νT.prod νT)) + ∫ q : ℝ × ℝ, B₂ q ∂(νT.prod νT) := by
    rw [← integral_add hB₁_int hB₂_int]
    exact integral_mono hF_int.integral_prod_right (hB₁_int.add hB₂_int) hcorr_bd
  have hpiece1 : ∫ q : ℝ × ℝ, B₁ q ∂(νT.prod νT) ≤ 8 * M ^ 2 * T ^ (2 - κ) := by
    rw [integral_prod B₁ hB₁_int]
    have hslice : ∀ s : ℝ, ∫ u in Set.Ioc 0 T, B₁ (s, u) ≤ 8 * M ^ 2 := fun s ↦ by
      have hm : Measurable fun u : ℝ ↦ B₁ (s, u) :=
        Measurable.ite
          (measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
            measurable_const) measurable_const measurable_const
      have hint_s : Integrable (fun u ↦ B₁ (s, u)) νT :=
        Integrable.of_bound hm.aestronglyMeasurable (4 * M ^ 2)
          (Eventually.of_forall fun u ↦ hB₁_bd (s, u))
      have hint_ind : Integrable ((Set.Ioo (s - 1) (s + 1)).indicator (fun _ ↦ 4 * M ^ 2)) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
      calc ∫ u in Set.Ioc 0 T, B₁ (s, u)
          ≤ ∫ u in Set.Ioc 0 T, (Set.Ioo (s - 1) (s + 1)).indicator (fun _ ↦ 4 * M ^ 2) u :=
            integral_mono hint_s hint_ind.integrableOn fun u ↦ by
              dsimp only [B₁]; split_ifs with hu
              · rw [abs_sub_lt_iff] at hu
                have hmem : u ∈ Set.Ioo (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
                rw [Set.indicator_of_mem hmem]
              · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) u
        _ ≤ ∫ u : ℝ, (Set.Ioo (s - 1) (s + 1)).indicator (fun _ ↦ 4 * M ^ 2) u :=
            setIntegral_le_integral hint_ind
              (Eventually.of_forall fun u ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) u)
        _ = 8 * M ^ 2 := by
            rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioo_of_le (by linarith)]; ring
    have hT_le : T ≤ T ^ (2 - κ) := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ (2 - κ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    calc ∫ s in Set.Ioc 0 T, ∫ u in Set.Ioc 0 T, B₁ (s, u)
        ≤ ∫ _ in Set.Ioc 0 T, 8 * M ^ 2 := integral_mono hB₁_int.integral_prod_left
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hslice
      _ = 8 * M ^ 2 * T := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), sub_zero]
          ring
      _ ≤ 8 * M ^ 2 * T ^ (2 - κ) := mul_le_mul_of_nonneg_left hT_le (by positivity)
  have hpiece2 : ∫ q : ℝ × ℝ, B₂ q ∂(νT.prod νT) ≤
      (2 * D / ((1 - κ) * (2 - κ))) * T ^ (2 - κ) := by
    rw [integral_prod B₂ hB₂_int]
    have hslice : ∀ s ∈ Set.Ioc 0 T,
        ∫ u in Set.Ioc 0 T, B₂ (s, u) ≤ (D / (1 - κ)) * (s ^ (1 - κ) + (T - s) ^ (1 - κ)) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hsT : s ≤ T := hs.2
      have hm_abs : Measurable fun u : ℝ ↦ |u - s| :=
        continuous_abs.measurable.comp (measurable_id.sub measurable_const)
      have hint_s : IntegrableOn (fun u ↦ B₂ (s, u)) (Set.Ioc 0 T) volume :=
        Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const hm_abs)
          (measurable_const.mul (hm_abs.pow_const (-κ))) measurable_const).aestronglyMeasurable D
          (Eventually.of_forall fun u ↦ hB₂_bd (s, u))
      rw [← Set.Ioc_union_Ioc_eq_Ioc hs0 hsT, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hint_s.mono_set (Set.Ioc_subset_Ioc_right hsT))
        (hint_s.mono_set (Set.Ioc_subset_Ioc_left hs0))]
      have hleft : ∫ u in Set.Ioc 0 s, B₂ (s, u) ≤ (D / (1 - κ)) * s ^ (1 - κ) := by
        have hint_pow : IntervalIntegrable (fun v : ℝ ↦ D * v ^ (-κ)) volume 0 s :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -κ)).const_mul D
        rw [← integral_rpow_neg_kappa_le hκ_lt,
          ← show ∫ u in (0 : ℝ)..s, D * (s - u) ^ (-κ) = ∫ v in (0 : ℝ)..s, D * v ^ (-κ) by
            simpa using intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ D * v ^ (-κ)) s
              (a := (0 : ℝ)) (b := s),
          intervalIntegral.integral_of_le hs0]
        refine setIntegral_mono_on (hint_s.mono_set (Set.Ioc_subset_Ioc_right hsT))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).1
            (by simpa [sub_zero, sub_self] using (hint_pow.comp_sub_left s).symm))
          measurableSet_Ioc fun u hu ↦ ?_
        dsimp only [B₂]; have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2
        split_ifs
        · rw [abs_sub_comm, abs_of_nonneg hsu]
        · exact mul_nonneg hD.le (Real.rpow_nonneg hsu _)
      have hright : ∫ u in Set.Ioc s T, B₂ (s, u) ≤ (D / (1 - κ)) * (T - s) ^ (1 - κ) := by
        have hint_pow : IntervalIntegrable (fun v : ℝ ↦ D * v ^ (-κ)) volume 0 (T - s) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -κ)).const_mul D
        rw [← integral_rpow_neg_kappa_le hκ_lt,
          ← show ∫ u in s..T, D * (u - s) ^ (-κ) = ∫ v in (0 : ℝ)..(T - s), D * v ^ (-κ) by
            simpa using intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ D * v ^ (-κ)) s
              (a := s) (b := T),
          intervalIntegral.integral_of_le hsT]
        refine setIntegral_mono_on (hint_s.mono_set (Set.Ioc_subset_Ioc_left hs0))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).1
            (by simpa [sub_self, sub_add_cancel] using hint_pow.comp_sub_right s))
          measurableSet_Ioc fun u hu ↦ ?_
        dsimp only [B₂]; have hus : 0 ≤ u - s := sub_nonneg.mpr hu.1.le
        split_ifs
        · rw [abs_of_nonneg hus]
        · exact mul_nonneg hD.le (Real.rpow_nonneg hus _)
      linarith
    have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - κ)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (1 - κ)) volume 0 T := by
      simpa [sub_zero, sub_self] using (h1.comp_sub_left T).symm
    have heval_rhs : ∫ s in Set.Ioc 0 T,
        (D / (1 - κ)) * (s ^ (1 - κ) + (T - s) ^ (1 - κ)) =
        (2 * D / ((1 - κ) * (2 - κ))) * T ^ (2 - κ) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
        show ∫ s in (0 : ℝ)..T, (T - s) ^ (1 - κ) = ∫ s in (0 : ℝ)..T, s ^ (1 - κ) by
          simpa using intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (1 - κ)) T
            (a := (0 : ℝ)) (b := T),
        integral_rpow (Or.inl (by linarith : -1 < 1 - κ)), Real.zero_rpow (by linarith), sub_zero,
        show 1 - κ + 1 = 2 - κ by ring]
      have h1ne : (1 - κ) ≠ 0 := by linarith
      have h2ne : (2 - κ) ≠ 0 := by linarith
      field_simp [h1ne, h2ne]
      ring
    calc ∫ s in Set.Ioc 0 T, ∫ u in Set.Ioc 0 T, B₂ (s, u)
        ≤ ∫ s in Set.Ioc 0 T, (D / (1 - κ)) * (s ^ (1 - κ) + (T - s) ^ (1 - κ)) :=
          setIntegral_mono_on hB₂_int.integral_prod_left
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
              ((h1.add h2).const_mul (D / (1 - κ)))) measurableSet_Ioc hslice
      _ = (2 * D / ((1 - κ) * (2 - κ))) * T ^ (2 - κ) := heval_rhs
  linarith

private lemma ae_not_mem_of_tsum_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : ℕ → Set X} (hsum : (∑' n : ℕ, μ (E n)) ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  have h1 : ∀ᵐ x ∂μ, x ∉ limsup E atTop :=
    ae_iff.2 (by simpa using measure_limsup_atTop_eq_zero hsum)
  filter_upwards [h1] with x hx
  simpa [Filter.limsup_eq_iInf_iSup_of_nat, Set.mem_iInter, Set.mem_iUnion,
    Filter.eventually_atTop] using hx

/-- Almost-everywhere Borel–Cantelli Hölder bound for the time-change cocycle $\xi(x, t)$:
if $\mu$ is a $\varphi$-invariant probability measure, $\tau \in \mathbf{K}(X)$ with
$\int_X \tau\,\mathrm{d}\mu = 1$, then there exists $\eta \in (0, 1)$ such that for
$\mu$-a.e. $x \in X$, eventually as $|t| \to \infty$, $|\xi(x, t) - t| \le |t|^{1 - \eta}$. -/
theorem ae_eventually_abs_timeChangeCocycle_sub_le_rpow [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ : X → ℝ} (hτ : MemRatnerClassK φ μ τ) (hτ_one : ∫ x, τ x ∂μ = 1) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂μ, ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| → |timeChangeCocycle φ τ x t - t| ≤ |t| ^ (1 - η) := by
  rcases hτ with ⟨hτ_meas, ⟨c₁, c₂, hc₁, hbd⟩, ⟨D, hD, κ₀, hκ₀, hdec₀⟩⟩
  set κ : ℝ := min κ₀ (1 / 2)
  have hκ_pos : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκ_lt : κ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdec : ∀ t : ℝ, 1 ≤ t →
      |∫ x, (τ x - ∫ y, τ y ∂μ) * (τ (φ t x) - ∫ y, τ y ∂μ) ∂μ| ≤ D * t ^ (-κ) := fun t ht ↦
    (hdec₀ t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (min_le_left _ _))) hD.le)
  set M : ℝ := max c₂ 1
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hbdM : ∀ x, |τ x| ≤ M := fun x ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hc₁ (hbd x).1)]
    exact (hbd x).2.trans (le_max_left _ _)
  set α : ℝ := 4 / κ
  set η : ℝ := κ / 8
  have hα_pos : 0 < α := div_pos (by norm_num) hκ_pos
  have hα_gt_one : 1 < α := by rw [show α = 4 / κ from rfl, one_lt_div hκ_pos]; linarith
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hκ_pos (by norm_num), by dsimp only [η]; linarith⟩
  refine ⟨η, hη_mem, ?_⟩
  let C : ℝ := 8 * M ^ 2 + 2 * D / ((1 - κ) * (2 - κ))
  have hC_pos : 0 < C := by
    have h2 : 0 < 2 * D / ((1 - κ) * (2 - κ)) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    nlinarith [sq_nonneg M]
  let tseq : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ α
  have htseq_ge_one : ∀ n : ℕ, 1 ≤ tseq n := fun n ↦
    Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) hα_pos.le
  let Epos : ℕ → Set X := fun n ↦ {x : X | (1 / 4 : ℝ) * (tseq n) ^ (1 - η) <
    |timeChangeCocycle φ τ x (tseq n) - tseq n|}
  let Eneg : ℕ → Set X := fun n ↦ {x : X | (1 / 4 : ℝ) * (tseq n) ^ (1 - η) <
    |timeChangeCocycle φ τ x (-(tseq n)) + tseq n|}
  have hvar_pos : ∀ n : ℕ,
      ∫ x, (timeChangeCocycle φ τ x (tseq n) - tseq n) ^ 2 ∂μ ≤ C * (tseq n) ^ (2 - κ) := fun n ↦ by
    simpa [hτ_one, mul_one, C] using integral_sq_timeChangeCocycle_sub_le hφ hφ_meas hφ_mp
      hτ_meas hbdM hM hD hκ_pos hκ_lt hdec (htseq_ge_one n)
  have hvar_neg : ∀ n : ℕ,
      ∫ x, (timeChangeCocycle φ τ x (-(tseq n)) + tseq n) ^ 2 ∂μ ≤ C * (tseq n) ^ (2 - κ) := by
    intro n
    have hfun : (fun x ↦ (timeChangeCocycle φ τ x (-(tseq n)) + tseq n) ^ 2) =
        fun x ↦ (timeChangeCocycle φ τ (φ (-(tseq n)) x) (tseq n) - tseq n) ^ 2 := by
      ext x
      have hm : Measurable fun u ↦ τ (φ u (φ (-(tseq n)) x)) :=
        hτ_meas.comp (hφ_meas.comp (measurable_id.prodMk measurable_const))
      have hneg := timeChangeCocycle_neg_apply hφ τ (φ (-(tseq n)) x) (tseq n)
        (intervalIntegrable_of_abs_le hm (fun _ ↦ hbdM _) 0 (tseq n))
      rw [hφ.map_neg_cancel_right] at hneg
      rw [show timeChangeCocycle φ τ x (-(tseq n)) + tseq n =
        -(timeChangeCocycle φ τ (φ (-(tseq n)) x) (tseq n) - tseq n) by linarith, neg_sq]
    have hcomp := integral_comp_measurePreserving (hφ_mp (-(tseq n)))
      (f := fun y ↦ (timeChangeCocycle φ τ y (tseq n) - tseq n) ^ 2)
      (((measurable_timeChangeCocycle hφ_meas hτ_meas (tseq n)).sub measurable_const).pow_const 2)
    rw [hfun, hcomp]
    exact hvar_pos n
  have hcheb : ∀ (f : X → ℝ) (n : ℕ), Measurable f → (∀ x, |f x| ≤ (M + 1) * tseq n) →
      (∫ x, f x ^ 2 ∂μ ≤ C * (tseq n) ^ (2 - κ)) →
      μ {x : X | (1 / 4 : ℝ) * (tseq n) ^ (1 - η) < |f x|} ≤
        ENNReal.ofReal (16 * C * ((n + 1 : ℕ) : ℝ) ^ (-3 : ℝ)) := by
    intro f n hf_meas hf_bd hvar
    set a := (1 / 4 : ℝ) * (tseq n) ^ (1 - η)
    have ht_pos : 0 < tseq n := lt_of_lt_of_le zero_lt_one (htseq_ge_one n)
    have ha_pos : 0 < a := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht_pos _)
    have hsq_int : Integrable (fun x ↦ f x ^ 2) μ :=
      Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (((M + 1) * tseq n) ^ 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd x) 2)
    have hmarkov : a ^ 2 * (μ {x : X | a < |f x|}).toReal ≤ ∫ x, f x ^ 2 ∂μ := by
      calc a ^ 2 * (μ {x : X | a < |f x|}).toReal
          = ∫ _ in {x : X | a < |f x|}, a ^ 2 ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ x in {x : X | a < |f x|}, f x ^ 2 ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hsq_int.integrableOn
              (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_meas))
              fun x hx ↦ by
                have hx' : a < |f x| := hx
                calc a ^ 2 ≤ |f x| ^ 2 := pow_le_pow_left₀ ha_pos.le hx'.le 2
                  _ = f x ^ 2 := sq_abs (f x)
        _ ≤ ∫ x, f x ^ 2 ∂μ :=
            setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hreal_le : (μ {x : X | a < |f x|}).toReal ≤ 16 * C * ((n + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
      have hdiv := (le_div_iff₀' (sq_pos_of_pos ha_pos)).2 (hmarkov.trans hvar)
      have ha_sq : a ^ 2 = (1 / 16 : ℝ) * (tseq n) ^ (2 - 2 * η) := by
        dsimp only [a]
        rw [mul_pow, ← Real.rpow_natCast ((tseq n) ^ (1 - η)) 2, ← Real.rpow_mul ht_pos.le]
        ring_nf
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hpow_div : (tseq n) ^ (2 - κ) / (tseq n) ^ (2 - 2 * η) =
          ((n + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_sub ht_pos]
        dsimp only [tseq]
        rw [← Real.rpow_mul hn_pos.le]
        congr 1; dsimp only [α, η]; field_simp [hκ_pos.ne']; ring
      have hsimp : (C * (tseq n) ^ (2 - κ)) / a ^ 2 = 16 * C * ((n + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
        rw [ha_sq, ← hpow_div]; ring
      rwa [hsimp] at hdiv
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsum_ne_top : (∑' n : ℕ, ENNReal.ofReal (16 * C * ((n + 1 : ℕ) : ℝ) ^ (-3 : ℝ))) ≠ ∞ := by
    have hs : Summable fun n : ℕ ↦ 16 * C * ((n + 1 : ℕ) : ℝ) ^ (-3 : ℝ) :=
      ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))).mul_left (16 * C)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hEpos_sum : (∑' n : ℕ, μ (Epos n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum_ne_top (tsum_le_tsum fun n ↦ ?_)
    refine hcheb (fun x ↦ timeChangeCocycle φ τ x (tseq n) - tseq n) n
      ((measurable_timeChangeCocycle hφ_meas hτ_meas (tseq n)).sub measurable_const) (fun x ↦ ?_)
      (hvar_pos n)
    have ht0 : 0 ≤ tseq n := le_trans zero_le_one (htseq_ge_one n)
    have hxi := abs_timeChangeCocycle_sub_le_mul hφ_meas hτ_meas hbdM x ht0
    rw [timeChangeCocycle_zero, sub_zero, sub_zero] at hxi
    calc |timeChangeCocycle φ τ x (tseq n) - tseq n|
        ≤ |timeChangeCocycle φ τ x (tseq n)| + |tseq n| := abs_sub _ _
      _ ≤ M * tseq n + tseq n := add_le_add hxi (by rw [abs_of_nonneg ht0])
      _ = (M + 1) * tseq n := by ring
  have hEneg_sum : (∑' n : ℕ, μ (Eneg n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum_ne_top (tsum_le_tsum fun n ↦ ?_)
    refine hcheb (fun x ↦ timeChangeCocycle φ τ x (-(tseq n)) + tseq n) n
      ((measurable_timeChangeCocycle hφ_meas hτ_meas (-(tseq n))).add measurable_const) (fun x ↦ ?_)
      (hvar_neg n)
    have ht0 : 0 ≤ tseq n := le_trans zero_le_one (htseq_ge_one n)
    have hxi := abs_timeChangeCocycle_sub_le_mul hφ_meas hτ_meas hbdM x (neg_nonpos.mpr ht0)
    rw [timeChangeCocycle_zero, zero_sub, zero_sub, abs_neg, neg_neg] at hxi
    calc |timeChangeCocycle φ τ x (-(tseq n)) + tseq n|
        ≤ |timeChangeCocycle φ τ x (-(tseq n))| + |tseq n| := abs_add_le _ _
      _ ≤ M * tseq n + tseq n := add_le_add hxi (by rw [abs_of_nonneg ht0])
      _ = (M + 1) * tseq n := by ring
  have hgap_event : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      (M + 1) * (tseq (n + 1) - tseq n) ≤ (1 / 2 : ℝ) * (tseq n) ^ (1 - η) := by
    let K : ℝ := (M + 1) * α * (2 : ℝ) ^ (α - 1)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * K) ^ 2)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiff_le : tseq (n + 1) - tseq n ≤
        α * (2 : ℝ) ^ (α - 1) * ((n + 1 : ℕ) : ℝ) ^ (α - 1) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z : ℝ ↦ z ^ α) (f' := fun y : ℝ ↦ α * y ^ (α - 1))
        (s := Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ))
        (fun y hy ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le hn1_pos hy.1).ne')).hasDerivWithinAt)
        (fun y hy ↦ by
          have hy_pos : 0 < y := lt_of_lt_of_le hn1_pos hy.1
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα_pos.le (Real.rpow_nonneg hy_pos.le _))]
          calc α * y ^ (α - 1)
              ≤ α * (2 * ((n + 1 : ℕ) : ℝ)) ^ (α - 1) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hy_pos.le (hy.2.trans hn2_le) (by linarith)) hα_pos.le
            _ = α * (2 : ℝ) ^ (α - 1) * ((n + 1 : ℕ) : ℝ) ^ (α - 1) := by
                rw [Real.mul_rpow (by norm_num) hn1_pos.le]; ring)
        (convex_Icc _ _) (Set.left_mem_Icc.2 (by push_cast; linarith))
        (Set.right_mem_Icc.2 (by push_cast; linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hmvt
      exact (le_abs_self _).trans hmvt
    have hpow_eq : (tseq n) ^ (1 - η) =
        ((n + 1 : ℕ) : ℝ) ^ (α - 1) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [tseq]
      rw [← Real.rpow_mul hn1_pos.le, ← Real.rpow_add hn1_pos]
      congr 1; dsimp only [α, η]; field_simp [hκ_pos.ne']; ring
    have hsqrt_ge : 2 * K ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hcast : (N₁ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hn (Nat.le_succ n)
      calc 2 * K = ((2 * K) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (2 * K) 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (α - 1) := Real.rpow_nonneg hn1_pos.le _
    calc (M + 1) * (tseq (n + 1) - tseq n)
        ≤ K * ((n + 1 : ℕ) : ℝ) ^ (α - 1) := by
          have := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ M + 1)
          dsimp only [K]; linarith
      _ ≤ (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (α - 1) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
          nlinarith
      _ = (1 / 2 : ℝ) * (tseq n) ^ (1 - η) := by rw [hpow_eq]
  rcases hgap_event with ⟨N₁, hgap⟩
  filter_upwards [ae_not_mem_of_tsum_ne_top hEpos_sum, ae_not_mem_of_tsum_ne_top hEneg_sum]
    with x hx_pos hx_neg
  rcases Filter.eventually_atTop.1 hx_pos with ⟨N₂, hN₂⟩
  rcases Filter.eventually_atTop.1 hx_neg with ⟨N₃, hN₃⟩
  set N₀ := max N₁ (max N₂ N₃)
  refine ⟨tseq N₀, htseq_ge_one N₀, fun t ht ↦ ?_⟩
  have hex_n : ∃ n : ℕ, N₀ ≤ n ∧ tseq n ≤ |t| ∧ |t| ≤ tseq (n + 1) := by
    have htend : Tendsto tseq atTop atTop :=
      (tendsto_rpow_atTop hα_pos).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    obtain ⟨m, hm⟩ := (htend.eventually_ge_atTop |t|).exists
    have hmon : StrictMono tseq := fun a b hab ↦
      Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1) hα_pos
    have hN₀_le_m : N₀ ≤ m := by
      by_contra hlt; linarith [hmon (Nat.lt_of_not_ge hlt)]
    let S := Finset.filter (fun k ↦ tseq k ≤ |t|) (Finset.range (m + 1))
    have hN₀_mem : N₀ ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hN₀_le_m), ht⟩
    let n := S.max' ⟨N₀, hN₀_mem⟩
    have hn_mem := Finset.max'_mem S ⟨N₀, hN₀_mem⟩
    refine ⟨n, Finset.le_max' S N₀ hN₀_mem, (Finset.mem_filter.1 hn_mem).2, ?_⟩
    by_cases hnm : n = m
    · rw [hnm]; exact hm.trans (hmon (Nat.lt_succ_self m)).le
    · have hlt_m : n < m := lt_of_le_of_ne
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hn_mem).1)) hnm
      by_contra hgt
      have hle_max := Finset.le_max' S (n + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_lt_succ hlt_m), le_of_not_ge hgt⟩)
      omega
  rcases hex_n with ⟨n, hn_ge, htn_le, hle_tn1⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  have htn_pos : 0 < tseq n := lt_of_lt_of_le zero_lt_one (htseq_ge_one n)
  have hpow_mono : (tseq n) ^ (1 - η) ≤ |t| ^ (1 - η) :=
    Real.rpow_le_rpow htn_pos.le htn_le (by linarith [hη_mem.2])
  have hpow_nonneg : 0 ≤ (tseq n) ^ (1 - η) := Real.rpow_nonneg htn_pos.le _
  have hgap_n := hgap n hn1
  rcases le_total 0 t with ht_nonneg | ht_nonpos
  · rw [abs_of_nonneg ht_nonneg] at htn_le hle_tn1 hpow_mono ⊢
    have hgrid : |timeChangeCocycle φ τ x (tseq n) - tseq n| ≤ (1 / 4 : ℝ) * (tseq n) ^ (1 - η) :=
      not_lt.mp (hN₂ n hn2)
    have hxi_inc := abs_timeChangeCocycle_sub_le_mul hφ_meas hτ_meas hbdM x htn_le
    have htri : |timeChangeCocycle φ τ x t - t| ≤
        |timeChangeCocycle φ τ x (tseq n) - tseq n| +
          |timeChangeCocycle φ τ x t - timeChangeCocycle φ τ x (tseq n)| + (t - tseq n) := by
      have heq : timeChangeCocycle φ τ x t - t =
          ((timeChangeCocycle φ τ x (tseq n) - tseq n) +
            (timeChangeCocycle φ τ x t - timeChangeCocycle φ τ x (tseq n))) - (t - tseq n) := by
        ring
      rw [heq]
      have h1 := abs_sub ((timeChangeCocycle φ τ x (tseq n) - tseq n) +
        (timeChangeCocycle φ τ x t - timeChangeCocycle φ τ x (tseq n))) (t - tseq n)
      have h2 := abs_add_le (timeChangeCocycle φ τ x (tseq n) - tseq n)
        (timeChangeCocycle φ τ x t - timeChangeCocycle φ τ x (tseq n))
      rw [abs_of_nonneg (sub_nonneg.mpr htn_le)] at h1
      linarith
    nlinarith
  · rw [abs_of_nonpos ht_nonpos] at htn_le hle_tn1 hpow_mono ⊢
    have hgrid : |timeChangeCocycle φ τ x (-(tseq n)) + tseq n| ≤
        (1 / 4 : ℝ) * (tseq n) ^ (1 - η) := not_lt.mp (hN₃ n hn3)
    have hxi_inc :=
      abs_timeChangeCocycle_sub_le_mul hφ_meas hτ_meas hbdM x (by linarith : t ≤ -(tseq n))
    have htri : |timeChangeCocycle φ τ x t - t| ≤
        |timeChangeCocycle φ τ x (-(tseq n)) + tseq n| +
          |timeChangeCocycle φ τ x (-(tseq n)) - timeChangeCocycle φ τ x t| + (-(tseq n) - t) := by
      have heq : timeChangeCocycle φ τ x t - t =
          ((timeChangeCocycle φ τ x (-(tseq n)) + tseq n) -
            (timeChangeCocycle φ τ x (-(tseq n)) - timeChangeCocycle φ τ x t)) -
              (t + tseq n) := by ring
      rw [heq]
      have h1 := abs_sub ((timeChangeCocycle φ τ x (-(tseq n)) + tseq n) -
        (timeChangeCocycle φ τ x (-(tseq n)) - timeChangeCocycle φ τ x t)) (t + tseq n)
      have h2 := abs_sub (timeChangeCocycle φ τ x (-(tseq n)) + tseq n)
        (timeChangeCocycle φ τ x (-(tseq n)) - timeChangeCocycle φ τ x t)
      rw [abs_of_nonpos (by linarith : t + tseq n ≤ 0)] at h1
      linarith
    nlinarith

/-- Almost-everywhere Hölder bound for the inverse reparametrization cocycle $z(x, t)$:
if $\tau \in \mathbf{K}(X)$ is orbit-continuous with $\int_X \tau\,\mathrm{d}\mu = 1$, then
there exists $\eta \in (0, 1)$ such that for $\mu$-a.e. $x \in X$, eventually as
$|t| \to \infty$, $|z(x, t) - t| \le |t|^{1 - \eta}$. -/
theorem ae_eventually_abs_reparamCocycle_sub_le_rpow [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ : X → ℝ} (hτ : MemRatnerClassK φ μ τ) (hτ_one : ∫ x, τ x ∂μ = 1)
    (hcont : ∀ x, Continuous fun u ↦ τ (φ u x)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂μ, ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| → |reparamCocycle φ τ x t - t| ≤ |t| ^ (1 - η) := by
  obtain ⟨η₀, hη₀_mem, hae⟩ :=
    ae_eventually_abs_timeChangeCocycle_sub_le_rpow hφ hφ_meas hφ_mp hτ hτ_one
  rcases hτ with ⟨_, ⟨c₁, c₂, hc₁, hbd⟩, _⟩
  have hlow : ∀ y, c₁ ≤ τ y := fun y ↦ (hbd y).1
  have hhigh : ∀ y, τ y ≤ c₂ := fun y ↦ (hbd y).2
  have hnonempty : Nonempty X := by
    by_contra h
    have hE : IsEmpty X := not_nonempty_iff.1 h
    have h1 := measure_univ (μ := μ)
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
    exact zero_ne_one h1
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ ((hlow (Classical.arbitrary X)).trans (hhigh _))
  refine ⟨η₀ / 2, ⟨by linarith [hη₀_mem.1], by linarith [hη₀_mem.2]⟩, ?_⟩
  let K : ℝ := max 1 ((1 / c₁) ^ (1 - η₀))
  have hK_ge_one : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  filter_upwards [hae] with x hx
  rcases hx with ⟨T₁, -, hx_bd⟩
  let T₀ : ℝ := max (max 1 (c₂ * T₁)) (K ^ (2 / η₀))
  refine ⟨T₀, le_trans (le_max_left 1 (c₂ * T₁)) (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_ge_one : 1 ≤ |t| := le_trans (le_trans (le_max_left 1 (c₂ * T₁)) (le_max_left _ _)) ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht_ge_one
  set s := reparamCocycle φ τ x t
  have hxi_s : timeChangeCocycle φ τ x s = t :=
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x (hcont x) t
  have hlip : |t| / c₂ ≤ |s| ∧ |s| ≤ |t| / c₁ := by
    have hz0 := reparamCocycle_zero φ hc₁ hlow x (hcont x)
    rcases le_total 0 t with ht0 | ht0
    · have hs0 : 0 ≤ s := by
        simpa [hz0] using (strictMono_reparamCocycle φ hc₁ hlow hhigh x (hcont x)).monotone ht0
      have hb := reparamCocycle_lipschitz_bounds φ hc₁ hlow hhigh x (hcont x) ht0
      rw [hz0, sub_zero, sub_zero] at hb
      rwa [abs_of_nonneg ht0, abs_of_nonneg hs0]
    · have hs0 : s ≤ 0 := by
        simpa [hz0] using (strictMono_reparamCocycle φ hc₁ hlow hhigh x (hcont x)).monotone ht0
      have hb := reparamCocycle_lipschitz_bounds φ hc₁ hlow hhigh x (hcont x) ht0
      rw [hz0, zero_sub, zero_sub] at hb
      rw [abs_of_nonpos ht0, abs_of_nonpos hs0]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hs_ge : T₁ ≤ |s| := by
    have ht_ge : c₂ * T₁ ≤ |t| := le_trans (le_trans (le_max_right 1 _) (le_max_left _ _)) ht
    exact ((le_div_iff₀ hc₂).2 (by linarith)).trans hlip.1
  have hxi_err : |t - s| ≤ |s| ^ (1 - η₀) := by
    simpa [hxi_s] using hx_bd s hs_ge
  have hK_le : K ≤ |t| ^ (η₀ / 2) := by
    have ht_K : K ^ (2 / η₀) ≤ |t| := le_trans (le_max_right _ _) ht
    have hη_pos : 0 < η₀ := hη₀_mem.1
    calc K = (K ^ (2 / η₀)) ^ (η₀ / 2) := by
          rw [← Real.rpow_mul hK_pos.le]
          have hmul : (2 / η₀) * (η₀ / 2) = 1 := by field_simp [hη_pos.ne']
          rw [hmul, Real.rpow_one]
      _ ≤ |t| ^ (η₀ / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) ht_K (by linarith)
  rw [abs_sub_comm]
  calc |t - s|
      ≤ |s| ^ (1 - η₀) := hxi_err
    _ ≤ (|t| / c₁) ^ (1 - η₀) :=
        Real.rpow_le_rpow (abs_nonneg s) hlip.2 (by linarith [hη₀_mem.2])
    _ = (1 / c₁) ^ (1 - η₀) * |t| ^ (1 - η₀) := by
        rw [div_eq_mul_inv, one_div, mul_comm, Real.mul_rpow (by positivity) (abs_nonneg t)]
    _ ≤ K * |t| ^ (1 - η₀) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg t) _)
    _ ≤ |t| ^ (η₀ / 2) * |t| ^ (1 - η₀) :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (abs_nonneg t) _)
    _ = |t| ^ (1 - η₀ / 2) := by
        rw [← Real.rpow_add ht_pos]
        congr 1
        ring

/-- Uniform high-measure Hölder bound for the reparametrization cocycle $z(x, t)$:
for every $\delta > 0$, there exist $T_0 \ge 1$ and a measurable set $K \subseteq X$ with
$\mu_{\mathrm{real}}(K) > 1 - \delta$ such that $|z(x, t) - t| \le |t|^{1 - \eta}$ for all
$x \in K$ and all $t \in \mathbb{R}$ with $|t| \ge T_0$. -/
theorem exists_measurableSet_measureReal_gt_abs_reparamCocycle_sub_le_rpow [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ : X → ℝ} (hτ : MemRatnerClassK φ μ τ) (hτ_one : ∫ x, τ x ∂μ = 1)
    (hcont : ∀ x, Continuous fun u ↦ τ (φ u x)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
      ∃ (K : Set X) (T₀ : ℝ), MeasurableSet K ∧ 1 - δ < μ.real K ∧ 1 ≤ T₀ ∧
        ∀ x ∈ K, ∀ t : ℝ, T₀ ≤ |t| → |reparamCocycle φ τ x t - t| ≤ |t| ^ (1 - η) := by
  obtain ⟨η, hη_mem, hae⟩ :=
    ae_eventually_abs_reparamCocycle_sub_le_rpow hφ hφ_meas hφ_mp hτ hτ_one hcont
  rcases hτ with ⟨hτ_meas, ⟨c₁, c₂, hc₁, hbd⟩, _⟩
  have hlow : ∀ y, c₁ ≤ τ y := fun y ↦ (hbd y).1
  have hhigh : ∀ y, τ y ≤ c₂ := fun y ↦ (hbd y).2
  refine ⟨η, hη_mem, fun δ hδ ↦ ?_⟩
  let Kset : ℕ → Set X := fun N ↦
    ⋂ (q : ℚ) (_ : ((N + 1 : ℕ) : ℝ) ≤ |(q : ℝ)|),
      {x : X | |reparamCocycle φ τ x (q : ℝ) - (q : ℝ)| ≤ |(q : ℝ)| ^ (1 - η)}
  have hK_meas : ∀ N : ℕ, MeasurableSet (Kset N) := fun N ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le
        (continuous_abs.measurable.comp
          ((measurable_reparamCocycle hc₁ hlow hhigh hcont hφ_meas hτ_meas (q : ℝ)).sub
            measurable_const))
        measurable_const
  have hK_mono : Monotone Kset := by
    intro N M hNM x hx
    simp only [Kset, Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    intro q hq
    exact hx q (le_trans (by exact_mod_cast Nat.add_le_add_right hNM 1) hq)
  have hK_union_ae : ∀ᵐ x ∂μ, x ∈ ⋃ N : ℕ, Kset N := by
    filter_upwards [hae] with x hx
    rcases hx with ⟨T₀, _, hx_bd⟩
    obtain ⟨N, hN⟩ := exists_nat_gt T₀
    refine Set.mem_iUnion.2 ⟨N, ?_⟩
    simp only [Kset, Set.mem_iInter, Set.mem_ofPred_eq]
    intro q hq
    have hT₀_le : T₀ ≤ |(q : ℝ)| := by
      have : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      linarith
    exact hx_bd (q : ℝ) hT₀_le
  have hμ_union : μ (⋃ N : ℕ, Kset N) = 1 := by
    rw [← measure_univ (μ := μ)]
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    have hcompl_zero : μ (⋃ N : ℕ, Kset N)ᶜ = 0 := ae_iff.1 hK_union_ae
    have hmeas_u : MeasurableSet (⋃ N : ℕ, Kset N) := MeasurableSet.iUnion hK_meas
    have hsum : μ (⋃ N : ℕ, Kset N) + μ (⋃ N : ℕ, Kset N)ᶜ = μ Set.univ := by
      rw [← measure_union disjoint_compl_right hmeas_u.compl, Set.union_compl_self]
    rw [hcompl_zero, add_zero] at hsum
    exact hsum.ge
  have htend : Tendsto (fun N : ℕ ↦ μ (Kset N)) atTop (𝓝 1) := by
    rw [← hμ_union]
    exact tendsto_measure_iUnion_atTop hK_mono
  have htend_real : Tendsto (fun N : ℕ ↦ μ.real (Kset N)) atTop (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).comp htend
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using h1
  obtain ⟨N, hN_gt⟩ := (htend_real.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))).exists
  refine ⟨Kset N, ((N + 1 : ℕ) : ℝ), hK_meas N, hN_gt, by exact_mod_cast Nat.succ_pos N,
    fun x hx t ht ↦ ?_⟩
  have hcont_lhs : Continuous fun u : ℝ ↦ |reparamCocycle φ τ x u - u| :=
    ((continuous_reparamCocycle φ hc₁ hlow hhigh x (hcont x)).sub continuous_id).abs
  have hcont_rhs : Continuous fun u : ℝ ↦ |u| ^ (1 - η) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hη_mem.2])
  have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hseq : ∃ q : ℕ → ℚ, Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) ∧
      ∀ n : ℕ, ((N + 1 : ℕ) : ℝ) ≤ |(q n : ℝ)| := by
    rcases le_total 0 t with ht0 | ht0
    · choose q hq using fun n : ℕ ↦ exists_rat_btwn (lt_add_of_pos_right t
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))))
      refine ⟨q, ?_, fun n ↦ ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add hinv_tend)
          (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)
      · rw [abs_of_nonneg (le_trans ht0 (hq n).1.le)]
        rw [abs_of_nonneg ht0] at ht
        linarith [(hq n).1]
    · choose q hq using fun n : ℕ ↦ exists_rat_btwn (sub_lt_self t
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))))
      refine ⟨q, ?_, fun n ↦ ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub hinv_tend)
          tendsto_const_nhds
          (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)
      · rw [abs_of_nonpos (le_trans (hq n).2.le ht0)]
        rw [abs_of_nonpos ht0] at ht
        linarith [(hq n).2]
  rcases hseq with ⟨q, hq_tend, hq_ge⟩
  refine le_of_tendsto_of_tendsto (hcont_lhs.continuousAt.tendsto.comp hq_tend)
    (hcont_rhs.continuousAt.tendsto.comp hq_tend) (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [Kset, Set.mem_iInter, Set.mem_ofPred_eq] at hx
  exact hx (q n) (hq_ge n)

end VarianceAndBorelCantelli

section LusinUniformContinuity

variable {X Y : Type*}

/-- **Lusin's theorem with uniform continuity on compact sets** (bridging
`TauCeti.MeasureTheory.Function.Lusin`): for a measurable map $\psi : X \to Y$ from a compact
uniform space with a weakly regular finite Borel measure into a second-countable uniform space,
for every $\varepsilon > 0$ there exists a compact measurable set $K \subseteq X$ with
$\mu(X \setminus K) < \varepsilon$ on which $\psi$ is uniformly continuous. -/
theorem exists_isCompact_measure_sdiff_lt_uniformContinuousOn
    [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [UniformSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {ψ : X → Y} (hψ : Measurable ψ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set X, IsCompact K ∧ MeasurableSet K ∧ μ (Set.univ \ K) < ε ∧
      UniformContinuousOn ψ K := by
  obtain ⟨F, -, hF_closed, hF_meas_lt, hF_cont⟩ :=
    hψ.exists_isClosed_measure_sdiff_lt_continuousOn (μ := μ) MeasurableSet.univ
      (measure_ne_top μ _) hε
  have hF_compact : IsCompact F := hF_closed.isCompact
  exact ⟨F, hF_compact, hF_closed.measurableSet, hF_meas_lt,
    hF_compact.uniformContinuousOn_of_continuous hF_cont⟩

/-- Probability-measure form of Lusin uniform continuity on compact sets: given $\delta > 0$,
there exists a compact measurable set $K \subseteq X$ with $\mu_{\mathrm{real}}(K) > 1 - \delta$
on which $\psi$ is uniformly continuous. -/
theorem exists_isCompact_measureReal_gt_uniformContinuousOn
    [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [UniformSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    {ψ : X → Y} (hψ : Measurable ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set X, IsCompact K ∧ MeasurableSet K ∧ 1 - δ < μ.real K ∧
      UniformContinuousOn ψ K := by
  obtain ⟨K, hK_comp, hK_meas, hK_lt, hK_uc⟩ :=
    exists_isCompact_measure_sdiff_lt_uniformContinuousOn (μ := μ) hψ
      (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨K, hK_comp, hK_meas, ?_, hK_uc⟩
  have hcompl : Set.univ \ K = Kᶜ := by ext x; simp
  rw [hcompl] at hK_lt
  have htoReal : μ.real Kᶜ < δ := by
    have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top μ Kᶜ) ENNReal.ofReal_ne_top).2 hK_lt
    rwa [ENNReal.toReal_ofReal hδ.le] at h1
  have hadd : μ.real K + μ.real Kᶜ = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top μ K) (measure_ne_top μ Kᶜ),
      ← measure_union disjoint_compl_right hK_meas.compl, Set.union_compl_self, measure_univ,
      ENNReal.toReal_one]
  linarith

end LusinUniformContinuity

end PaperLib.Dynamics
