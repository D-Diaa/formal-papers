module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.GradientFlow.Slope

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Quantitative Ekeland Principles, Smooth Palais–Smale Sequences, and Metric Slope Error Bounds

This module develops quantitative variational principles and metric slope error bounds on complete
metric spaces and real Banach and inner product spaces, building directly on Ekeland's variational
principle (`LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist`) and the metric
descending slope (`TauCeti.descendingSlope`):

1. **Global linear and quadratic metric error-bound predicates**: `HasGlobalLinearErrorBound φ c μ`
   and `HasGlobalQuadraticErrorBound φ c μ` assert nonemptiness of the sublevel set
   `{z | φ z ≤ c}` together with the global metric distance bounds
   `μ * Metric.infDist x {z | φ z ≤ c} ≤ max (φ x - c) 0` and
   `(μ / 2) * Metric.infDist x {z | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0`, equipped with complete
   definitional, `@[simp, grind =]`, projection, and monotonicity APIs.
2. **Two-parameter Ekeland localization and Banach Palais–Smale principle**:
   `exists_ekeland_two_param` and `exists_ekeland_two_param_iInf` establish joint localization
   `dist y x₀ ≤ r` and metric descending slope control `|∂φ|(y) ≤ ε / r` from `φ x₀ ≤ m + ε`;
   `exists_palais_smale_slope_seq` constructs minimizing Palais–Smale sequences with
   `φ (y n) → ⨅ z, φ z` and `|∂φ|(y n) → 0`; `exists_norm_fderiv_le_of_ekeland` and
   `iInf_norm_fderiv_eq_zero` specialize to Fréchet-differentiable functionals on real Banach
   spaces, yielding `⨅ y, ‖fderiv ℝ f y‖ = 0`.
3. **Azé–Corvellec–Ioffe metric slope error bound and exact Banach convex converse**:
   `hasGlobalLinearErrorBound_of_le_descendingSlope` proves that a uniform descending-slope lower
   bound `|∂φ|(x) ≥ μ` outside `{z | φ z ≤ c}` implies `HasGlobalLinearErrorBound φ c μ` on any
   nonempty complete metric space; `le_descendingSlope_of_hasGlobalLinearErrorBound_of_convexOn`
   proves the converse for convex functions on real normed spaces, yielding the exact equivalence
   `hasGlobalLinearErrorBound_iff_le_descendingSlope` on real Banach spaces.
4. **Łojasiewicz–Kurdyka slope inequality to global quadratic error bounds**:
   `hasGlobalQuadraticErrorBound_of_sqrt_le_descendingSlope` transforms the gradient/slope
   inequality `|∂φ|(x) ≥ √(2 μ (φ x - c))` via `z ↦ √(max (φ z - c) 0)` into
   `HasGlobalQuadraticErrorBound φ c μ`.
5. **Canonical Palais–Smale non-attainment and linear vs. quadratic separation witnesses**:
   `Real.exp` on `ℝ` satisfies `⨅ t, Real.exp t = 0` and `⨅ t, |deriv Real.exp t| = 0` without
   attaining a minimum (`not_isMinOn_exp`); `x ↦ ‖x‖` on any nontrivial real normed space has unit
   descending slope away from `0` and satisfies `HasGlobalLinearErrorBound` with `μ = 1` while
   failing `HasGlobalQuadraticErrorBound`; and `x ↦ ‖x‖ ^ 2 / 2` on any nontrivial real inner
   product space satisfies `HasGlobalQuadraticErrorBound` with `μ = 1` and descending slope `‖x‖`
   while failing `HasGlobalLinearErrorBound` for every `μ > 0`.

## Main declarations

- `VariationalAnalysis.HasGlobalLinearErrorBound`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_def`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_iff`,
  `VariationalAnalysis.HasGlobalLinearErrorBound.nonempty_sublevel`,
  `VariationalAnalysis.HasGlobalLinearErrorBound.mul_infDist_le`,
  `VariationalAnalysis.HasGlobalLinearErrorBound.mono_slope`: global linear metric error-bound
  predicate and API.
- `VariationalAnalysis.HasGlobalQuadraticErrorBound`,
  `VariationalAnalysis.hasGlobalQuadraticErrorBound_def`,
  `VariationalAnalysis.hasGlobalQuadraticErrorBound_iff`,
  `VariationalAnalysis.HasGlobalQuadraticErrorBound.nonempty_sublevel`,
  `VariationalAnalysis.HasGlobalQuadraticErrorBound.mul_infDist_sq_le`,
  `VariationalAnalysis.HasGlobalQuadraticErrorBound.mono_curvature`: global quadratic metric
  error-bound predicate and API.
- `VariationalAnalysis.exists_ekeland_two_param`,
  `VariationalAnalysis.exists_ekeland_two_param_iInf`,
  `VariationalAnalysis.exists_palais_smale_slope_seq`,
  `VariationalAnalysis.exists_norm_fderiv_le_of_ekeland`,
  `VariationalAnalysis.iInf_norm_fderiv_eq_zero`: two-parameter Ekeland variational principle and
  Banach Palais–Smale corollaries.
- `VariationalAnalysis.hasGlobalLinearErrorBound_of_le_descendingSlope`,
  `VariationalAnalysis.le_descendingSlope_of_hasGlobalLinearErrorBound_of_convexOn`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_iff_le_descendingSlope`: Azé–Corvellec–Ioffe
  metric slope error bound and Banach convex equivalence.
- `VariationalAnalysis.hasGlobalQuadraticErrorBound_of_sqrt_le_descendingSlope`:
  Łojasiewicz–Kurdyka slope inequality to global quadratic error bound.
- `VariationalAnalysis.iInf_exp_eq_zero`, `VariationalAnalysis.iInf_abs_deriv_exp_eq_zero`,
  `VariationalAnalysis.not_isMinOn_exp`, `VariationalAnalysis.descendingSlope_norm_eq_one`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_norm`,
  `VariationalAnalysis.not_hasGlobalQuadraticErrorBound_norm`,
  `VariationalAnalysis.hasGlobalQuadraticErrorBound_half_norm_sq`,
  `VariationalAnalysis.descendingSlope_half_norm_sq`,
  `VariationalAnalysis.not_hasGlobalLinearErrorBound_half_norm_sq`: concrete Palais–Smale and
  linear vs. quadratic error-bound separation witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace VariationalAnalysis

/-! ### Global Linear and Quadratic Metric Error-Bound Predicates -/

section ErrorBoundDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Global linear metric error bound for `φ : X → ℝ` at level `c` with slope modulus `μ`: the
sublevel set `{z : X | φ z ≤ c}` is nonempty and every `x : X` satisfies
`μ * Metric.infDist x {z : X | φ z ≤ c} ≤ max (φ x - c) 0`. Requiring nonemptiness of the sublevel
set guards against `Metric.infDist x ∅ = 0`. -/
def HasGlobalLinearErrorBound (φ : X → ℝ) (c μ : ℝ) : Prop :=
  {z : X | φ z ≤ c}.Nonempty ∧ ∀ x : X, μ * Metric.infDist x {z : X | φ z ≤ c} ≤ max (φ x - c) 0

/-- Definitional equality for `HasGlobalLinearErrorBound`. -/
theorem hasGlobalLinearErrorBound_def (φ : X → ℝ) (c μ : ℝ) :
    HasGlobalLinearErrorBound φ c μ =
      ({z : X | φ z ≤ c}.Nonempty ∧
        ∀ x : X, μ * Metric.infDist x {z : X | φ z ≤ c} ≤ max (φ x - c) 0) :=
  rfl

/-- Logical characterization of `HasGlobalLinearErrorBound` via sublevel nonemptiness and the
metric distance bound. -/
@[simp, grind =]
theorem hasGlobalLinearErrorBound_iff {φ : X → ℝ} {c μ : ℝ} :
    HasGlobalLinearErrorBound φ c μ ↔
      {z : X | φ z ≤ c}.Nonempty ∧
        ∀ x : X, μ * Metric.infDist x {z : X | φ z ≤ c} ≤ max (φ x - c) 0 :=
  Iff.rfl

/-- Extracts nonemptiness of the sublevel set `{z : X | φ z ≤ c}` from a global linear error
bound. -/
theorem HasGlobalLinearErrorBound.nonempty_sublevel {φ : X → ℝ} {c μ : ℝ}
    (h : HasGlobalLinearErrorBound φ c μ) : {z : X | φ z ≤ c}.Nonempty :=
  h.1

/-- Evaluates the global linear error bound `μ * Metric.infDist x {z | φ z ≤ c} ≤ max (φ x - c) 0`
at a point `x : X`. -/
theorem HasGlobalLinearErrorBound.mul_infDist_le {φ : X → ℝ} {c μ : ℝ}
    (h : HasGlobalLinearErrorBound φ c μ) (x : X) :
    μ * Metric.infDist x {z : X | φ z ≤ c} ≤ max (φ x - c) 0 :=
  h.2 x

/-- Monotonicity of `HasGlobalLinearErrorBound` under decreasing the slope modulus from `μ` to
`μ' ≤ μ`. -/
theorem HasGlobalLinearErrorBound.mono_slope {φ : X → ℝ} {c μ μ' : ℝ}
    (h : HasGlobalLinearErrorBound φ c μ) (hμ' : μ' ≤ μ) :
    HasGlobalLinearErrorBound φ c μ' :=
  ⟨h.1, fun x ↦ (mul_le_mul_of_nonneg_right hμ' Metric.infDist_nonneg).trans (h.2 x)⟩

/-- Global quadratic metric error bound for `φ : X → ℝ` at level `c` with curvature modulus `μ`:
the sublevel set `{z : X | φ z ≤ c}` is nonempty and every `x : X` satisfies
`(μ / 2) * Metric.infDist x {z : X | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0`. Requiring nonemptiness of the
sublevel set guards against `Metric.infDist x ∅ = 0`. -/
def HasGlobalQuadraticErrorBound (φ : X → ℝ) (c μ : ℝ) : Prop :=
  {z : X | φ z ≤ c}.Nonempty ∧
    ∀ x : X, (μ / 2) * Metric.infDist x {z : X | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0

/-- Definitional equality for `HasGlobalQuadraticErrorBound`. -/
theorem hasGlobalQuadraticErrorBound_def (φ : X → ℝ) (c μ : ℝ) :
    HasGlobalQuadraticErrorBound φ c μ =
      ({z : X | φ z ≤ c}.Nonempty ∧
        ∀ x : X, (μ / 2) * Metric.infDist x {z : X | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0) :=
  rfl

/-- Logical characterization of `HasGlobalQuadraticErrorBound` via sublevel nonemptiness and the
squared metric distance bound. -/
@[simp, grind =]
theorem hasGlobalQuadraticErrorBound_iff {φ : X → ℝ} {c μ : ℝ} :
    HasGlobalQuadraticErrorBound φ c μ ↔
      {z : X | φ z ≤ c}.Nonempty ∧
        ∀ x : X, (μ / 2) * Metric.infDist x {z : X | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0 :=
  Iff.rfl

/-- Extracts nonemptiness of the sublevel set `{z : X | φ z ≤ c}` from a global quadratic error
bound. -/
theorem HasGlobalQuadraticErrorBound.nonempty_sublevel {φ : X → ℝ} {c μ : ℝ}
    (h : HasGlobalQuadraticErrorBound φ c μ) : {z : X | φ z ≤ c}.Nonempty :=
  h.1

/-- Evaluates the global quadratic error bound
`(μ / 2) * Metric.infDist x {z | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0` at a point `x : X`. -/
theorem HasGlobalQuadraticErrorBound.mul_infDist_sq_le {φ : X → ℝ} {c μ : ℝ}
    (h : HasGlobalQuadraticErrorBound φ c μ) (x : X) :
    (μ / 2) * Metric.infDist x {z : X | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0 :=
  h.2 x

/-- Monotonicity of `HasGlobalQuadraticErrorBound` under decreasing the curvature modulus from `μ`
to `μ' ≤ μ`. -/
theorem HasGlobalQuadraticErrorBound.mono_curvature {φ : X → ℝ} {c μ μ' : ℝ}
    (h : HasGlobalQuadraticErrorBound φ c μ) (hμ' : μ' ≤ μ) :
    HasGlobalQuadraticErrorBound φ c μ' :=
  ⟨h.1, fun x ↦
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (h.2 x)⟩

end ErrorBoundDefs

/-! ### Two-Parameter Ekeland Variational Principle and Banach Palais–Smale Sequences -/

section EkelandMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}

/-- **Two-parameter Ekeland variational principle with metric slope bound**: on a complete metric
space `X`, if `φ : X → ℝ` is lower semicontinuous and bounded below by `m`, and `x₀ : X` satisfies
`φ x₀ ≤ m + ε` with `ε > 0` and `r > 0`, then there exists `y : X` within distance `r` of `x₀` that
improves `φ` by at least `(ε / r) * dist y x₀`, strictly minimizes `z ↦ φ z + (ε / r) * dist z y`,
and has metric descending slope at most `ε / r`. -/
theorem exists_ekeland_two_param (hφ : LowerSemicontinuous φ) {m : ℝ} (hm : ∀ z, m ≤ φ z)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ : X} (hx₀ : φ x₀ ≤ m + ε) :
    ∃ y : X, φ y + (ε / r) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ r ∧
      (∀ z, z ≠ y → φ y < φ z + (ε / r) * dist z y) ∧
      TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) y ≤ ENNReal.ofReal (ε / r) := by
  have hbdd : BddBelow (range φ) := ⟨m, by rintro _ ⟨z, rfl⟩; exact hm z⟩
  have hγ : 0 < ε / r := div_pos hε hr
  obtain ⟨y, hy_le, hy_min⟩ := hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hγ x₀
  refine ⟨y, hy_le, ?_, hy_min, ?_⟩
  · have h1 : (ε / r) * dist y x₀ ≤ ε := by linarith [hm y]
    rw [div_mul_eq_mul_div, div_le_iff₀ hr] at h1
    nlinarith
  · refine TauCeti.descendingSlope_le_of_eventually_le ?_
    filter_upwards [self_mem_nhdsWithin] with z hzy
    have hlt := hy_min z hzy
    have hsub : φ y - φ z ≤ (ε / r) * dist y z := by
      rw [dist_comm]
      linarith
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul hγ.le]
    exact ENNReal.ofReal_le_ofReal hsub

/-- **Infimum-anchored two-parameter Ekeland variational principle**: on a complete metric space
`X`, if `φ : X → ℝ` is lower semicontinuous and bounded below on `X`, and `x₀ : X` is an
`ε`-minimizer (`φ x₀ ≤ (⨅ z, φ z) + ε`) with `ε > 0` and `r > 0`, then there exists `y : X` within
distance `r` of `x₀` satisfying Ekeland's strict cone optimality and descending slope bound
`ε / r`. -/
theorem exists_ekeland_two_param_iInf (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ : X}
    (hx₀ : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y : X, φ y + (ε / r) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ r ∧
      (∀ z, z ≠ y → φ y < φ z + (ε / r) * dist z y) ∧
      TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) y ≤ ENNReal.ofReal (ε / r) := by
  have : Nonempty X := ⟨x₀⟩
  exact exists_ekeland_two_param hφ (ciInf_le hbdd) hε hr hx₀

/-- **Metric Palais–Smale minimizing slope sequence**: on any nonempty complete metric space `X`,
every lower semicontinuous function `φ : X → ℝ` bounded below on `X` admits a sequence `y : ℕ → X`
along which `φ (y n) → ⨅ z, φ z` and the metric descending slope tends to `0`. -/
theorem exists_palais_smale_slope_seq [Nonempty X] (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) :
    ∃ y : ℕ → X, Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (⨅ z, φ z)) ∧
      Tendsto (fun n ↦ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) (y n)) atTop (𝓝 0) := by
  have step (n : ℕ) : ∃ yn : X, φ yn ≤ (⨅ z, φ z) + (1 / ((n : ℝ) + 1)) ^ 2 ∧
      TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) yn ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := Nat.one_div_pos_of_nat
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    obtain ⟨x₀, hx₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ z, φ z) hδ2)
    obtain ⟨yn, hyn_le, -, -, hyn_slope⟩ :=
      exists_ekeland_two_param_iInf hφ hbdd hδ2 hδ hx₀.le
    refine ⟨yn, ?_, ?_⟩
    · have hnn : 0 ≤ (δ ^ 2 / δ) * dist yn x₀ := mul_nonneg (div_pos hδ2 hδ).le dist_nonneg
      linarith
    · have hdiv : δ ^ 2 / δ = δ := by
        rw [sq, mul_div_cancel_right₀ _ hδ.ne']
      rwa [hdiv] at hyn_slope
  choose y hy_val hy_slope using step
  refine ⟨y, ?_, ?_⟩
  · have hlim_add : Tendsto (fun n : ℕ ↦ (⨅ z, φ z) + (1 / ((n : ℝ) + 1)) ^ 2)
        atTop (𝓝 (⨅ z, φ z)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
      rw [zero_pow two_ne_zero] at h0
      simpa using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_add
      (fun n ↦ ciInf_le hbdd (y n)) hy_val
  · have hlim_slope : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using hcomp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_slope
      (fun _ ↦ bot_le) hy_slope

end EkelandMetric

section SmoothBanachPalaisSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → ℝ}

/-- **Smooth Banach-space Ekeland localization**: on a real Banach space `E`, if `f : E → ℝ` is
lower semicontinuous, bounded below on `E`, and Fréchet differentiable on `E`, then for every
`ε > 0`, `r > 0`, and `x₀ : E` with `f x₀ ≤ (⨅ z, f z) + ε`, there exists `y : E` with
`f y ≤ f x₀`, `‖y - x₀‖ ≤ r`, and `‖fderiv ℝ f y‖ ≤ ε / r`. -/
theorem exists_norm_fderiv_le_of_ekeland (hf : LowerSemicontinuous f) (hbdd : BddBelow (range f))
    (hdiff : Differentiable ℝ f) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ : E}
    (hx₀ : f x₀ ≤ (⨅ z, f z) + ε) :
    ∃ y : E, f y ≤ f x₀ ∧ ‖y - x₀‖ ≤ r ∧ ‖fderiv ℝ f y‖ ≤ ε / r := by
  obtain ⟨y, hy_le, hy_dist, -, hy_slope⟩ :=
    exists_ekeland_two_param_iInf hf hbdd hε hr hx₀
  refine ⟨y, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ (ε / r) * dist y x₀ := mul_nonneg (div_pos hε hr).le dist_nonneg
    linarith
  · rwa [dist_eq_norm] at hy_dist
  · rw [(hdiff y).hasFDerivAt.descendingSlope_eq, ← ofReal_norm] at hy_slope
    exact (ENNReal.ofReal_le_ofReal_iff (div_pos hε hr).le).1 hy_slope

/-- **Smooth Banach-space Palais–Smale infimum identity**: on a real Banach space `E`, every lower
semicontinuous Fréchet-differentiable functional `f : E → ℝ` bounded below on `E` satisfies
`⨅ y : E, ‖fderiv ℝ f y‖ = 0`. -/
theorem iInf_norm_fderiv_eq_zero (hf : LowerSemicontinuous f) (hbdd : BddBelow (range f))
    (hdiff : Differentiable ℝ f) :
    (⨅ y : E, ‖fderiv ℝ f y‖) = 0 := by
  have hbdd_norm : BddBelow (range fun y : E ↦ ‖fderiv ℝ f y‖) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ (le_ciInf fun y ↦ norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x₀, hx₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ z, f z) hε)
  obtain ⟨y, -, -, hy_norm⟩ :=
    exists_norm_fderiv_le_of_ekeland hf hbdd hdiff hε zero_lt_one hx₀.le
  rw [div_one] at hy_norm
  linarith [ciInf_le hbdd_norm y]

end SmoothBanachPalaisSmale

/-! ### Azé–Corvellec–Ioffe Metric Slope Error Bound and Banach Convex Converse -/

section AzeCorvellecMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {φ : X → ℝ}

/-- **Azé–Corvellec–Ioffe metric slope global error bound**: on a nonempty complete metric space
`X`, if `φ : X → ℝ` is lower semicontinuous and bounded below on `X`, `μ > 0`, and every `x : X`
with `c < φ x` has metric descending slope at least `μ`, then `{z : X | φ z ≤ c}` is nonempty and
`μ * Metric.infDist x {z : X | φ z ≤ c} ≤ max (φ x - c) 0` for every `x : X`. -/
theorem hasGlobalLinearErrorBound_of_le_descendingSlope (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) {c μ : ℝ} (hμ : 0 < μ)
    (hslope : ∀ x, c < φ x →
      ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x) :
    HasGlobalLinearErrorBound φ c μ := by
  let S : Set X := {z : X | φ z ≤ c}
  let ψ : X → ℝ := fun z ↦ max (φ z) c
  have hψ_lsc : LowerSemicontinuous ψ := hφ.sup lowerSemicontinuous_const
  have hψ_bdd : BddBelow (range ψ) :=
    hbdd.imp fun m hm ↦ by rintro _ ⟨z, rfl⟩; exact (hm ⟨z, rfl⟩).trans (le_max_left _ _)
  have step (x₀ : X) {μ' : ℝ} (hμ' : 0 < μ') (hμ'lt : μ' < μ) :
      ∃ y ∈ S, μ' * dist x₀ y ≤ max (φ x₀ - c) 0 := by
    obtain ⟨y, hy_le, hy_min⟩ :=
      hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hψ_bdd hμ' x₀
    have hyS : y ∈ S := by
      by_contra hy_not
      have hy_gt : c < φ y := not_le.1 hy_not
      have hU : φ ⁻¹' Ioi c ∈ 𝓝 y := (hφ.isOpen_preimage c).mem_nhds hy_gt
      have hsl : TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) y ≤ ENNReal.ofReal μ' := by
        refine TauCeti.descendingSlope_le_of_eventually_le ?_
        filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z (hz : c < φ z) hzy
        have hlt := hy_min z hzy
        have hψy : ψ y = φ y := max_eq_left hy_gt.le
        have hψz : ψ z = φ z := max_eq_left hz.le
        have hsub : φ y - φ z ≤ μ' * dist y z := by
          rw [dist_comm]
          linarith
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul hμ'.le]
        exact ENNReal.ofReal_le_ofReal hsub
      have hge := hslope y hy_gt
      have hlt_enn : ENNReal.ofReal μ' < ENNReal.ofReal μ :=
        (ENNReal.ofReal_lt_ofReal_iff hμ).2 hμ'lt
      exact (hsl.trans_lt hlt_enn).not_ge hge
    refine ⟨y, hyS, ?_⟩
    have hψy : ψ y = c := max_eq_right hyS
    have hψx : ψ x₀ = c + max (φ x₀ - c) 0 := by
      change max (φ x₀) c = c + max (φ x₀ - c) 0
      rcases le_total (φ x₀) c with hxc | hcx
      · rw [max_eq_right hxc, max_eq_right (sub_nonpos.2 hxc), add_zero]
      · rw [max_eq_left hcx, max_eq_left (sub_nonneg.2 hcx), add_sub_cancel]
    rw [dist_comm]
    linarith
  have hSne : S.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y, hyS, -⟩ := step x₀ (half_pos hμ) (half_lt_self hμ)
    exact ⟨y, hyS⟩
  refine ⟨hSne, fun x ↦ ?_⟩
  change μ * Metric.infDist x S ≤ max (φ x - c) 0
  by_cases hd : Metric.infDist x S = 0
  · rw [hd, mul_zero]
    exact le_max_right _ _
  · have hd_pos : 0 < Metric.infDist x S :=
      lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min (μ / 2) (ε / Metric.infDist x S)
    have hδ_pos : 0 < δ := lt_min (half_pos hμ) (div_pos hε hd_pos)
    have hμ' : 0 < μ - δ := by
      have : δ ≤ μ / 2 := min_le_left _ _
      linarith
    have hμ'lt : μ - δ < μ := sub_lt_self μ hδ_pos
    obtain ⟨y, hyS, hy_bound⟩ := step x hμ' hμ'lt
    have hinf_le : Metric.infDist x S ≤ dist x y := Metric.infDist_le_dist_of_mem hyS
    have h1 : (μ - δ) * Metric.infDist x S ≤ max (φ x - c) 0 :=
      (mul_le_mul_of_nonneg_left hinf_le hμ'.le).trans hy_bound
    have h2 : δ * Metric.infDist x S ≤ ε := by
      have : δ ≤ ε / Metric.infDist x S := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right this hd_pos.le).trans_eq (div_mul_cancel₀ ε hd)
    have h3 : μ * Metric.infDist x S = (μ - δ) * Metric.infDist x S + δ * Metric.infDist x S := by
      ring
    linarith

end AzeCorvellecMetric

section ConvexConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- Helper lemma tending the open convex segment `t ↦ (1 - t) • x + t • s` to `x` inside `𝓝[≠] x`
as `t → 0` within `Ioo 0 1` whenever `s ≠ x`. -/
private lemma tendsto_lineSegment_nhdsWithin_ne {x s : E} (hxs : s ≠ x) :
    Tendsto (fun t : ℝ ↦ (1 - t) • x + t • s) (𝓝[Ioo 0 1] 0) (𝓝[≠] x) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • s) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_singleton_iff]
    intro heq
    have hzero : (1 - t) • x + t • s - x = 0 := sub_eq_zero.2 heq
    have hdiff : (1 - t) • x + t • s - x = t • (s - x) := by module
    rw [hdiff, smul_eq_zero] at hzero
    rcases hzero with rfl | hsub0
    · exact ht.1.ne' rfl
    · exact hxs (sub_eq_zero.1 hsub0)

/-- **Convex converse from global linear error bound to metric descending slope**: on a real normed
space `E`, if `f : E → ℝ` is convex on `Set.univ` and satisfies `HasGlobalLinearErrorBound f c μ`
with `μ > 0`, then every `x : E` with `c < f x` has metric descending slope at least `μ`. -/
theorem le_descendingSlope_of_hasGlobalLinearErrorBound_of_convexOn (hf : ConvexOn ℝ univ f)
    {c μ : ℝ} (herr : HasGlobalLinearErrorBound f c μ) (hμ : 0 < μ) {x : E} (hx : c < f x) :
    ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (f z : EReal)) x := by
  let S : Set E := {z : E | f z ≤ c}
  have hSne : S.Nonempty := herr.nonempty_sublevel
  have hsub_pos : 0 < f x - c := sub_pos.2 hx
  have hbound : μ * Metric.infDist x S ≤ f x - c := by
    simpa [max_eq_left hsub_pos.le] using herr.mul_infDist_le x
  have hneBot : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Ioo zero_ne_one])
  have hpoint : ∀ s ∈ S, ENNReal.ofReal ((f x - c) / dist x s) ≤
      TauCeti.descendingSlope (fun z ↦ (f z : EReal)) x := by
    intro s hs
    have hxs : s ≠ x := by
      rintro rfl
      exact hx.not_ge hs
    have hd_pos : 0 < dist x s := dist_pos.2 hxs.symm
    let g : ℝ → E := fun t ↦ (1 - t) • x + t • s
    refine TauCeti.le_descendingSlope_of_tendsto (tendsto_lineSegment_nhdsWithin_ne hxs)
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    have hconv : f (g t) ≤ (1 - t) * f x + t * f s :=
      hf.2 trivial trivial ht1 ht0.le (sub_add_cancel 1 t)
    have hdec : t * (f x - c) ≤ f x - f (g t) := by
      have hfs : f s ≤ c := hs
      nlinarith
    have hdist_gt : dist x (g t) = t * dist x s := by
      have hsub : x - g t = t • (x - s) := by
        simp only [g]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, hdist_gt,
      ← ENNReal.ofReal_div_of_pos (mul_pos ht0 hd_pos)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ hd_pos (mul_pos ht0 hd_pos)]
    have h_rearrange : (f x - c) * (t * dist x s) = (t * (f x - c)) * dist x s := by ring
    rw [h_rearrange]
    exact mul_le_mul_of_nonneg_right hdec hd_pos.le
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hμ] at hr
  by_cases hr0 : r = 0
  · rw [hr0, ENNReal.coe_zero]
    exact bot_le
  · have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0)
    have hlt_div : Metric.infDist x S < (f x - c) / (r : ℝ) := by
      rw [lt_div_iff₀ hr_pos]
      by_cases hd0 : Metric.infDist x S = 0
      · rw [hd0, zero_mul]
        exact hsub_pos
      · have hd_pos : 0 < Metric.infDist x S :=
          lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
        have hlt_mul : (r : ℝ) * Metric.infDist x S < μ * Metric.infDist x S :=
          mul_lt_mul_of_pos_right hr hd_pos
        linarith [mul_comm (r : ℝ) (Metric.infDist x S)]
    obtain ⟨s, hsS, hdist_lt⟩ := (Metric.infDist_lt_iff hSne).1 hlt_div
    have hxs : s ≠ x := by
      rintro rfl
      exact hx.not_ge hsS
    have hds_pos : 0 < dist x s := dist_pos.2 hxs.symm
    have hr_le : (r : ℝ) ≤ (f x - c) / dist x s := by
      rw [le_div_iff₀ hds_pos]
      exact (mul_lt_mul_of_pos_left hdist_lt hr_pos).le.trans_eq
        (mul_div_cancel₀ (f x - c) hr_pos.ne')
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ((f x - c) / dist x s) := ENNReal.ofReal_le_ofReal hr_le
      _ ≤ TauCeti.descendingSlope (fun z ↦ (f z : EReal)) x := hpoint s hsS

/-- **Exact equivalence between metric slope lower bounds and global linear error bounds for convex
functionals on Banach spaces**: on a real Banach space `E`, for a lower semicontinuous convex
function `f : E → ℝ` bounded below on `E` and `μ > 0`, `HasGlobalLinearErrorBound f c μ` holds if
and only if `|∂f|(x) ≥ μ` for every `x : E` with `c < f x`. -/
theorem hasGlobalLinearErrorBound_iff_le_descendingSlope [CompleteSpace E]
    (hf_conv : ConvexOn ℝ univ f) (hf_lsc : LowerSemicontinuous f) (hbdd : BddBelow (range f))
    {c μ : ℝ} (hμ : 0 < μ) :
    HasGlobalLinearErrorBound f c μ ↔
      ∀ x, c < f x → ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (f z : EReal)) x :=
  ⟨fun herr _ hx ↦ le_descendingSlope_of_hasGlobalLinearErrorBound_of_convexOn hf_conv herr hμ hx,
    hasGlobalLinearErrorBound_of_le_descendingSlope hf_lsc hbdd hμ⟩

end ConvexConverse

/-! ### Łojasiewicz–Kurdyka Slope Inequality and Global Quadratic Error Bounds -/

section KurdykaLojasiewicz

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {φ : X → ℝ}

/-- **Łojasiewicz–Kurdyka slope inequality to global quadratic error bound**: on a nonempty
complete metric space `X`, if `φ : X → ℝ` is lower semicontinuous and bounded below on `X`,
`μ > 0`, and every `x : X` with `c < φ x` satisfies
`√(2 * μ * (φ x - c)) ≤ |∂φ|(x)`, then `{z : X | φ z ≤ c}` is nonempty and
`(μ / 2) * Metric.infDist x {z : X | φ z ≤ c} ^ 2 ≤ max (φ x - c) 0` for every `x : X`. -/
theorem hasGlobalQuadraticErrorBound_of_sqrt_le_descendingSlope (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) {c μ : ℝ} (hμ : 0 < μ)
    (hslope : ∀ x, c < φ x →
      ENNReal.ofReal (Real.sqrt (2 * μ * (φ x - c))) ≤
        TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x) :
    HasGlobalQuadraticErrorBound φ c μ := by
  let S : Set X := {z : X | φ z ≤ c}
  let ψ : X → ℝ := fun z ↦ Real.sqrt (max (φ z - c) 0)
  have hcont_g : Continuous (fun t : ℝ ↦ Real.sqrt (max (t - c) 0)) := by fun_prop
  have hmono_g : Monotone (fun t : ℝ ↦ Real.sqrt (max (t - c) 0)) := fun a b hab ↦
    Real.sqrt_le_sqrt (max_le_max_right 0 (sub_le_sub_right hab c))
  have hψ_lsc : LowerSemicontinuous ψ := hcont_g.comp_lowerSemicontinuous hφ hmono_g
  have hψ_bdd : BddBelow (range ψ) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨Real.sqrt (max (m - c) 0), by rintro _ ⟨z, rfl⟩; exact hmono_g (hm ⟨z, rfl⟩)⟩
  have hS_eq : {z : X | ψ z ≤ 0} = S := by
    ext z
    simp only [mem_ofPred_eq, ψ, S]
    constructor
    · intro hz
      have hmax0 : max (φ z - c) 0 = 0 := by
        have h0 := Real.sqrt_eq_zero'.1 (le_antisymm hz (Real.sqrt_nonneg _))
        exact le_antisymm h0 (le_max_right _ _)
      have hle0 : φ z - c ≤ 0 := (le_max_left _ _).trans_eq hmax0
      linarith
    · intro hz
      have hmax0 : max (φ z - c) 0 = 0 := max_eq_right (sub_nonpos.2 hz)
      rw [hmax0, Real.sqrt_zero]
  have hψ_slope : ∀ y, 0 < ψ y →
      ENNReal.ofReal (Real.sqrt (μ / 2)) ≤
        TauCeti.descendingSlope (fun z ↦ (ψ z : EReal)) y := by
    intro y hy_pos
    have hy_gt : c < φ y := by
      by_contra hle
      push Not at hle
      have hy_mem : y ∈ {z : X | ψ z ≤ 0} := by
        rw [hS_eq]
        exact hle
      exact hy_pos.not_ge hy_mem
    let a := φ y - c
    have ha_pos : 0 < a := sub_pos.2 hy_gt
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha_pos
    have hψy : ψ y = Real.sqrt a := by
      simp only [ψ, a, max_eq_left ha_pos.le]
    have hU : φ ⁻¹' Ioi c ∈ 𝓝 y := (hφ.isOpen_preimage c).mem_nhds hy_gt
    have hpoint : ∀ᶠ z in 𝓝[≠] y,
        ENNReal.ofReal (1 / (2 * Real.sqrt a)) *
          (ENNReal.ofReal (φ y - φ z) / edist y z) ≤
            ENNReal.ofReal (ψ y - ψ z) / edist y z := by
      filter_upwards [nhdsWithin_le_nhds hU] with z (hz : c < φ z)
      rw [← mul_div_assoc]
      refine ENNReal.div_le_div_right ?_ _
      rw [← ENNReal.ofReal_mul (by positivity)]
      rcases le_total (φ z) (φ y) with hzy_le | hyz_le
      · refine ENNReal.ofReal_le_ofReal ?_
        have hψz : ψ z = Real.sqrt (φ z - c) := by
          simp only [ψ, max_eq_left (sub_pos.2 hz).le]
        rw [hψy, hψz]
        have hψz_le : Real.sqrt (φ z - c) ≤ Real.sqrt a :=
          Real.sqrt_le_sqrt (sub_le_sub_right hzy_le c)
        have hdiff_sq : (Real.sqrt a - Real.sqrt (φ z - c)) *
            (Real.sqrt a + Real.sqrt (φ z - c)) = φ y - φ z := by
          have h1 : Real.sqrt a * Real.sqrt a = φ y - c := Real.mul_self_sqrt ha_pos.le
          have h2 : Real.sqrt (φ z - c) * Real.sqrt (φ z - c) = φ z - c :=
            Real.mul_self_sqrt (sub_pos.2 hz).le
          calc (Real.sqrt a - Real.sqrt (φ z - c)) * (Real.sqrt a + Real.sqrt (φ z - c))
              = Real.sqrt a * Real.sqrt a - Real.sqrt (φ z - c) * Real.sqrt (φ z - c) := by ring
            _ = (φ y - c) - (φ z - c) := by rw [h1, h2]
            _ = φ y - φ z := by ring
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        nlinarith
      · have hsub_nonpos : 1 / (2 * Real.sqrt a) * (φ y - φ z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hyz_le)
        rw [ENNReal.ofReal_of_nonpos hsub_nonpos]
        exact bot_le
    have hls : ENNReal.ofReal (1 / (2 * Real.sqrt a)) *
        TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) y ≤
          TauCeti.descendingSlope (fun z ↦ (ψ z : EReal)) y := by
      rw [TauCeti.descendingSlope_coe, TauCeti.descendingSlope_coe,
        ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      exact limsup_le_limsup hpoint
    have hconst_eq : ENNReal.ofReal (Real.sqrt (μ / 2)) =
        ENNReal.ofReal (1 / (2 * Real.sqrt a)) * ENNReal.ofReal (Real.sqrt (2 * μ * a)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.sqrt_mul (by positivity), one_div_mul_eq_div,
        mul_div_mul_right _ _ hsqrt_pos.ne']
      have hsqrt_div : Real.sqrt (2 * μ) / 2 = Real.sqrt (μ / 2) := by
        rw [Real.sqrt_div' μ zero_le_two, Real.sqrt_mul zero_le_two]
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
        field_simp [h2ne]
        nlinarith
      exact hsqrt_div.symm
    rw [hconst_eq]
    exact (mul_le_mul_of_nonneg_left (hslope y hy_gt) bot_le).trans hls
  have herr_ψ : HasGlobalLinearErrorBound ψ 0 (Real.sqrt (μ / 2)) :=
    hasGlobalLinearErrorBound_of_le_descendingSlope hψ_lsc hψ_bdd
      (Real.sqrt_pos.2 (half_pos hμ)) hψ_slope
  have hSne : {z : X | φ z ≤ c}.Nonempty := by
    change S.Nonempty
    rw [← hS_eq]
    exact herr_ψ.nonempty_sublevel
  refine ⟨hSne, fun x ↦ ?_⟩
  change (μ / 2) * Metric.infDist x S ^ 2 ≤ max (φ x - c) 0
  have hlin := herr_ψ.mul_infDist_le x
  rw [hS_eq, sub_zero, max_eq_left (Real.sqrt_nonneg _)] at hlin
  have hnn : 0 ≤ Real.sqrt (μ / 2) * Metric.infDist x S :=
    mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg
  have hsq := mul_self_le_mul_self hnn hlin
  have h_lhs : (Real.sqrt (μ / 2) * Metric.infDist x S) *
      (Real.sqrt (μ / 2) * Metric.infDist x S) = (μ / 2) * Metric.infDist x S ^ 2 := by
    have hmul_sqrt : Real.sqrt (μ / 2) * Real.sqrt (μ / 2) = μ / 2 :=
      Real.mul_self_sqrt (half_pos hμ).le
    calc (Real.sqrt (μ / 2) * Metric.infDist x S) * (Real.sqrt (μ / 2) * Metric.infDist x S)
        = (Real.sqrt (μ / 2) * Real.sqrt (μ / 2)) * Metric.infDist x S ^ 2 := by ring
      _ = (μ / 2) * Metric.infDist x S ^ 2 := by rw [hmul_sqrt]
  have h_rhs : ψ x * ψ x = max (φ x - c) 0 := Real.mul_self_sqrt (le_max_right _ _)
  rwa [h_lhs, h_rhs] at hsq

end KurdykaLojasiewicz

/-! ### Concrete Palais–Smale Non-Attainment and Linear vs. Quadratic Separation Witnesses -/

section ExponentialWitness

/-- On `ℝ`, the smooth bounded-below functional `Real.exp` has global infimum `0`. -/
theorem iInf_exp_eq_zero : (⨅ t : ℝ, Real.exp t) = 0 := by
  refine le_antisymm ?_ (le_ciInf fun t ↦ (Real.exp_pos t).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hbdd : BddBelow (range Real.exp) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (Real.exp_pos t).le⟩
  exact (ciInf_le hbdd (Real.log ε)).trans (Real.exp_log hε).le

/-- On `ℝ`, the derivative magnitude `|deriv Real.exp t|` has global infimum `0`, witnessing a
smooth Palais–Smale sequence as `t → -∞`. -/
theorem iInf_abs_deriv_exp_eq_zero : (⨅ t : ℝ, |deriv Real.exp t|) = 0 := by
  have heq : (fun t : ℝ ↦ |deriv Real.exp t|) = Real.exp := by
    ext t
    rw [Real.deriv_exp, abs_of_pos (Real.exp_pos t)]
  rw [heq]
  exact iInf_exp_eq_zero

/-- On `ℝ`, `Real.exp` attains no global minimum on `Set.univ`, showing that Ekeland/Palais–Smale
sequences need not converge to a minimizer without coercivity or compactness. -/
theorem not_isMinOn_exp (t : ℝ) : ¬ IsMinOn Real.exp univ t := by
  intro hmin
  have hlt : Real.exp (t - 1) < Real.exp t := Real.exp_lt_exp.2 (by linarith)
  exact hlt.not_ge (hmin trivial)

end ExponentialWitness

section NormLinearWitness

/-- On any normed additive commutative group `E`, the norm `x ↦ ‖x‖` satisfies the sharp global
linear error bound `HasGlobalLinearErrorBound (fun x ↦ ‖x‖) 0 1` relative to `{0}`. -/
theorem hasGlobalLinearErrorBound_norm (E : Type*) [NormedAddCommGroup E] :
    HasGlobalLinearErrorBound (fun x : E ↦ ‖x‖) 0 1 := by
  have hS : {z : E | ‖z‖ ≤ 0} = {0} := by
    ext z
    simp [norm_le_zero_iff]
  refine ⟨⟨0, by simp⟩, fun x ↦ ?_⟩
  rw [hS, Metric.infDist_singleton, dist_zero_right, one_mul, sub_zero,
    max_eq_left (norm_nonneg x)]

/-- On any real normed space `E`, the norm functional `z ↦ (‖z‖ : EReal)` has exact metric
descending slope `1` at every nonzero point `x ≠ 0`. -/
theorem descendingSlope_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    TauCeti.descendingSlope (fun z : E ↦ (‖z‖ : EReal)) x = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using lipschitzWith_one_norm.descendingSlope_le x
  · have h0x : (0 : E) ≠ x := hx.symm
    have hneBot : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Ioo zero_ne_one])
    have hg : Tendsto (fun t : ℝ ↦ (1 - t) • x) (𝓝[Ioo 0 1] 0) (𝓝[≠] x) := by
      simpa using tendsto_lineSegment_nhdsWithin_ne h0x
    refine TauCeti.le_descendingSlope_of_tendsto hg tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hsub : ‖x‖ - ‖(1 - t) • x‖ = t * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht1]
      ring
    have hdist : edist x ((1 - t) • x) = ENNReal.ofReal (t * ‖x‖) := by
      have hdiff : x - (1 - t) • x = t • x := by module
      rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, hsub, hdist,
      ENNReal.div_self (ENNReal.ofReal_pos.2 (mul_pos ht0 hx_pos)).ne' ENNReal.ofReal_ne_top]

/-- On any nontrivial real normed space `E`, the norm `x ↦ ‖x‖` fails every global quadratic error
bound `μ > 0` at level `0` because `‖x‖` grows only linearly at infinity. -/
theorem not_hasGlobalQuadraticErrorBound_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {μ : ℝ} (hμ : 0 < μ) :
    ¬ HasGlobalQuadraticErrorBound (fun x : E ↦ ‖x‖) 0 μ := by
  intro herr
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  let r : ℝ := 2 / μ + 1
  let x : E := r • u
  have hr_pos : 0 < r := by positivity
  have hx_norm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hr_pos.le, hu]
  have hS : {z : E | ‖z‖ ≤ 0} = {0} := by
    ext z
    simp [norm_le_zero_iff]
  have hbound : (μ / 2) * Metric.infDist x {z : E | ‖z‖ ≤ 0} ^ 2 ≤ max (‖x‖ - 0) 0 :=
    herr.mul_infDist_sq_le x
  rw [hS, Metric.infDist_singleton, dist_zero_right, hx_norm, sub_zero,
    max_eq_left hr_pos.le] at hbound
  have hgt : 1 < (μ / 2) * r := by
    have h1 : (μ / 2) * (2 / μ + 1) = 1 + μ / 2 := by
      field_simp [hμ.ne']
    linarith [h1]
  nlinarith

end NormLinearWitness

section HalfNormSqQuadraticWitness

/-- Sublevel set `{z : E | ‖z‖ ^ 2 / 2 ≤ 0} = {0}` on any normed group `E`. -/
private lemma sublevel_half_norm_sq_eq_singleton_zero (E : Type*) [NormedAddCommGroup E] :
    {z : E | ‖z‖ ^ 2 / 2 ≤ 0} = {0} := by
  ext z
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hz
    have hsq : ‖z‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · rintro rfl
    simp

/-- On any normed additive commutative group `E`, the half-squared-norm `x ↦ ‖x‖ ^ 2 / 2`
satisfies the sharp global quadratic error bound
`HasGlobalQuadraticErrorBound (fun x ↦ ‖x‖ ^ 2 / 2) 0 1`. -/
theorem hasGlobalQuadraticErrorBound_half_norm_sq (E : Type*) [NormedAddCommGroup E] :
    HasGlobalQuadraticErrorBound (fun x : E ↦ ‖x‖ ^ 2 / 2) 0 1 := by
  refine ⟨⟨0, by simp⟩, fun x ↦ ?_⟩
  rw [sublevel_half_norm_sq_eq_singleton_zero E, Metric.infDist_singleton, dist_zero_right,
    sub_zero, max_eq_left (div_nonneg (sq_nonneg _) zero_le_two)]
  linarith

/-- On any real inner product space `E`, the half-squared-norm functional `z ↦ ‖z‖ ^ 2 / 2` has
exact metric descending slope `‖x‖` at every `x : E`. -/
theorem descendingSlope_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) :
    TauCeti.descendingSlope (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x =
      ENNReal.ofReal ‖x‖ := by
  have heq : (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) =
      fun z : E ↦ (((2⁻¹ : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z
    congr 1
    ring
  have hfderiv : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [heq, TauCeti.descendingSlope_const_mul (by positivity), hfderiv.descendingSlope_eq,
    ← ofReal_norm, norm_smul, Real.norm_of_nonneg zero_le_two, innerSL_apply_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- On any nontrivial real normed space `E`, the half-squared-norm `x ↦ ‖x‖ ^ 2 / 2` fails every
global linear error bound `μ > 0` at level `0` because its slope vanishes near `0`. -/
theorem not_hasGlobalLinearErrorBound_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {μ : ℝ} (hμ : 0 < μ) :
    ¬ HasGlobalLinearErrorBound (fun x : E ↦ ‖x‖ ^ 2 / 2) 0 μ := by
  intro herr
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  let x : E := μ • u
  have hx_norm : ‖x‖ = μ := by simp [x, norm_smul, Real.norm_of_nonneg hμ.le, hu]
  have hbound : μ * Metric.infDist x {z : E | ‖z‖ ^ 2 / 2 ≤ 0} ≤ max (‖x‖ ^ 2 / 2 - 0) 0 :=
    herr.mul_infDist_le x
  rw [sublevel_half_norm_sq_eq_singleton_zero E, Metric.infDist_singleton, dist_zero_right,
    hx_norm, sub_zero, max_eq_left (div_nonneg (sq_nonneg _) zero_le_two)] at hbound
  nlinarith [sq_pos_of_pos hμ]

/-- Nontrivial positive witness for `HasGlobalLinearErrorBound` exhibiting a non-constant
functional with a strict superlevel point on any nontrivial normed additive commutative group. -/
theorem exists_nontrivial_hasGlobalLinearErrorBound (E : Type*) [NormedAddCommGroup E]
    [Nontrivial E] :
    ∃ (φ : E → ℝ) (x : E), 0 < φ x ∧ HasGlobalLinearErrorBound φ 0 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨fun z ↦ ‖z‖, x, norm_pos_iff.2 hx, hasGlobalLinearErrorBound_norm E⟩

/-- Nontrivial negative witness for `HasGlobalLinearErrorBound` on any nontrivial real normed
space. -/
theorem exists_nontrivial_not_hasGlobalLinearErrorBound (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ φ : E → ℝ, ({z : E | φ z ≤ 0}.Nonempty) ∧ ¬ HasGlobalLinearErrorBound φ 0 1 :=
  ⟨fun x ↦ ‖x‖ ^ 2 / 2, ⟨0, by simp⟩, not_hasGlobalLinearErrorBound_half_norm_sq zero_lt_one⟩

/-- Nontrivial positive witness for `HasGlobalQuadraticErrorBound` exhibiting a non-constant
functional with a strict superlevel point on any nontrivial normed additive commutative group. -/
theorem exists_nontrivial_hasGlobalQuadraticErrorBound (E : Type*) [NormedAddCommGroup E]
    [Nontrivial E] :
    ∃ (φ : E → ℝ) (x : E), 0 < φ x ∧ HasGlobalQuadraticErrorBound φ 0 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨fun z ↦ ‖z‖ ^ 2 / 2, x, ?_, hasGlobalQuadraticErrorBound_half_norm_sq E⟩
  exact div_pos (sq_pos_of_pos (norm_pos_iff.2 hx)) zero_lt_two

/-- Nontrivial negative witness for `HasGlobalQuadraticErrorBound` on any nontrivial real normed
space. -/
theorem exists_nontrivial_not_hasGlobalQuadraticErrorBound (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ φ : E → ℝ, ({z : E | φ z ≤ 0}.Nonempty) ∧ ¬ HasGlobalQuadraticErrorBound φ 0 1 :=
  ⟨fun x ↦ ‖x‖, ⟨0, by simp⟩, not_hasGlobalQuadraticErrorBound_norm zero_lt_one⟩

end HalfNormSqQuadraticWitness

end VariationalAnalysis
