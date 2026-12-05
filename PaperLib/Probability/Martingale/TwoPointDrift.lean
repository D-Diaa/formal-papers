module

public import PaperLib.Probability.Martingale.ContractionDrift
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic-Cosine Drift Concentration for Two-Point Load Processes

Analytic hyperbolic-cosine bounds and discrete-time exponential concentration for asymmetric
two-point load-difference processes with restoring drift `ε > 0` outside a deadband `[-B₀, B₀]` and
optional adaptive lazy steps `q_min ≤ q_t(ω) ≤ q_max`. The shifted deadband potential
`Ψ(δ) = cosh ((ε / 8) * max (|δ| - (B₀ + 1 / ε)) 0)` contracts at rate `c = (1 / 16) * ε ^ 2 * γ`
(`γ = 1 / π₁ + 1 / π₂`) toward `3` with no upper bound on `|π₁ - p₁|` and arbitrary behavior inside
`[-B₀, B₀]`, yielding time-uniform expectation and tail bounds on the original filtration.

## Main declarations

* `Real.exp_sub_one_sub_le_sq_of_nonneg_of_le_half`,
  `Real.cosh_add_le_add_mul_sinh_add_sq_mul_cosh`, `Real.exp_abs_div_two_le_cosh`,
  `Real.three_div_four_mul_cosh_le_abs_sinh_of_two_le_cosh`
* `ProbabilityTheory.twoPointCoshPotential` (`_def`, `_neg`, `_abs`, `_zero`, `_pos`, `_mono_abs`,
  `_eq_one_of_abs_le`), `one_le_twoPointCoshPotential`, `continuous_twoPointCoshPotential`,
  `exp_div_two_le_twoPointCoshPotential_of_le_abs`,
  `exp_sub_one_div_two_le_twoPointCoshPotential_of_le_abs`,
  `integrable_twoPointCoshPotential_of_bounded`,
  `integrable_twoPointCoshPotential_of_bounded_step`, `integrable_cosh_mul_of_bounded`
* `ProbabilityTheory.mul_inv_add_inv_le_one_of_le_min_div_two`, `twoPointCoshPotential_step_le`,
  `lazy_contraction_le`, `twoPointCoshPotential_lazy_step_le`, `cosh_twoPoint_step_le`
* `ProbabilityTheory.measureReal_abs_ge_add_succ_div_le_of_integral_twoPointCoshPotential_le`,
  `measureReal_abs_ge_add_div_le_of_integral_twoPointCoshPotential_le`,
  `measureReal_abs_ge_div_le_of_integral_cosh_le`,
  `integral_twoPointCoshPotential_le_of_condExp_step_le`,
  `measureReal_abs_ge_of_twoPoint_active_step`,
  `integral_twoPointCoshPotential_le_of_condExp_lazy_step_le`,
  `measureReal_abs_ge_of_twoPoint_lazy_step`, `integral_cosh_twoPoint_le_of_condExp_step_le`,
  `measureReal_abs_ge_div_of_twoPoint_unshifted_step`,
  `exists_nontrivial_twoPointCoshPotential_witness`,
  `exists_zero_drift_twoPoint_unbounded_witness`
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

/-! ### Analytic hyperbolic-cosine inequalities -/

namespace Real

/-- Quadratic Taylor upper bound for `Real.exp` on `[0, 1 / 2]`. -/
theorem exp_sub_one_sub_le_sq_of_nonneg_of_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 - u ≤ u ^ 2 :=
  (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hu0]; linarith))).2

private lemma cosh_sub_one_le_abs_sinh (a : ℝ) : Real.cosh a - 1 ≤ |Real.sinh a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ha), Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)]
  · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr ha), Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_le_one_iff.mpr ha]

private lemma self_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : Monotone (fun x : ℝ ↦ Real.sinh x - x) := monotone_of_deriv_nonneg
    (Real.differentiable_sinh.sub differentiable_id) fun x ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]; linarith [Real.one_le_cosh x]
  simpa only [Real.sinh_zero, sub_self, sub_nonneg] using hmono hu

/-- Second-order hyperbolic-cosine perturbation bound for all `|b| ≤ 1`. -/
theorem cosh_add_le_add_mul_sinh_add_sq_mul_cosh {a b : ℝ} (hb : |b| ≤ 1) :
    Real.cosh (a + b) ≤ Real.cosh a + b * Real.sinh a + b ^ 2 * Real.cosh a := by
  have habs_s : |Real.sinh a| ≤ Real.cosh a := by
    rw [abs_le, Real.cosh_eq, Real.sinh_eq]
    exact ⟨by linarith [Real.exp_pos a], by linarith [Real.exp_pos (-a)]⟩
  have hsinh_abs : |Real.sinh b - b| = Real.sinh |b| - |b| := by
    rcases le_total 0 b with hb0 | hb0
    · rw [abs_of_nonneg hb0, abs_of_nonneg (sub_nonneg.mpr (self_le_sinh_of_nonneg hb0))]
    · rw [abs_of_nonpos hb0, show Real.sinh b - b = -(Real.sinh (-b) - (-b)) by
        rw [Real.sinh_neg]; ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr (self_le_sinh_of_nonneg (neg_nonneg.mpr hb0)))]
  have hterm2 : Real.sinh a * (Real.sinh b - b) ≤ Real.cosh a * (Real.sinh |b| - |b|) :=
    (show Real.sinh a * (Real.sinh b - b) ≤ |Real.sinh a| * (Real.sinh |b| - |b|) by
      rw [← hsinh_abs, ← abs_mul]; exact le_abs_self _).trans
      (mul_le_mul_of_nonneg_right habs_s (sub_nonneg.mpr (self_le_sinh_of_nonneg (abs_nonneg b))))
  have hexp_le : Real.exp |b| - 1 - |b| ≤ b ^ 2 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_abs]))).2
    rwa [sq_abs] at h
  have hbound : Real.cosh a * (Real.cosh b - 1) + Real.sinh a * (Real.sinh b - b) ≤
      b ^ 2 * Real.cosh a :=
    calc Real.cosh a * (Real.cosh b - 1) + Real.sinh a * (Real.sinh b - b)
        ≤ Real.cosh a * (Real.cosh |b| - 1) + Real.cosh a * (Real.sinh |b| - |b|) := by
          rw [← Real.cosh_abs b]; linarith
      _ = Real.cosh a * (Real.exp |b| - 1 - |b|) := by
          rw [← mul_add, Real.cosh_eq |b|, Real.sinh_eq |b|]; ring
      _ ≤ b ^ 2 * Real.cosh a := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (Real.cosh_pos a).le
  linarith [show Real.cosh (a + b) - Real.cosh a - b * Real.sinh a =
    Real.cosh a * (Real.cosh b - 1) + Real.sinh a * (Real.sinh b - b) by rw [Real.cosh_add]; ring]

/-- Exponential lower bound for the hyperbolic cosine: `Real.exp |x| / 2 ≤ Real.cosh x`. -/
theorem exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|x|)]

/-- Linear lower bound on `|Real.sinh u|` once `2 ≤ Real.cosh u`. -/
theorem three_div_four_mul_cosh_le_abs_sinh_of_two_le_cosh {u : ℝ} (hu : 2 ≤ Real.cosh u) :
    (3 / 4 : ℝ) * Real.cosh u ≤ |Real.sinh u| := by
  have h1 : ((3 / 4 : ℝ) * Real.cosh u) ^ 2 ≤ |Real.sinh u| ^ 2 := by
    rw [sq_abs]; nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
  nlinarith [abs_nonneg (Real.sinh u), Real.cosh_pos u]

end Real

/-! ### Shifted deadband hyperbolic-cosine potential -/

namespace ProbabilityTheory

section PotentialAPI

/-- Shifted deadband potential `Ψ_{ε, B₀}(δ) = cosh ((ε / 8) * max (|δ| - (B₀ + 1 / ε)) 0)`. -/
noncomputable def twoPointCoshPotential (ε B₀ δ : ℝ) : ℝ :=
  Real.cosh ((ε / 8) * max (|δ| - (B₀ + 1 / ε)) 0)

/-- Definitional unfolding of `twoPointCoshPotential`. -/
theorem twoPointCoshPotential_def (ε B₀ δ : ℝ) :
    twoPointCoshPotential ε B₀ δ = Real.cosh ((ε / 8) * max (|δ| - (B₀ + 1 / ε)) 0) := rfl

@[simp, grind =] theorem twoPointCoshPotential_neg (ε B₀ δ : ℝ) :
    twoPointCoshPotential ε B₀ (-δ) = twoPointCoshPotential ε B₀ δ := by
  simp only [twoPointCoshPotential, abs_neg]

@[simp, grind =] theorem twoPointCoshPotential_abs (ε B₀ δ : ℝ) :
    twoPointCoshPotential ε B₀ |δ| = twoPointCoshPotential ε B₀ δ := by
  simp only [twoPointCoshPotential, abs_abs]

/-- `twoPointCoshPotential` is always at least `1`. -/
theorem one_le_twoPointCoshPotential (ε B₀ δ : ℝ) : 1 ≤ twoPointCoshPotential ε B₀ δ :=
  Real.one_le_cosh _

/-- `twoPointCoshPotential` is strictly positive everywhere. -/
theorem twoPointCoshPotential_pos (ε B₀ δ : ℝ) : 0 < twoPointCoshPotential ε B₀ δ :=
  Real.cosh_pos _

/-- Inside the shifted threshold `|δ| ≤ B₀ + 1 / ε`, the potential equals `1`. -/
theorem twoPointCoshPotential_eq_one_of_abs_le {ε B₀ δ : ℝ} (hδ : |δ| ≤ B₀ + 1 / ε) :
    twoPointCoshPotential ε B₀ δ = 1 := by
  rw [twoPointCoshPotential_def, max_eq_right (sub_nonpos.mpr hδ), mul_zero, Real.cosh_zero]

@[simp, grind =] theorem twoPointCoshPotential_zero {ε B₀ : ℝ} (hε : 0 < ε) (hB₀ : 0 ≤ B₀) :
    twoPointCoshPotential ε B₀ 0 = 1 :=
  twoPointCoshPotential_eq_one_of_abs_le (by rw [abs_zero]; positivity)

/-- `twoPointCoshPotential ε B₀` is monotone in `|δ|` for `0 ≤ ε`. -/
theorem twoPointCoshPotential_mono_abs {ε B₀ δ₁ δ₂ : ℝ} (hε : 0 ≤ ε) (h : |δ₁| ≤ |δ₂|) :
    twoPointCoshPotential ε B₀ δ₁ ≤ twoPointCoshPotential ε B₀ δ₂ := by
  rw [twoPointCoshPotential_def, twoPointCoshPotential_def, Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg (by positivity) (le_max_right _ (0 : ℝ))),
    abs_of_nonneg (mul_nonneg (by positivity) (le_max_right _ (0 : ℝ)))]
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right h _)) (by positivity)

/-- `twoPointCoshPotential ε B₀` is continuous in `δ`. -/
theorem continuous_twoPointCoshPotential (ε B₀ : ℝ) : Continuous (twoPointCoshPotential ε B₀) :=
  Real.continuous_cosh.comp
    (continuous_const.mul ((continuous_abs.sub continuous_const).max continuous_const))

/-- Exponential lower bound on the shifted potential when `B₀ + (x + 1) / ε ≤ |δ|`. -/
theorem exp_div_two_le_twoPointCoshPotential_of_le_abs {ε B₀ δ x : ℝ} (hε : 0 < ε)
    (hδ : B₀ + (x + 1) / ε ≤ |δ|) : Real.exp (x / 8) / 2 ≤ twoPointCoshPotential ε B₀ δ := by
  by_cases hx : 0 ≤ x
  · have h1 : 0 ≤ x / 8 := by positivity
    refine (show Real.exp (x / 8) / 2 ≤ Real.cosh (x / 8) by
      simpa only [abs_of_nonneg h1] using Real.exp_abs_div_two_le_cosh (x / 8)).trans ?_
    rw [twoPointCoshPotential_def, Real.cosh_le_cosh, abs_of_nonneg h1,
      abs_of_nonneg (mul_nonneg (by positivity) (le_max_right _ (0 : ℝ)))]
    have hsub : x / ε ≤ |δ| - (B₀ + 1 / ε) := by rw [add_div] at hδ; linarith
    calc x / 8 = (ε / 8) * (x / ε) := by field_simp
      _ ≤ (ε / 8) * max (|δ| - (B₀ + 1 / ε)) 0 :=
          mul_le_mul_of_nonneg_left (hsub.trans (le_max_left _ _)) (by positivity)
  · linarith [Real.exp_lt_one_iff.mpr (show x / 8 < 0 by linarith),
      one_le_twoPointCoshPotential ε B₀ δ]

/-- Exponential lower bound on the shifted potential when `B₀ + x / ε ≤ |δ|`. -/
theorem exp_sub_one_div_two_le_twoPointCoshPotential_of_le_abs {ε B₀ δ x : ℝ} (hε : 0 < ε)
    (hδ : B₀ + x / ε ≤ |δ|) : Real.exp ((x - 1) / 8) / 2 ≤ twoPointCoshPotential ε B₀ δ :=
  exp_div_two_le_twoPointCoshPotential_of_le_abs hε (by simpa only [sub_add_cancel] using hδ)

/-- An a.e. bounded, a.e. strongly measurable random variable has integrable shifted potential. -/
theorem integrable_twoPointCoshPotential_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ε B₀ C : ℝ} {X : Ω → ℝ}
    (hε : 0 ≤ ε) (hX_meas : AEStronglyMeasurable X μ) (hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (X ω)) μ := by
  refine Integrable.of_bound ((continuous_twoPointCoshPotential ε B₀).comp_aestronglyMeasurable
    hX_meas) (twoPointCoshPotential ε B₀ C) ?_
  filter_upwards [hX_bd] with ω hω
  rw [Real.norm_of_nonneg (twoPointCoshPotential_pos ε B₀ (X ω)).le]
  exact twoPointCoshPotential_mono_abs hε (hω.trans (le_abs_self C))

/-- A process with a.e. bounded initial value and increments has integrable shifted potential. -/
theorem integrable_twoPointCoshPotential_of_bounded_step {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ε B₀ C₀ D : ℝ} {δ : ℕ → Ω → ℝ}
    (hε : 0 ≤ ε) (hmeas : ∀ t, AEStronglyMeasurable (δ t) μ)
    (h0 : ∀ᵐ ω ∂μ, |δ 0 ω| ≤ C₀) (hstep : ∀ t, ∀ᵐ ω ∂μ, |δ (t + 1) ω - δ t ω| ≤ D) :
    ∀ t, Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (δ t ω)) μ := by
  have hbd : ∀ t, ∀ᵐ ω ∂μ, |δ t ω| ≤ C₀ + (t : ℝ) * D := fun t ↦ by
    induction t with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
    | succ t ih =>
      filter_upwards [ih, hstep t] with ω hω hst
      have := abs_add_le (δ t ω) (δ (t + 1) ω - δ t ω); rw [add_sub_cancel] at this
      push_cast; linarith
  exact fun t ↦ integrable_twoPointCoshPotential_of_bounded hε (hmeas t) (hbd t)

/-- An a.e. bounded, a.e. strongly measurable random variable has integrable unshifted potential. -/
theorem integrable_cosh_mul_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {α C : ℝ} {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hX_bd : ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    Integrable (fun ω ↦ Real.cosh (α * X ω)) μ := by
  refine Integrable.of_bound (Real.continuous_cosh.comp_aestronglyMeasurable (hX_meas.const_mul α))
    (Real.cosh (|α| * |C|)) ?_
  filter_upwards [hX_bd] with ω hω
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh, abs_mul,
    abs_of_nonneg (mul_nonneg (abs_nonneg α) (abs_nonneg C))]
  exact mul_le_mul_of_nonneg_left (hω.trans (le_abs_self C)) (abs_nonneg α)

end PotentialAPI

/-! ### Deterministic one-step contraction inequalities -/

section OneStepContraction

/-- For positive weights `π₁ + π₂ = 1`, `ε ≤ min π₁ π₂ / 2` implies `ε * (1 / π₁ + 1 / π₂) ≤ 1`. -/
theorem mul_inv_add_inv_le_one_of_le_min_div_two {π₁ π₂ ε : ℝ}
    (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1) (hε : ε ≤ min π₁ π₂ / 2) :
    ε * (1 / π₁ + 1 / π₂) ≤ 1 := by
  rw [show 1 / π₁ + 1 / π₂ = 1 / (π₁ * π₂) by field_simp; linarith,
    mul_one_div, div_le_one (mul_pos hπ₁ hπ₂)]
  rcases le_total π₁ π₂ with hle | hle <;>
    [have := min_eq_left hle; have := min_eq_right hle] <;> nlinarith

private lemma contractionRate_pos_and_lt_one {π₁ π₂ ε : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) :
    0 < (1 / 16 : ℝ) * ε ^ 2 * (1 / π₁ + 1 / π₂) ∧
      (1 / 16 : ℝ) * ε ^ 2 * (1 / π₁ + 1 / π₂) < 1 := by
  have hγ4 : 4 ≤ 1 / π₁ + 1 / π₂ := by
    rw [show 1 / π₁ + 1 / π₂ = 1 / (π₁ * π₂) by field_simp; linarith, le_div_iff₀ (mul_pos hπ₁ hπ₂)]
    nlinarith [sq_nonneg (π₁ - π₂)]
  have hε_le : ε ≤ 1 / 4 := by nlinarith
  exact ⟨by positivity, by nlinarith [show ε ^ 2 * (1 / π₁ + 1 / π₂) =
    ε * (ε * (1 / π₁ + 1 / π₂)) by ring]⟩

private lemma cosh_max_zero_le_cosh (u : ℝ) : Real.cosh (max u 0) ≤ Real.cosh u := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
  · rw [max_eq_right hu, Real.cosh_zero]; exact Real.one_le_cosh u

private lemma cosh_step_bounds {π₁ π₂ ε a : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hε0 : 0 < ε)
    (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) :
    (ε / 8) / π₁ ≤ 1 / 8 ∧ (ε / 8) / π₂ ≤ 1 / 8 ∧
      Real.cosh (a + (ε / 8) / π₁) ≤
        Real.cosh a + ((ε / 8) / π₁) * Real.sinh a + ((ε / 8) / π₁) ^ 2 * Real.cosh a ∧
      Real.cosh (a - (ε / 8) / π₂) ≤
        Real.cosh a - ((ε / 8) / π₂) * Real.sinh a + ((ε / 8) / π₂) ^ 2 * Real.cosh a := by
  have hdiv : ∀ x y : ℝ, 0 < x → 0 < y → ε * (1 / x + 1 / y) ≤ 1 → (ε / 8) / x ≤ 1 / 8 :=
    fun x y hx hy hxy ↦ by
      linarith [mul_le_mul_of_nonneg_left
        (show 1 / x ≤ 1 / x + 1 / y by linarith [show (0 : ℝ) < 1 / y by positivity])
        (show (0 : ℝ) ≤ ε / 8 by positivity), show (ε / 8) / x = (ε / 8) * (1 / x) by ring]
  have h1 := hdiv π₁ π₂ hπ₁ hπ₂ hεγ; have h2 := hdiv π₂ π₁ hπ₂ hπ₁ (by rwa [add_comm])
  have hup := Real.cosh_add_le_add_mul_sinh_add_sq_mul_cosh (a := a) (b := (ε / 8) / π₁)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hdn := Real.cosh_add_le_add_mul_sinh_add_sq_mul_cosh (a := a) (b := -((ε / 8) / π₂))
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
  rw [← sub_eq_add_neg, neg_mul, ← sub_eq_add_neg, neg_sq] at hdn
  exact ⟨h1, h2, hup, hdn⟩

private lemma weighted_cosh_step_sub_le {π₁ π₂ ε a p₁ p₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) :
    p₁ * Real.cosh (a + (ε / 8) / π₁) + p₂ * Real.cosh (a - (ε / 8) / π₂) - Real.cosh a ≤
      -((ε / 8) * (π₁ - p₁) * (1 / π₁ + 1 / π₂)) * Real.sinh a +
        (ε / 8) ^ 2 * ((1 / π₁ + 1 / π₂) + (π₁ - p₁) * (1 / π₂ ^ 2 - 1 / π₁ ^ 2)) *
          Real.cosh a := by
  obtain ⟨_, _, hup, hdn⟩ := cosh_step_bounds hπ₁ hπ₂ hε0 hεγ (a := a)
  have hp2 : p₂ = π₂ + (π₁ - p₁) := by linarith
  have hraw : p₁ * Real.cosh (a + (ε / 8) / π₁) + p₂ * Real.cosh (a - (ε / 8) / π₂) -
      Real.cosh a ≤ (p₁ * ((ε / 8) / π₁) - p₂ * ((ε / 8) / π₂)) * Real.sinh a +
        (p₁ * ((ε / 8) / π₁) ^ 2 + p₂ * ((ε / 8) / π₂) ^ 2) * Real.cosh a := by
    linarith [mul_le_mul_of_nonneg_left hup hp₁, mul_le_mul_of_nonneg_left hdn hp₂,
      show (p₁ + p₂) * Real.cosh a = Real.cosh a by rw [hp, one_mul]]
  rwa [show p₁ * ((ε / 8) / π₁) - p₂ * ((ε / 8) / π₂) =
        -((ε / 8) * (π₁ - p₁) * (1 / π₁ + 1 / π₂)) by rw [hp2]; field_simp; ring,
      show p₁ * ((ε / 8) / π₁) ^ 2 + p₂ * ((ε / 8) / π₂) ^ 2 =
        (ε / 8) ^ 2 * ((1 / π₁ + 1 / π₂) + (π₁ - p₁) * (1 / π₂ ^ 2 - 1 / π₁ ^ 2)) by
        rw [hp2]; field_simp; ring] at hraw

private lemma twoPoint_cosh_step_large {π₁ π₂ ε a p₁ p₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (hp1_le : p₁ ≤ π₁ - ε) (ha : 0 < a)
    (hcosh2 : 2 ≤ Real.cosh a) :
    p₁ * Real.cosh (a + (ε / 8) / π₁) + p₂ * Real.cosh (a - (ε / 8) / π₂) ≤
      (1 - (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) * Real.cosh a +
        3 * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) := by
  have hcomb := weighted_cosh_step_sub_le hπ₁ hπ₂ hπ hε0 hεγ hp₁ hp₂ hp (a := a)
  set γ : ℝ := 1 / π₁ + 1 / π₂; set b : ℝ := π₁ - p₁
  have hb_ge : ε ≤ b := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le hε0 hb_ge
  have hsq_le : 1 / π₂ ^ 2 - 1 / π₁ ^ 2 ≤ γ ^ 2 := by
    have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / π₂ by positivity)
      (show 1 / π₂ ≤ γ by linarith [show (0 : ℝ) < 1 / π₁ by positivity]) 2
    linarith [show 1 / π₂ ^ 2 = (1 / π₂) ^ 2 by ring, show (0 : ℝ) ≤ 1 / π₁ ^ 2 by positivity]
  have hquad_le := mul_le_mul_of_nonneg_left
    (show γ + b * (1 / π₂ ^ 2 - 1 / π₁ ^ 2) ≤ γ + b * γ ^ 2 by
      linarith [mul_le_mul_of_nonneg_left hsq_le hb_pos.le]) (sq_nonneg (ε / 8))
  have hsinh_ge : (3 / 4 : ℝ) * Real.cosh a ≤ Real.sinh a := by
    simpa only [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ha.le)] using
      Real.three_div_four_mul_cosh_le_abs_sinh_of_two_le_cosh hcosh2
  have hcoeff : -(3 / 4 : ℝ) * ((ε / 8) * b * γ) + (ε / 8) ^ 2 * (γ + b * γ ^ 2) ≤
      -((1 / 16 : ℝ) * ε ^ 2 * γ) := by
    have h1 : (ε / 8) ^ 2 * (γ + b * γ ^ 2) ≤ (ε / 8) * γ * (ε / 8 + (1 / 8 : ℝ) * b) := by
      rw [show (ε / 8) ^ 2 * (γ + b * γ ^ 2) = (ε / 8) * γ * (ε / 8 + ((ε / 8) * γ) * b) by ring]
      exact mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_right (show (ε / 8) * γ ≤ 1 / 8 by linarith) hb_pos.le])
        (by positivity)
    have hnn := mul_nonneg (show 0 ≤ (5 / 8 : ℝ) * ((ε / 8) * γ) by positivity)
      (sub_nonneg.mpr hb_ge)
    linarith
  linarith [mul_le_mul_of_nonpos_left hsinh_ge (neg_nonpos.mpr (show 0 ≤ (ε / 8) * b * γ by
      positivity)), mul_le_mul_of_nonneg_right hcoeff (Real.cosh_pos a).le,
    mul_le_mul_of_nonneg_right hquad_le (Real.cosh_pos a).le,
    show (0 : ℝ) < (1 / 16) * ε ^ 2 * γ by positivity]

private lemma twoPoint_cosh_step_small {π₁ π₂ ε a p₁ p₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (hp1_le : p₁ ≤ π₁ - ε) (ha : 0 < a)
    (hcosh2 : Real.cosh a < 2) :
    p₁ * Real.cosh (a + (ε / 8) / π₁) + p₂ * Real.cosh (max (a - (ε / 8) / π₂) 0) ≤
      (1 - (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) * Real.cosh a +
        3 * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) := by
  obtain ⟨_, hα2_le, hup, hdn_raw⟩ := cosh_step_bounds hπ₁ hπ₂ hε0 hεγ (a := a)
  set γ : ℝ := 1 / π₁ + 1 / π₂; set α : ℝ := ε / 8
  have hc0 : 0 ≤ (1 / 16 : ℝ) * ε ^ 2 * γ := by positivity
  have hup_nn : 0 ≤ (α / π₁) * Real.sinh a + (α / π₁) ^ 2 * Real.cosh a :=
    add_nonneg (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr ha.le))
      (mul_nonneg (sq_nonneg _) (Real.cosh_pos a).le)
  have hsum : (p₁ + p₂) * Real.cosh a = Real.cosh a := by rw [hp, one_mul]
  by_cases ha_small : a ≤ 2 * (α / π₂)
  · have hdn_curr : Real.cosh (max (a - α / π₂) 0) ≤ Real.cosh a := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (le_max_right _ (0 : ℝ)), abs_of_nonneg ha.le]
      exact max_le (by linarith [show (0 : ℝ) < α / π₂ by positivity]) ha.le
    have hcosh_le : Real.cosh a ≤ 17 / 16 := by
      have h := Real.cosh_add_le_add_mul_sinh_add_sq_mul_cosh (a := 0) (b := a)
        (by rw [abs_of_nonneg ha.le]; linarith)
      simp only [zero_add, Real.cosh_zero, Real.sinh_zero, mul_zero, add_zero, mul_one] at h
      linarith [pow_le_pow_left₀ ha.le (show a ≤ 1 / 4 by linarith) 2]
    have hsinh_le : Real.sinh a ≤ (5 / 4 : ℝ) * a := by
      have ha2 : a ^ 2 ≤ (1 / 4 : ℝ) * a := by
        simpa only [sq] using mul_le_mul_of_nonneg_right (show a ≤ 1 / 4 by linarith) ha.le
      linarith [Real.exp_sub_one_sub_le_sq_of_nonneg_of_le_half ha.le (by linarith),
        Real.one_le_cosh a, show Real.sinh a + Real.cosh a = Real.exp a by
          rw [Real.sinh_eq, Real.cosh_eq]; ring]
    have h3 : p₁ * ((α / π₁) * Real.sinh a + (α / π₁) ^ 2 * Real.cosh a) ≤
        α * Real.sinh a + (α ^ 2 / π₁) * Real.cosh a :=
      (mul_le_mul_of_nonneg_right (show p₁ ≤ π₁ by linarith) hup_nn).trans_eq (by field_simp)
    have h4 : α * Real.sinh a ≤ (5 / 2 : ℝ) * (α ^ 2 / π₂) := by
      rw [show (5 / 2 : ℝ) * (α ^ 2 / π₂) = α * ((5 / 4 : ℝ) * (2 * (α / π₂))) by ring]
      exact mul_le_mul_of_nonneg_left (hsinh_le.trans (by linarith)) (by positivity)
    have h5 : (α ^ 2 / π₁) * Real.cosh a ≤ (5 / 2 : ℝ) * (α ^ 2 / π₁) :=
      (mul_le_mul_of_nonneg_left (show Real.cosh a ≤ 5 / 2 by linarith)
        (show 0 ≤ α ^ 2 / π₁ by positivity)).trans_eq (mul_comm _ _)
    linarith [mul_le_mul_of_nonneg_left hup hp₁, mul_le_mul_of_nonneg_left hdn_curr hp₂,
      show (5 / 2 : ℝ) * (α ^ 2 / π₂) + (5 / 2 : ℝ) * (α ^ 2 / π₁) =
        (5 / 8 : ℝ) * ((1 / 16) * ε ^ 2 * γ) by dsimp [α, γ]; ring,
      mul_le_mul_of_nonneg_left (show (31 / 16 : ℝ) ≤ 3 - Real.cosh a by linarith) hc0]
  · push Not at ha_small
    have hdn_neg : -(α / π₂) * Real.sinh a + (α / π₂) ^ 2 * Real.cosh a ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hcosh2.le (sq_nonneg (α / π₂)),
        mul_le_mul_of_nonneg_left (ha_small.le.trans (Real.self_le_sinh_of_nonneg ha.le))
          (show 0 ≤ α / π₂ by positivity),
        show (α / π₂) * (2 * (α / π₂)) = (α / π₂) ^ 2 * 2 by ring]
    linarith [mul_le_mul_of_nonneg_left hup hp₁,
      mul_le_mul_of_nonneg_left ((cosh_max_zero_le_cosh (a - α / π₂)).trans hdn_raw) hp₂,
      mul_le_mul_of_nonneg_right (show p₁ ≤ π₁ by linarith) hup_nn,
      mul_le_mul_of_nonpos_right (show π₂ ≤ p₂ by linarith) hdn_neg,
      show π₁ * ((α / π₁) * Real.sinh a + (α / π₁) ^ 2 * Real.cosh a) +
        π₂ * (-(α / π₂) * Real.sinh a + (α / π₂) ^ 2 * Real.cosh a) =
        (1 / 4 : ℝ) * ((1 / 16) * ε ^ 2 * γ) * Real.cosh a by dsimp [α, γ]; field_simp; ring,
      mul_le_mul_of_nonneg_left hcosh2.le (show 0 ≤ (1 / 4 : ℝ) * ((1 / 16) * ε ^ 2 * γ) by
        linarith), mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 3 - Real.cosh a by linarith) hc0]

private lemma twoPointCoshPotential_step_le_nonneg {π₁ π₂ ε B₀ δ p₁ p₂ : ℝ}
    (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε)
    (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀) (hδ0 : 0 ≤ δ) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (hpos : B₀ < δ → p₁ ≤ π₁ - ε) :
    p₁ * twoPointCoshPotential ε B₀ (δ + 1 / π₁) +
      p₂ * twoPointCoshPotential ε B₀ (δ - 1 / π₂) ≤
      (1 - (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) * twoPointCoshPotential ε B₀ δ +
        3 * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) := by
  have hinv1_pos : 0 < 1 / π₁ := by positivity
  have hinv2_pos : 0 < 1 / π₂ := by positivity
  have hγ_le_invε : 1 / π₁ + 1 / π₂ ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hc_pos : 0 < (1 / 16 : ℝ) * ε ^ 2 * (1 / π₁ + 1 / π₂) := by positivity
  by_cases hδ_le_B0 : δ ≤ B₀
  · rw [twoPointCoshPotential_eq_one_of_abs_le (ε := ε) (B₀ := B₀) (δ := δ)
        (by rw [abs_of_nonneg hδ0]; linarith),
      twoPointCoshPotential_eq_one_of_abs_le (ε := ε) (B₀ := B₀) (δ := δ + 1 / π₁)
        (by rw [abs_of_nonneg (by positivity)]; linarith),
      twoPointCoshPotential_eq_one_of_abs_le (ε := ε) (B₀ := B₀) (δ := δ - 1 / π₂)
        (by rw [abs_le]; constructor <;> linarith)]; linarith
  push Not at hδ_le_B0; have hp1_le : p₁ ≤ π₁ - ε := hpos hδ_le_B0
  by_cases hδ_le_B : δ ≤ B₀ + 1 / ε
  · rw [twoPointCoshPotential_eq_one_of_abs_le (ε := ε) (B₀ := B₀) (δ := δ)
        (by rw [abs_of_nonneg hδ0]; exact hδ_le_B),
      twoPointCoshPotential_eq_one_of_abs_le (ε := ε) (B₀ := B₀) (δ := δ - 1 / π₂)
        (by rw [abs_le]; constructor <;> linarith)]
    obtain ⟨hα1_le, _, _, _⟩ := cosh_step_bounds hπ₁ hπ₂ hε0 hεγ (a := 0)
    have hΨ1_le : twoPointCoshPotential ε B₀ (δ + 1 / π₁) ≤ 1 + ((ε / 8) / π₁) ^ 2 := by
      have h1 : twoPointCoshPotential ε B₀ (δ + 1 / π₁) ≤ Real.cosh ((ε / 8) / π₁) := by
        rw [twoPointCoshPotential_def, Real.cosh_le_cosh,
          abs_of_nonneg (mul_nonneg (by positivity) (le_max_right _ (0 : ℝ))),
          abs_of_nonneg (show 0 ≤ (ε / 8) / π₁ by positivity), abs_of_nonneg (by positivity),
          show (ε / 8) / π₁ = (ε / 8) * (1 / π₁) by ring]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hinv1_pos.le) (by positivity)
      have h2 := Real.cosh_add_le_add_mul_sinh_add_sq_mul_cosh (a := 0) (b := (ε / 8) / π₁)
        (by rw [abs_of_nonneg (by positivity)]; linarith)
      simp only [zero_add, Real.cosh_zero, Real.sinh_zero, mul_zero, add_zero, mul_one] at h2
      exact h1.trans h2
    have hmul : p₁ * ((ε / 8) / π₁) ^ 2 ≤ (ε / 8) ^ 2 * (1 / π₁ + 1 / π₂) :=
      calc p₁ * ((ε / 8) / π₁) ^ 2 ≤ π₁ * ((ε / 8) / π₁) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (ε / 8) ^ 2 * (1 / π₁) := by field_simp
        _ ≤ (ε / 8) ^ 2 * (1 / π₁ + 1 / π₂) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hΨ1_le hp₁, show (ε / 8) ^ 2 * (1 / π₁ + 1 / π₂) =
      (1 / 4 : ℝ) * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) by ring]
  push Not at hδ_le_B; set a : ℝ := (ε / 8) * (δ - (B₀ + 1 / ε))
  have ha_pos : 0 < a := mul_pos (by positivity) (sub_pos.mpr hδ_le_B)
  rw [show twoPointCoshPotential ε B₀ δ = Real.cosh a by
      rw [twoPointCoshPotential_def, abs_of_nonneg hδ0, max_eq_left (sub_nonneg.mpr hδ_le_B.le)],
    show twoPointCoshPotential ε B₀ (δ + 1 / π₁) = Real.cosh (a + (ε / 8) / π₁) by
      rw [twoPointCoshPotential_def, abs_of_nonneg (by positivity), max_eq_left (by linarith)]
      congr 1; dsimp [a]; ring,
    show twoPointCoshPotential ε B₀ (δ - 1 / π₂) = Real.cosh (max (a - (ε / 8) / π₂) 0) by
      rw [twoPointCoshPotential_def, abs_of_nonneg (by linarith)]
      congr 1; rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]; congr 1; dsimp [a]; ring]
  by_cases hcosh2 : 2 ≤ Real.cosh a
  · linarith [twoPoint_cosh_step_large hπ₁ hπ₂ hπ hε0 hεγ hp₁ hp₂ hp hp1_le ha_pos hcosh2,
      mul_le_mul_of_nonneg_left (cosh_max_zero_le_cosh (a - (ε / 8) / π₂)) hp₂]
  · exact twoPoint_cosh_step_small hπ₁ hπ₂ hπ hε0 hεγ hp₁ hp₂ hp hp1_le ha_pos (lt_of_not_ge hcosh2)

/-- One-step contraction for `twoPointCoshPotential` under drift `ε` outside `[-B₀, B₀]`. -/
theorem twoPointCoshPotential_step_le {π₁ π₂ ε B₀ δ p₁ p₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1)
    (hpos : B₀ < δ → p₁ ≤ π₁ - ε) (hneg : δ < -B₀ → p₂ ≤ π₂ - ε) :
    p₁ * twoPointCoshPotential ε B₀ (δ + 1 / π₁) +
      p₂ * twoPointCoshPotential ε B₀ (δ - 1 / π₂) ≤
      (1 - (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) * twoPointCoshPotential ε B₀ δ +
        3 * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) := by
  rcases le_total 0 δ with hδ | hδ
  · exact twoPointCoshPotential_step_le_nonneg hπ₁ hπ₂ hπ hε0 hεγ hB₀ hδ hp₁ hp₂ hp hpos
  · have hsym := twoPointCoshPotential_step_le_nonneg hπ₂ hπ₁ (by linarith) hε0
      (by rwa [add_comm]) hB₀ (neg_nonneg.mpr hδ) hp₂ hp₁ (by linarith) (fun h ↦ hneg (by linarith))
    rw [show twoPointCoshPotential ε B₀ (-δ + 1 / π₂) = twoPointCoshPotential ε B₀ (δ - 1 / π₂) by
        rw [← twoPointCoshPotential_neg]; congr 1; ring,
      show twoPointCoshPotential ε B₀ (-δ - 1 / π₁) = twoPointCoshPotential ε B₀ (δ + 1 / π₁) by
        rw [← twoPointCoshPotential_neg]; congr 1; ring,
      twoPointCoshPotential_neg, add_comm (1 / π₂) (1 / π₁)] at hsym
    linarith

/-- Pointwise comparison converting an adaptive lazy rate `q ∈ [q_min, q_max]` with threshold `3`
into a uniform contraction at rate `q_min * c` with threshold `3 + 2 * (q_max / q_min)`. -/
theorem lazy_contraction_le {Z c q q_min q_max : ℝ} (hZ : 1 ≤ Z) (hc : 0 ≤ c)
    (hq_min_pos : 0 < q_min) (hq_lo : q_min ≤ q) (hq_hi : q ≤ q_max) :
    (1 - q) * Z + q * ((1 - c) * Z + 3 * c) ≤
      (1 - q_min * c) * Z + q_min * c * (3 + 2 * (q_max / q_min)) := by
  rw [show (1 - q) * Z + q * ((1 - c) * Z + 3 * c) = Z - q * c * (Z - 3) by ring,
    show (1 - q_min * c) * Z + q_min * c * (3 + 2 * (q_max / q_min)) =
      Z - q_min * c * (Z - 3) + 2 * q_max * c by field_simp; ring]
  rcases le_total 3 Z with hZ3 | hZ3
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq_lo) (mul_nonneg hc (sub_nonneg.mpr hZ3)),
      mul_nonneg (le_trans (hq_min_pos.le.trans hq_lo) hq_hi) hc]
  · have hdiff : 0 ≤ 3 - Z := sub_nonneg.mpr hZ3
    have h1 : q * c * (3 - Z) ≤ q_max * c * 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_hi hc) hdiff).trans
        (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (le_trans (hq_min_pos.le.trans hq_lo) hq_hi) hc))
    linarith [mul_nonneg (mul_nonneg hq_min_pos.le hc) hdiff]

/-- One-step contraction for `twoPointCoshPotential` under a lazy step `q ∈ [q_min, q_max]`. -/
theorem twoPointCoshPotential_lazy_step_le {π₁ π₂ ε B₀ δ p₁ p₂ q q_min q_max : ℝ}
    (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε)
    (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ = 1) (hpos : B₀ < δ → p₁ ≤ π₁ - ε) (hneg : δ < -B₀ → p₂ ≤ π₂ - ε)
    (hq_min_pos : 0 < q_min) (hq_lo : q_min ≤ q) (hq_hi : q ≤ q_max) :
    (1 - q) * twoPointCoshPotential ε B₀ δ +
      q * (p₁ * twoPointCoshPotential ε B₀ (δ + 1 / π₁) +
        p₂ * twoPointCoshPotential ε B₀ (δ - 1 / π₂)) ≤
      (1 - q_min * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂))) * twoPointCoshPotential ε B₀ δ +
        q_min * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) * (3 + 2 * (q_max / q_min)) := by
  linarith [add_le_add_right (mul_le_mul_of_nonneg_left
      (twoPointCoshPotential_step_le hπ₁ hπ₂ hπ hε0 hεγ hB₀ hp₁ hp₂ hp hpos hneg)
      (hq_min_pos.le.trans hq_lo)) ((1 - q) * twoPointCoshPotential ε B₀ δ),
    lazy_contraction_le (c := (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂))
      (one_le_twoPointCoshPotential ε B₀ δ) (by positivity) hq_min_pos hq_lo hq_hi]

/-- One-step contraction for the unshifted potential `Real.cosh ((ε / 8) * δ)` when
`|π₁ - p₁| * (1 / π₁ + 1 / π₂) ≤ 1`. -/
theorem cosh_twoPoint_step_le {π₁ π₂ ε δ p₁ p₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (hb_upper : |π₁ - p₁| * (1 / π₁ + 1 / π₂) ≤ 1)
    (hpos : 0 < δ → p₁ ≤ π₁ - ε) (hneg : δ < 0 → p₂ ≤ π₂ - ε) :
    p₁ * Real.cosh ((ε / 8) * (δ + 1 / π₁)) + p₂ * Real.cosh ((ε / 8) * (δ - 1 / π₂)) ≤
      (1 - (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) * Real.cosh ((ε / 8) * δ) +
        2 * ((1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)) := by
  have hcomb := weighted_cosh_step_sub_le hπ₁ hπ₂ hπ hε0 hεγ hp₁ hp₂ hp (a := (ε / 8) * δ)
  set γ : ℝ := 1 / π₁ + 1 / π₂; set α : ℝ := ε / 8; set b : ℝ := π₁ - p₁
  have hγpos : 0 < γ := by positivity
  have hα_pos : 0 < α := by positivity
  rw [show α * δ + α / π₁ = α * (δ + 1 / π₁) by ring,
    show α * δ - α / π₂ = α * (δ - 1 / π₂) by ring] at hcomb
  have hlin_bound : -(α * b * γ) * Real.sinh (α * δ) ≤ -(α * ε * γ) * |Real.sinh (α * δ)| := by
    rcases lt_trichotomy δ 0 with hδlt | rfl | hδgt
    · have hsn := Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα_pos.le hδlt.le)
      rw [abs_of_nonpos hsn]
      linarith [hneg hδlt, mul_nonneg (mul_nonneg (show 0 ≤ α * γ by positivity)
        (show 0 ≤ -b - ε by linarith [hneg hδlt])) (neg_nonneg.mpr hsn)]
    · simp
    · have hsn := Real.sinh_nonneg_iff.mpr (mul_nonneg hα_pos.le hδgt.le)
      rw [abs_of_nonneg hsn]
      linarith [hpos hδgt, mul_nonneg (mul_nonneg (show 0 ≤ α * γ by positivity)
        (show 0 ≤ b - ε by linarith [hpos hδgt])) hsn]
  have hquad_le : α ^ 2 * (γ + b * (1 / π₂ ^ 2 - 1 / π₁ ^ 2)) ≤ 2 * α ^ 2 * γ := by
    have habs_diff : |1 / π₂ ^ 2 - 1 / π₁ ^ 2| ≤ γ ^ 2 := by
      have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / π₁ by positivity)
        (show 1 / π₁ ≤ γ by linarith [show (0 : ℝ) < 1 / π₂ by positivity]) 2
      have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / π₂ by positivity)
        (show 1 / π₂ ≤ γ by linarith [show (0 : ℝ) < 1 / π₁ by positivity]) 2
      rw [abs_le]
      exact ⟨by linarith [show 1 / π₁ ^ 2 = (1 / π₁) ^ 2 by ring,
          show (0 : ℝ) ≤ 1 / π₂ ^ 2 by positivity],
        by linarith [show 1 / π₂ ^ 2 = (1 / π₂) ^ 2 by ring,
          show (0 : ℝ) ≤ 1 / π₁ ^ 2 by positivity]⟩
    have hprod_le : b * (1 / π₂ ^ 2 - 1 / π₁ ^ 2) ≤ γ :=
      calc b * (1 / π₂ ^ 2 - 1 / π₁ ^ 2) ≤ |b| * |1 / π₂ ^ 2 - 1 / π₁ ^ 2| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |b| * γ ^ 2 := mul_le_mul_of_nonneg_left habs_diff (abs_nonneg b)
        _ = (|b| * γ) * γ := by ring
        _ ≤ 1 * γ := mul_le_mul_of_nonneg_right hb_upper hγpos.le
        _ = γ := one_mul γ
    exact (mul_le_mul_of_nonneg_left (show γ + b * (1 / π₂ ^ 2 - 1 / π₁ ^ 2) ≤ 2 * γ by linarith)
      (sq_nonneg α)).trans_eq (by ring)
  have hqmul := mul_le_mul_of_nonneg_right hquad_le (Real.cosh_pos (α * δ)).le
  have hsinh_low := mul_le_mul_of_nonpos_left (Real.cosh_sub_one_le_abs_sinh (α * δ))
    (neg_nonpos.mpr (show 0 ≤ α * ε * γ by positivity))
  rw [show α * ε * γ = (1 / 8 : ℝ) * ε ^ 2 * γ by dsimp [α]; ring] at hlin_bound hsinh_low
  rw [show 2 * α ^ 2 * γ = (1 / 32 : ℝ) * ε ^ 2 * γ by dsimp [α]; ring] at hqmul
  linarith [mul_nonneg (show (0 : ℝ) ≤ (1 / 32) * ε ^ 2 * γ by positivity)
    (Real.cosh_pos (α * δ)).le]

end OneStepContraction

/-! ### Filtered-process expectation and tail concentration theorems -/

section FilteredConcentration

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma measureReal_le_two_mul_exp_neg_of_markov [IsFiniteMeasure μ]
    {f : Ω → ℝ} {s : Set Ω} {M x : ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    (hM : ∫ ω, f ω ∂μ ≤ M) (hsub : s ⊆ {ω | Real.exp (x / 8) / 2 ≤ f ω}) :
    μ.real s ≤ 2 * M * Real.exp (-(x / 8)) := by
  have hmul : (Real.exp (x / 8) / 2) * μ.real s ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf_nn) hf_int _).trans hM)
  have hexp_pos : 0 < Real.exp (x / 8) := Real.exp_pos _
  rw [Real.exp_neg]
  calc μ.real s = (2 * (Real.exp (x / 8))⁻¹) * ((Real.exp (x / 8) / 2) * μ.real s) := by field_simp
    _ ≤ (2 * (Real.exp (x / 8))⁻¹) * M := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 2 * M * (Real.exp (x / 8))⁻¹ := by ring

/-- Exponential Markov tail bound for `B₀ + (x + 1) / ε ≤ |X ω|`. -/
theorem measureReal_abs_ge_add_succ_div_le_of_integral_twoPointCoshPotential_le
    [IsFiniteMeasure μ] {ε B₀ M x : ℝ} {X : Ω → ℝ} (hε : 0 < ε)
    (hint : Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (X ω)) μ)
    (hM : ∫ ω, twoPointCoshPotential ε B₀ (X ω) ∂μ ≤ M) :
    μ.real {ω | B₀ + (x + 1) / ε ≤ |X ω|} ≤ 2 * M * Real.exp (-(x / 8)) :=
  measureReal_le_two_mul_exp_neg_of_markov (fun ω ↦ (twoPointCoshPotential_pos ε B₀ (X ω)).le)
    hint hM (fun _ hω ↦ exp_div_two_le_twoPointCoshPotential_of_le_abs hε hω)

/-- Exponential Markov tail bound for `B₀ + x / ε ≤ |X ω|`. -/
theorem measureReal_abs_ge_add_div_le_of_integral_twoPointCoshPotential_le
    [IsFiniteMeasure μ] {ε B₀ M x : ℝ} {X : Ω → ℝ} (hε : 0 < ε)
    (hint : Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (X ω)) μ)
    (hM : ∫ ω, twoPointCoshPotential ε B₀ (X ω) ∂μ ≤ M) :
    μ.real {ω | B₀ + x / ε ≤ |X ω|} ≤ 2 * M * Real.exp (1 / 8) * Real.exp (-(x / 8)) := by
  have h := measureReal_abs_ge_add_succ_div_le_of_integral_twoPointCoshPotential_le
    (x := x - 1) hε hint hM
  rw [show {ω | B₀ + (x - 1 + 1) / ε ≤ |X ω|} = {ω | B₀ + x / ε ≤ |X ω|} by
      simp only [sub_add_cancel],
    show Real.exp (-((x - 1) / 8)) = Real.exp (1 / 8) * Real.exp (-(x / 8)) by
      rw [← Real.exp_add]; congr 1; ring] at h
  linarith

/-- Exponential Markov tail bound from an integral bound on `Real.cosh ((ε / 8) * X ω)`. -/
theorem measureReal_abs_ge_div_le_of_integral_cosh_le
    [IsFiniteMeasure μ] {ε M x : ℝ} {X : Ω → ℝ} (hε : 0 < ε)
    (hint : Integrable (fun ω ↦ Real.cosh ((ε / 8) * X ω)) μ)
    (hM : ∫ ω, Real.cosh ((ε / 8) * X ω) ∂μ ≤ M) :
    μ.real {ω | x / ε ≤ |X ω|} ≤ 2 * M * Real.exp (-(x / 8)) := by
  refine measureReal_le_two_mul_exp_neg_of_markov (fun ω ↦ (Real.cosh_pos _).le) hint hM ?_
  intro ω hω; by_cases hx : 0 ≤ x
  · have h1 : 0 ≤ x / 8 := by positivity
    refine (show Real.exp (x / 8) / 2 ≤ Real.cosh (x / 8) by
      simpa only [abs_of_nonneg h1] using Real.exp_abs_div_two_le_cosh (x / 8)).trans ?_
    rw [Real.cosh_le_cosh, abs_of_nonneg h1, abs_mul, abs_of_nonneg (by positivity)]
    calc x / 8 = (ε / 8) * (x / ε) := by field_simp
      _ ≤ (ε / 8) * |X ω| := mul_le_mul_of_nonneg_left hω (by positivity)
  · change Real.exp (x / 8) / 2 ≤ Real.cosh ((ε / 8) * X ω)
    linarith [Real.exp_lt_one_iff.mpr (show x / 8 < 0 by linarith),
      Real.one_le_cosh ((ε / 8) * X ω)]

/-- Time-uniform shifted-potential expectation bound for an active two-point process. -/
theorem integral_twoPointCoshPotential_le_of_condExp_step_le [IsProbabilityMeasure μ]
    {π₁ π₂ ε B₀ M : ℝ} {δ p₁ p₂ : ℕ → Ω → ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1)
    (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀) (hM3 : 3 ≤ M)
    (hint : ∀ t, Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (δ t ω)) μ)
    (h0 : ∫ ω, twoPointCoshPotential ε B₀ (δ 0 ω) ∂μ ≤ M)
    (hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1)
    (hdrift : ∀ t, ∀ᵐ ω ∂μ, (B₀ < δ t ω → p₁ t ω ≤ π₁ - ε) ∧ (δ t ω < -B₀ → p₂ t ω ≤ π₂ - ε))
    (hcond : ∀ t, μ[fun ω ↦ twoPointCoshPotential ε B₀ (δ (t + 1) ω) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ p₁ t ω * twoPointCoshPotential ε B₀ (δ t ω + 1 / π₁) +
        p₂ t ω * twoPointCoshPotential ε B₀ (δ t ω - 1 / π₂)) :
    ∀ t, ∫ ω, twoPointCoshPotential ε B₀ (δ t ω) ∂μ ≤ M := by
  obtain ⟨hc_pos, hc_lt1⟩ := contractionRate_pos_and_lt_one hπ₁ hπ₂ hπ hε0 hεγ
  set c : ℝ := (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)
  refine fun t ↦ PaperLib.ProbabilityTheory.integral_le_of_condExp_le_from (ℱ := ℱ) (s := 0)
    (α := 1 - c) (β := 3 * c) (by linarith) (by linarith) (fun k _ ↦ hint k) (fun k _ ↦ ?_) h0
    (by rw [sub_sub_cancel, mul_div_cancel_right₀ _ hc_pos.ne']; exact hM3) t (Nat.zero_le t)
  filter_upwards [hcond k, hp k, hdrift k] with ω hω ⟨hp1, hp2, hpsum⟩ ⟨hpos, hneg⟩
  exact hω.trans (twoPointCoshPotential_step_le hπ₁ hπ₂ hπ hε0 hεγ hB₀ hp1 hp2 hpsum hpos hneg)

/-- Time-uniform exponential tail bounds for an active two-point process (`|δ 0| ≤ B₀ + 1 / ε`). -/
theorem measureReal_abs_ge_of_twoPoint_active_step [IsProbabilityMeasure μ]
    {π₁ π₂ ε B₀ : ℝ} {δ p₁ p₂ : ℕ → Ω → ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1)
    (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀)
    (hint : ∀ t, Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (δ t ω)) μ)
    (h0 : ∀ᵐ ω ∂μ, |δ 0 ω| ≤ B₀ + 1 / ε)
    (hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1)
    (hdrift : ∀ t, ∀ᵐ ω ∂μ, (B₀ < δ t ω → p₁ t ω ≤ π₁ - ε) ∧ (δ t ω < -B₀ → p₂ t ω ≤ π₂ - ε))
    (hcond : ∀ t, μ[fun ω ↦ twoPointCoshPotential ε B₀ (δ (t + 1) ω) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ p₁ t ω * twoPointCoshPotential ε B₀ (δ t ω + 1 / π₁) +
        p₂ t ω * twoPointCoshPotential ε B₀ (δ t ω - 1 / π₂)) :
    ∀ t x, μ.real {ω | B₀ + (x + 1) / ε ≤ |δ t ω|} ≤ 6 * Real.exp (-(x / 8)) ∧
        μ.real {ω | B₀ + x / ε ≤ |δ t ω|} ≤ 6 * Real.exp (1 / 8) * Real.exp (-(x / 8)) := by
  have hint0 : ∫ ω, twoPointCoshPotential ε B₀ (δ 0 ω) ∂μ ≤ 3 := by
    rw [integral_congr_ae (h0.mono fun ω hω ↦ twoPointCoshPotential_eq_one_of_abs_le hω),
      integral_const, probReal_univ, smul_eq_mul, mul_one]; norm_num
  have hbd := integral_twoPointCoshPotential_le_of_condExp_step_le (ℱ := ℱ)
    hπ₁ hπ₂ hπ hε0 hεγ hB₀ le_rfl hint hint0 hp hdrift hcond
  have h23 : (2 : ℝ) * 3 = 6 := by norm_num
  exact fun t x ↦
    ⟨by simpa only [h23] using
      measureReal_abs_ge_add_succ_div_le_of_integral_twoPointCoshPotential_le hε0 (hint t) (hbd t),
     by simpa only [h23] using
      measureReal_abs_ge_add_div_le_of_integral_twoPointCoshPotential_le hε0 (hint t) (hbd t)⟩

/-- Time-uniform shifted-potential expectation bound for an adaptive lazy two-point process. -/
theorem integral_twoPointCoshPotential_le_of_condExp_lazy_step_le [IsProbabilityMeasure μ]
    {π₁ π₂ ε B₀ q_min q_max M : ℝ} {δ p₁ p₂ q : ℕ → Ω → ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀)
    (hq_min_pos : 0 < q_min) (hq_max_le : q_max ≤ 1) (hM : 3 + 2 * (q_max / q_min) ≤ M)
    (hint : ∀ t, Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (δ t ω)) μ)
    (h0 : ∫ ω, twoPointCoshPotential ε B₀ (δ 0 ω) ∂μ ≤ M)
    (hq : ∀ t, ∀ᵐ ω ∂μ, q_min ≤ q t ω ∧ q t ω ≤ q_max)
    (hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1)
    (hdrift : ∀ t, ∀ᵐ ω ∂μ, (B₀ < δ t ω → p₁ t ω ≤ π₁ - ε) ∧ (δ t ω < -B₀ → p₂ t ω ≤ π₂ - ε))
    (hcond : ∀ t, μ[fun ω ↦ twoPointCoshPotential ε B₀ (δ (t + 1) ω) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 - q t ω) * twoPointCoshPotential ε B₀ (δ t ω) +
        q t ω * (p₁ t ω * twoPointCoshPotential ε B₀ (δ t ω + 1 / π₁) +
          p₂ t ω * twoPointCoshPotential ε B₀ (δ t ω - 1 / π₂))) :
    ∀ t, ∫ ω, twoPointCoshPotential ε B₀ (δ t ω) ∂μ ≤ M := by
  obtain ⟨hc_pos, hc_lt1⟩ := contractionRate_pos_and_lt_one hπ₁ hπ₂ hπ hε0 hεγ
  set c : ℝ := (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)
  have hq_min_le_one : q_min ≤ 1 := by obtain ⟨_, h1, h2⟩ := (hq 0).exists; linarith
  have hqc_pos : 0 < q_min * c := mul_pos hq_min_pos hc_pos
  have hqc_lt1 : q_min * c < 1 :=
    (mul_le_mul_of_nonneg_right hq_min_le_one hc_pos.le).trans_lt (by rwa [one_mul])
  refine fun t ↦ PaperLib.ProbabilityTheory.integral_le_of_condExp_le_from (ℱ := ℱ) (s := 0)
    (α := 1 - q_min * c) (β := q_min * c * (3 + 2 * (q_max / q_min))) (by linarith) (by linarith)
    (fun k _ ↦ hint k) (fun k _ ↦ ?_) h0
    (by rw [sub_sub_cancel, mul_div_cancel_left₀ _ hqc_pos.ne']; exact hM) t (Nat.zero_le t)
  filter_upwards [hcond k, hq k, hp k, hdrift k] with ω hω ⟨hqlo, hqhi⟩ ⟨hp1, hp2, hpsum⟩
    ⟨hpos, hneg⟩
  exact hω.trans (twoPointCoshPotential_lazy_step_le hπ₁ hπ₂ hπ hε0 hεγ hB₀ hp1 hp2 hpsum
    hpos hneg hq_min_pos hqlo hqhi)

/-- Time-uniform exponential tail bounds for an adaptive lazy two-point process. -/
theorem measureReal_abs_ge_of_twoPoint_lazy_step [IsProbabilityMeasure μ]
    {π₁ π₂ ε B₀ q_min q_max : ℝ} {δ p₁ p₂ q : ℕ → Ω → ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (hπ : π₁ + π₂ = 1) (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hB₀ : 0 ≤ B₀)
    (hq_min_pos : 0 < q_min) (hq_max_le : q_max ≤ 1)
    (hint : ∀ t, Integrable (fun ω ↦ twoPointCoshPotential ε B₀ (δ t ω)) μ)
    (h0 : ∀ᵐ ω ∂μ, |δ 0 ω| ≤ B₀ + 1 / ε)
    (hq : ∀ t, ∀ᵐ ω ∂μ, q_min ≤ q t ω ∧ q t ω ≤ q_max)
    (hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1)
    (hdrift : ∀ t, ∀ᵐ ω ∂μ, (B₀ < δ t ω → p₁ t ω ≤ π₁ - ε) ∧ (δ t ω < -B₀ → p₂ t ω ≤ π₂ - ε))
    (hcond : ∀ t, μ[fun ω ↦ twoPointCoshPotential ε B₀ (δ (t + 1) ω) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 - q t ω) * twoPointCoshPotential ε B₀ (δ t ω) +
        q t ω * (p₁ t ω * twoPointCoshPotential ε B₀ (δ t ω + 1 / π₁) +
          p₂ t ω * twoPointCoshPotential ε B₀ (δ t ω - 1 / π₂))) :
    ∀ t x, μ.real {ω | B₀ + (x + 1) / ε ≤ |δ t ω|} ≤
          2 * (3 + 2 * (q_max / q_min)) * Real.exp (-(x / 8)) ∧
        μ.real {ω | B₀ + x / ε ≤ |δ t ω|} ≤
          2 * (3 + 2 * (q_max / q_min)) * Real.exp (1 / 8) * Real.exp (-(x / 8)) := by
  have hq_le : q_min ≤ q_max := by obtain ⟨_, h1, h2⟩ := (hq 0).exists; exact h1.trans h2
  have hint0 : ∫ ω, twoPointCoshPotential ε B₀ (δ 0 ω) ∂μ ≤ 3 + 2 * (q_max / q_min) := by
    rw [integral_congr_ae (h0.mono fun ω hω ↦ twoPointCoshPotential_eq_one_of_abs_le hω),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [div_nonneg (hq_min_pos.le.trans hq_le) hq_min_pos.le]
  have hbd := integral_twoPointCoshPotential_le_of_condExp_lazy_step_le (ℱ := ℱ)
    hπ₁ hπ₂ hπ hε0 hεγ hB₀ hq_min_pos hq_max_le le_rfl hint hint0 hq hp hdrift hcond
  exact fun t x ↦
    ⟨measureReal_abs_ge_add_succ_div_le_of_integral_twoPointCoshPotential_le hε0 (hint t) (hbd t),
     measureReal_abs_ge_add_div_le_of_integral_twoPointCoshPotential_le hε0 (hint t) (hbd t)⟩

/-- Time-uniform unshifted potential expectation bound `∫ ω, Real.cosh ((ε / 8) * δ t ω) ∂μ ≤ M`. -/
theorem integral_cosh_twoPoint_le_of_condExp_step_le [IsProbabilityMeasure μ]
    {π₁ π₂ ε M : ℝ} {δ p₁ p₂ : ℕ → Ω → ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1)
    (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1) (hM2 : 2 ≤ M)
    (hint : ∀ t, Integrable (fun ω ↦ Real.cosh ((ε / 8) * δ t ω)) μ)
    (h0 : ∫ ω, Real.cosh ((ε / 8) * δ 0 ω) ∂μ ≤ M)
    (hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1)
    (hb_upper : ∀ t, ∀ᵐ ω ∂μ, |π₁ - p₁ t ω| * (1 / π₁ + 1 / π₂) ≤ 1)
    (hdrift : ∀ t, ∀ᵐ ω ∂μ, (0 < δ t ω → p₁ t ω ≤ π₁ - ε) ∧ (δ t ω < 0 → p₂ t ω ≤ π₂ - ε))
    (hcond : ∀ t, μ[fun ω ↦ Real.cosh ((ε / 8) * δ (t + 1) ω) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ p₁ t ω * Real.cosh ((ε / 8) * (δ t ω + 1 / π₁)) +
        p₂ t ω * Real.cosh ((ε / 8) * (δ t ω - 1 / π₂))) :
    ∀ t, ∫ ω, Real.cosh ((ε / 8) * δ t ω) ∂μ ≤ M := by
  obtain ⟨hc_pos, hc_lt1⟩ := contractionRate_pos_and_lt_one hπ₁ hπ₂ hπ hε0 hεγ
  set c : ℝ := (1 / 16) * ε ^ 2 * (1 / π₁ + 1 / π₂)
  refine fun t ↦ PaperLib.ProbabilityTheory.integral_le_of_condExp_le_from (ℱ := ℱ) (s := 0)
    (α := 1 - c) (β := 2 * c) (by linarith) (by linarith) (fun k _ ↦ hint k) (fun k _ ↦ ?_) h0
    (by rw [sub_sub_cancel, mul_div_cancel_right₀ _ hc_pos.ne']; exact hM2) t (Nat.zero_le t)
  filter_upwards [hcond k, hp k, hb_upper k, hdrift k] with ω hω ⟨hp1, hp2, hpsum⟩ hbu ⟨hpos, hneg⟩
  exact hω.trans (cosh_twoPoint_step_le hπ₁ hπ₂ hπ hε0 hεγ hp1 hp2 hpsum hbu hpos hneg)

/-- Time-uniform exponential tail bound for an unshifted two-point process starting at `δ 0 = 0`. -/
theorem measureReal_abs_ge_div_of_twoPoint_unshifted_step [IsProbabilityMeasure μ]
    {π₁ π₂ ε : ℝ} {δ p₁ p₂ : ℕ → Ω → ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) (hπ : π₁ + π₂ = 1)
    (hε0 : 0 < ε) (hεγ : ε * (1 / π₁ + 1 / π₂) ≤ 1)
    (hint : ∀ t, Integrable (fun ω ↦ Real.cosh ((ε / 8) * δ t ω)) μ)
    (h0 : ∀ᵐ ω ∂μ, δ 0 ω = 0)
    (hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1)
    (hb_upper : ∀ t, ∀ᵐ ω ∂μ, |π₁ - p₁ t ω| * (1 / π₁ + 1 / π₂) ≤ 1)
    (hdrift : ∀ t, ∀ᵐ ω ∂μ, (0 < δ t ω → p₁ t ω ≤ π₁ - ε) ∧ (δ t ω < 0 → p₂ t ω ≤ π₂ - ε))
    (hcond : ∀ t, μ[fun ω ↦ Real.cosh ((ε / 8) * δ (t + 1) ω) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ p₁ t ω * Real.cosh ((ε / 8) * (δ t ω + 1 / π₁)) +
        p₂ t ω * Real.cosh ((ε / 8) * (δ t ω - 1 / π₂))) :
    ∀ t x, μ.real {ω | x / ε ≤ |δ t ω|} ≤ 4 * Real.exp (-(x / 8)) := by
  have hint0 : ∫ ω, Real.cosh ((ε / 8) * δ 0 ω) ∂μ ≤ 2 := by
    rw [integral_congr_ae (h0.mono fun ω hω ↦ by rw [hω, mul_zero, Real.cosh_zero]),
      integral_const, probReal_univ, smul_eq_mul, mul_one]; norm_num
  have hbd := integral_cosh_twoPoint_le_of_condExp_step_le (ℱ := ℱ)
    hπ₁ hπ₂ hπ hε0 hεγ le_rfl hint hint0 hp hb_upper hdrift hcond
  exact fun t x ↦ by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      measureReal_abs_ge_div_le_of_integral_cosh_le hε0 (hint t) (hbd t)

end FilteredConcentration

/-! ### Nontrivial probability witnesses and sharpness counterexample -/

section Witnesses

/-- Concrete `[Nontrivial]` probability witness on `Bool` equipped with the fair Bernoulli measure
satisfying every hypothesis of `measureReal_abs_ge_of_twoPoint_active_step`. -/
theorem exists_nontrivial_twoPointCoshPotential_witness :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (δ p₁ p₂ : ℕ → Bool → ℝ),
      δ 1 true ≠ δ 1 false ∧
      (∀ t, Integrable (fun ω ↦ twoPointCoshPotential (1 / 4) 0 (δ t ω)) μ) ∧
      (∀ᵐ ω ∂μ, |δ 0 ω| ≤ 0 + 1 / (1 / 4)) ∧
      (∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1) ∧
      (∀ t, ∀ᵐ ω ∂μ,
        (0 < δ t ω → p₁ t ω ≤ 1 / 2 - 1 / 4) ∧ (δ t ω < -0 → p₂ t ω ≤ 1 / 2 - 1 / 4)) ∧
      (∀ t, μ[fun ω ↦ twoPointCoshPotential (1 / 4) 0 (δ (t + 1) ω) | ℱ t] =ᵐ[μ]
        fun ω ↦ p₁ t ω * twoPointCoshPotential (1 / 4) 0 (δ t ω + 1 / (1 / 2)) +
          p₂ t ω * twoPointCoshPotential (1 / 4) 0 (δ t ω - 1 / (1 / 2))) ∧
      (∀ t x, μ.real {ω | 0 + (x + 1) / (1 / 4) ≤ |δ t ω|} ≤ 6 * Real.exp (-(x / 8))) := by
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with hi hj <;> [exact le_rfl; exact bot_le; omega; exact le_rfl]
      le' := fun t ↦ by split_ifs <;> [exact bot_le; exact le_rfl] }
  let δ : ℕ → Bool → ℝ := fun t ω ↦ if Even t then 0 else if ω then 2 else -2
  let p₁ : ℕ → Bool → ℝ := fun t ω ↦ if Even t then 1 / 2 else if ω then 0 else 1
  let p₂ : ℕ → Bool → ℝ := fun t ω ↦ if Even t then 1 / 2 else if ω then 1 else 0
  have hint : ∀ t, Integrable (fun ω ↦ twoPointCoshPotential (1 / 4) 0 (δ t ω)) μ :=
    fun _ ↦ integrable_bernoulliMeasure _ _ _ _
  have h0 : ∀ᵐ ω ∂μ, |δ 0 ω| ≤ 0 + 1 / (1 / 4) := Eventually.of_forall fun ω ↦ by
    simp only [δ, Even.zero, ↓reduceIte, abs_zero]; norm_num
  have hp : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p₁ t ω ∧ 0 ≤ p₂ t ω ∧ p₁ t ω + p₂ t ω = 1 :=
    fun _ ↦ Eventually.of_forall fun ω ↦ by dsimp [p₁, p₂]; split_ifs <;> norm_num
  have hdrift : ∀ t, ∀ᵐ ω ∂μ,
      (0 < δ t ω → p₁ t ω ≤ 1 / 2 - 1 / 4) ∧ (δ t ω < -0 → p₂ t ω ≤ 1 / 2 - 1 / 4) :=
    fun _ ↦ Eventually.of_forall fun ω ↦ by
      dsimp [δ, p₁, p₂]; split_ifs <;> constructor <;> intro h <;> linarith
  have hcond_eq : ∀ t, μ[fun ω ↦ twoPointCoshPotential (1 / 4) 0 (δ (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ p₁ t ω * twoPointCoshPotential (1 / 4) 0 (δ t ω + 1 / (1 / 2)) +
        p₂ t ω * twoPointCoshPotential (1 / 4) 0 (δ t ω - 1 / (1 / 2)) := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0
      rw [show (fun ω ↦ twoPointCoshPotential (1 / 4) 0 (δ 1 ω)) =
          fun _ ↦ twoPointCoshPotential (1 / 4) 0 2 by ext ω; cases ω <;> simp [δ],
        show (fun ω ↦ p₁ 0 ω * twoPointCoshPotential (1 / 4) 0 (δ 0 ω + 1 / (1 / 2)) +
          p₂ 0 ω * twoPointCoshPotential (1 / 4) 0 (δ 0 ω - 1 / (1 / 2))) =
          fun _ ↦ twoPointCoshPotential (1 / 4) 0 2 by
            ext ω; simp [δ, p₁, p₂, twoPointCoshPotential_neg]; ring]
      exact Eventually.of_forall fun _ ↦ by rw [condExp_const (ℱ.le 0)]
    · have hFt : ℱ t = (inferInstance : MeasurableSpace Bool) := by simp [ℱ, ht0]; rfl
      rw [hFt, condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete (hint _)]
      refine Eventually.of_forall fun ω ↦ ?_; by_cases hte : Even t
      · simp [δ, p₁, p₂, show ¬ Even (t + 1) by rwa [Nat.even_add_one, not_not], hte]
        cases ω <;> simp <;> ring
      · simp [δ, p₁, p₂, show Even (t + 1) by rwa [Nat.even_add_one], hte]; cases ω <;> simp
  have htail := measureReal_abs_ge_of_twoPoint_active_step (ℱ := ℱ) (μ := μ)
    (π₁ := 1 / 2) (π₂ := 1 / 2) (ε := 1 / 4) (B₀ := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl hint h0 hp hdrift (fun t ↦ (hcond_eq t).le)
  exact ⟨ℱ, δ, p₁, p₂, by norm_num [δ], hint, h0, hp, hdrift, hcond_eq, fun t x ↦ (htail t x).1⟩

private def fairStep (b : Bool) : ℝ := if b then 2 else -2

private def fairPref (T k : ℕ) (ω : Fin T → Bool) : Fin T → Bool :=
  fun i ↦ if i.1 < k then ω i else false

private def fairWalk (T k : ℕ) (ω : Fin T → Bool) : ℝ :=
  ∑ i : Fin T, if i.1 < k then fairStep (ω i) else 0

private noncomputable def fairUniform (T : ℕ) : Measure (Fin T → Bool) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin T → Bool))

private def fairFiltration (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)) where
  seq k := MeasurableSpace.comap (fairPref T k) ⊤
  mono' i j hij := by
    dsimp only
    rw [show fairPref T i = fairPref T i ∘ fairPref T j by
      ext ω m; dsimp [fairPref]; split_ifs with h1 h2 <;> [rfl; omega; rfl],
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ _ _ := MeasurableSet.of_discrete

private lemma fairUniform_isProb (T : ℕ) : IsProbabilityMeasure (fairUniform T) := ⟨by
  simp only [fairUniform, Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true,
    Finset.card_univ]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)⟩

private lemma sum_fairWalk_split (T : ℕ) (f : ℝ → ℝ) :
    (∑ ω : Fin (T + 1) → Bool, f (∑ i : Fin (T + 1), fairStep (ω i))) =
      ∑ ω : Fin T → Bool,
        (f (2 + ∑ i : Fin T, fairStep (ω i)) + f (-2 + ∑ i : Fin T, fairStep (ω i))) := by
  let e : (Fin (T + 1) → Bool) ≃ Bool × (Fin T → Bool) :=
    { toFun := fun ω ↦ (ω 0, fun i ↦ ω i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun ω ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p ↦ f (fairStep p.1 + ∑ i : Fin T, fairStep (p.2 i)))
      (fun ω ↦ by simp [e, Fin.sum_univ_succ]), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [fairStep, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]

private lemma sum_fairWalk_moments (T : ℕ) :
    (∑ ω : Fin T → Bool, (∑ i : Fin T, fairStep (ω i)) ^ 2) = 4 * (T : ℝ) * 2 ^ T ∧
      (∑ ω : Fin T → Bool, (∑ i : Fin T, fairStep (ω i)) ^ 4) ≤ 48 * (T : ℝ) ^ 2 * 2 ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hcard : (∑ _ : Fin T → Bool, (1 : ℝ)) = 2 ^ T := by simp [Fintype.card_bool]
    refine ⟨?_, ?_⟩
    · rw [sum_fairWalk_split T (· ^ 2)]
      simp_rw [show ∀ x : ℝ, (2 + x) ^ 2 + (-2 + x) ^ 2 = 2 * x ^ 2 + 8 * 1 from fun _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, hcard]; push_cast; ring
    · rw [sum_fairWalk_split T (· ^ 4)]
      simp_rw [show ∀ x : ℝ, (2 + x) ^ 4 + (-2 + x) ^ 4 = 2 * x ^ 4 + 48 * x ^ 2 + 32 * 1 from
        fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, hcard]; push_cast
      nlinarith [ih.2, show (0 : ℝ) < 2 ^ T by positivity, Nat.cast_nonneg (α := ℝ) T,
        pow_succ (2 : ℝ) T]

private lemma sum_fairWalk_cosh (α : ℝ) (T : ℕ) :
    (∑ ω : Fin T → Bool, Real.cosh (α * ∑ i : Fin T, fairStep (ω i))) =
      (2 * Real.cosh (2 * α)) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_fairWalk_split T (fun x ↦ Real.cosh (α * x))]
    simp_rw [show ∀ x : ℝ, Real.cosh (α * (2 + x)) + Real.cosh (α * (-2 + x)) =
        (2 * Real.cosh (2 * α)) * Real.cosh (α * x) from fun x ↦ by
      rw [show α * (2 + x) = 2 * α + α * x by ring, show α * (-2 + x) = -(2 * α) + α * x by ring,
        Real.cosh_add, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]; ring,
      ← Finset.mul_sum, ih, pow_succ']

private lemma fairWalk_tail_card_ge {T : ℕ} (hT : 1 ≤ T) :
    (1 / 12 : ℝ) * 2 ^ T ≤ ((Finset.univ.filter fun ω : Fin T → Bool ↦
      2 * (T : ℝ) ≤ (∑ i : Fin T, fairStep (ω i)) ^ 2).card : ℝ) := by
  obtain ⟨hsum2, hsum4⟩ := sum_fairWalk_moments T
  let S : (Fin T → Bool) → ℝ := fun ω ↦ ∑ i : Fin T, fairStep (ω i)
  let A : Finset (Fin T → Bool) := Finset.univ.filter fun ω ↦ 2 * (T : ℝ) ≤ (S ω) ^ 2
  have hsplit : (∑ ω, (S ω) ^ 2) = (∑ ω ∈ A, (S ω) ^ 2) + ∑ ω ∈ Aᶜ, (S ω) ^ 2 := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hcomp_le : ∑ ω ∈ Aᶜ, (S ω) ^ 2 ≤ 2 * (T : ℝ) * 2 ^ T :=
    calc ∑ ω ∈ Aᶜ, (S ω) ^ 2 ≤ ∑ _ ∈ Aᶜ, (2 * (T : ℝ)) := Finset.sum_le_sum fun ω hω ↦ by
          simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_le] at hω; exact hω.le
      _ ≤ (Fintype.card (Fin T → Bool) : ℝ) * (2 * (T : ℝ)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
      _ = 2 * (T : ℝ) * 2 ^ T := by simp [Fintype.card_bool]; ring
  have hsumA4_le : ∑ ω ∈ A, ((S ω) ^ 2) ^ 2 ≤ 48 * (T : ℝ) ^ 2 * 2 ^ T := by
    linarith [Finset.sum_le_univ_sum_of_nonneg (s := A) (f := fun ω ↦ ((S ω) ^ 2) ^ 2)
        fun _ ↦ sq_nonneg _, Finset.sum_congr (s₁ := Finset.univ) (f := fun ω ↦ ((S ω) ^ 2) ^ 2)
        (g := fun ω ↦ (S ω) ^ 4) rfl fun _ _ ↦ by ring]
  have hsq_ge : (2 * (T : ℝ) * 2 ^ T) ^ 2 ≤ (A.card : ℝ) * (48 * (T : ℝ) ^ 2 * 2 ^ T) :=
    (pow_le_pow_left₀ (by positivity) (show 2 * (T : ℝ) * 2 ^ T ≤ ∑ ω ∈ A, (S ω) ^ 2 by linarith)
      2).trans (sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_left hsumA4_le (Nat.cast_nonneg _)))
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith [show (0 : ℝ) < 48 * (T : ℝ) ^ 2 * 2 ^ T by positivity]

private lemma fairUniform_setIntegral_eq (T : ℕ) (s : Finset (Fin T → Bool))
    (h : (Fin T → Bool) → ℝ) :
    ∫ ω in (s : Set (Fin T → Bool)), h ω ∂(fairUniform T) = (∑ ω ∈ s, h ω) / (2 ^ T : ℝ) := by
  have : IsProbabilityMeasure (fairUniform T) := fairUniform_isProb T
  rw [← integral_indicator MeasurableSet.of_discrete,
    integral_fintype (f := (s : Set (Fin T → Bool)).indicator h) Integrable.of_finite]
  have hpt : ∀ ω : Fin T → Bool, (fairUniform T).real {ω} • (s : Set (Fin T → Bool)).indicator h ω =
      (if ω ∈ s then h ω else 0) / (2 ^ T : ℝ) := fun ω ↦ by
    have hs1 : fairUniform T {ω} = (2 ^ T : ℝ≥0∞)⁻¹ := by
      rw [show fairUniform T {ω} = (Fintype.card (Fin T → Bool) : ℝ≥0∞)⁻¹ by
        simpa only [fairUniform, Finset.card_univ] using
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ω)]
      simp [Fintype.card_bool]
    rw [measureReal_def, hs1, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, div_eq_inv_mul]; by_cases hω : ω ∈ s <;> simp [hω]
  simp_rw [hpt]; rw [← Finset.sum_div, Finset.sum_ite_mem, Finset.univ_inter]

private lemma fairWalk_condExp_eq (T : ℕ) :
    ∀ k < T, ∀ f : ℝ → ℝ,
      (fairUniform T)[fun ω ↦ f (fairWalk T (k + 1) ω) | fairFiltration T k] =ᵐ[fairUniform T]
        fun ω ↦ (1 / 2 : ℝ) * f (fairWalk T k ω + 1 / (1 / 2)) +
          (1 / 2 : ℝ) * f (fairWalk T k ω - 1 / (1 / 2)) := by
  classical
  intro k hk f; have : IsProbabilityMeasure (fairUniform T) := fairUniform_isProb T
  let g : (Fin T → Bool) → ℝ := fun ω ↦ (1 / 2 : ℝ) * f (fairWalk T k ω + 1 / (1 / 2)) +
    (1 / 2 : ℝ) * f (fairWalk T k ω - 1 / (1 / 2))
  have hδk_pref : ∀ ω, fairWalk T k (fairPref T k ω) = fairWalk T k ω := fun ω ↦
    Finset.sum_congr rfl fun i _ ↦ by dsimp [fairPref]; split_ifs <;> simp
  have hg_meas : StronglyMeasurable[fairFiltration T k] g := by
    rw [show g = g ∘ fairPref T k by ext ω; dsimp [g]; rw [hδk_pref]]
    exact (Measurable.stronglyMeasurable (by intro s _; trivial)).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((fairFiltration T).le k) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  intro s hs _
  rw [← Set.coe_toFinset s, fairUniform_setIntegral_eq, fairUniform_setIntegral_eq]; congr 1
  let flip : (Fin T → Bool) → Fin T → Bool := fun ω ↦ Function.update ω ⟨k, hk⟩ (!ω ⟨k, hk⟩)
  have hflip_inv : Function.Involutive flip := fun ω ↦ by
    ext i; by_cases hi : i = ⟨k, hk⟩; · subst hi; simp [flip]
    · simp [flip, hi]
  have hflip_pref : ∀ ω, fairPref T k (flip ω) = fairPref T k ω := fun ω ↦ by
    ext i; dsimp [fairPref, flip]; split_ifs with hi
    · simp [show i ≠ ⟨k, hk⟩ from fun h ↦ by subst h; exact lt_irrefl k hi]
    · rfl
  have hflip_mem : ∀ ω, ω ∈ s.toFinset ↔ flip ω ∈ s.toFinset := by
    obtain ⟨t, _, rfl⟩ := hs; intro ω; simp [hflip_pref ω]
  have hδ_succ : ∀ ω, fairWalk T (k + 1) ω = fairWalk T k ω + fairStep (ω ⟨k, hk⟩) := fun ω ↦ by
    dsimp [fairWalk]
    rw [show fairStep (ω ⟨k, hk⟩) = ∑ i : Fin T, if i = ⟨k, hk⟩ then fairStep (ω i) else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : i.1 < k
    · simp [hlt, Nat.lt_succ_of_lt hlt,
        show i ≠ ⟨k, hk⟩ from fun h ↦ by subst h; exact lt_irrefl k hlt]
    · by_cases heq : i = ⟨k, hk⟩; · subst heq; simp
      · have : ¬ i.1 < k + 1 := by have : i.1 ≠ k := fun h ↦ heq (Fin.ext h); omega
        simp [hlt, heq, this]
  have hpair : ∀ ω, f (fairWalk T (k + 1) ω) + f (fairWalk T (k + 1) (flip ω)) = 2 * g ω :=
    fun ω ↦ by
      have hδ_flip : fairWalk T k (flip ω) = fairWalk T k ω := by
        rw [← hδk_pref (flip ω), hflip_pref, hδk_pref]
      rw [hδ_succ ω, hδ_succ (flip ω), hδ_flip, show flip ω ⟨k, hk⟩ = !ω ⟨k, hk⟩ by simp [flip]]
      dsimp [g, fairStep]
      cases ω ⟨k, hk⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
        one_div_one_div, ← sub_eq_add_neg] <;> ring
  have hsum_flip : ∑ ω ∈ s.toFinset, f (fairWalk T (k + 1) (flip ω)) =
      ∑ ω ∈ s.toFinset, f (fairWalk T (k + 1) ω) :=
    Finset.sum_nbij flip (fun ω hω ↦ (hflip_mem ω).mp hω)
      (fun _ _ _ _ hab ↦ hflip_inv.injective hab)
      (fun ω hω ↦ ⟨flip ω, (hflip_mem ω).mp hω, hflip_inv ω⟩) (fun _ _ ↦ rfl)
  linarith [show 2 * ∑ ω ∈ s.toFinset, g ω = 2 * ∑ ω ∈ s.toFinset, f (fairWalk T (k + 1) ω) by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun ω _ ↦ (hpair ω).symm, Finset.sum_add_distrib,
      hsum_flip]; ring]

/-- Sharpness counterexample showing that strict restoring drift `ε > 0` cannot be relaxed to
`ε = 0`: the fair (`p₁ = p₂ = 1 / 2`) two-point walk on `Fin T → Bool` achieves
`μ.real {ω | R ≤ |δ T ω|} ≥ 1 / 12` and `∫ ω, Real.cosh (α * δ T ω) ∂μ > M` for large `T`. -/
theorem exists_zero_drift_twoPoint_unbounded_witness (R : ℝ) {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ (T : ℕ), 1 ≤ T ∧
      let Ω := Fin T → Bool
      let μ : Measure Ω := Measure.uniformOfFinset (Finset.univ : Finset Ω)
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (δ : ℕ → Ω → ℝ),
        Nontrivial Ω ∧
        (∀ ω, δ 0 ω = 0) ∧
        (∀ k < T, ∀ f : ℝ → ℝ,
          μ[fun ω ↦ f (δ (k + 1) ω) | ℱ k] =ᵐ[μ]
            fun ω ↦ (1 / 2 : ℝ) * f (δ k ω + 1 / (1 / 2)) +
              (1 / 2 : ℝ) * f (δ k ω - 1 / (1 / 2))) ∧
        (1 / 12 : ℝ) ≤ μ.real {ω | R ≤ |δ T ω|} ∧
        M < ∫ ω, Real.cosh (α * δ T ω) ∂μ := by
  classical
  have hcosh_gt1 : 1 < Real.cosh (2 * α) := Real.one_lt_cosh.mpr (by positivity)
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, M < (Real.cosh (2 * α)) ^ T₁ :=
    ((tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hcosh_gt1)) (M + 1)).imp
      fun n hn ↦ by linarith [hn n le_rfl]
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt (R ^ 2 / 2)
  let T : ℕ := max 1 (max T₁ T₂); have hT1 : 1 ≤ T := le_max_left _ _
  have hR_le : R ^ 2 ≤ 2 * (T : ℝ) := by
    have : (T₂ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hM_lt : M < (Real.cosh (2 * α)) ^ T :=
    hT₁.trans_le (pow_le_pow_right₀ hcosh_gt1.le ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨T, hT1, ?_⟩
  have : IsProbabilityMeasure (fairUniform T) := fairUniform_isProb T
  have hδT_eq : ∀ ω : Fin T → Bool, fairWalk T T ω = ∑ i : Fin T, fairStep (ω i) := fun ω ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  have htail : (1 / 12 : ℝ) ≤ (fairUniform T).real {ω | R ≤ |fairWalk T T ω|} := by
    let A : Finset (Fin T → Bool) :=
      Finset.univ.filter fun ω ↦ 2 * (T : ℝ) ≤ (∑ i : Fin T, fairStep (ω i)) ^ 2
    have hA_sub : (A : Set (Fin T → Bool)) ⊆ {ω | R ≤ |fairWalk T T ω|} := fun ω hω ↦ by
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hsq : R ^ 2 ≤ |fairWalk T T ω| ^ 2 := by rw [sq_abs, hδT_eq ω]; linarith
      rcases le_total 0 R with hR0 | hR0
      · exact le_of_sq_le_sq hsq (abs_nonneg _)
      · exact hR0.trans (abs_nonneg _)
    have hμA : (fairUniform T).real (A : Set (Fin T → Bool)) = (A.card : ℝ) / (2 ^ T : ℝ) := by
      rw [fairUniform, measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]; simp [Fintype.card_bool]
    exact ((show (1 / 12 : ℝ) ≤ (fairUniform T).real (A : Set (Fin T → Bool)) by
      rw [hμA, le_div_iff₀ (by positivity)]; exact fairWalk_tail_card_ge hT1)).trans
      (measureReal_mono hA_sub)
  have hcosh_int : M < ∫ ω, Real.cosh (α * fairWalk T T ω) ∂(fairUniform T) := by
    rw [← setIntegral_univ, ← Finset.coe_univ, fairUniform_setIntegral_eq,
      show (∑ ω : Fin T → Bool, Real.cosh (α * fairWalk T T ω)) = (2 * Real.cosh (2 * α)) ^ T by
        simpa only [hδT_eq] using sum_fairWalk_cosh α T,
      mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    exact hM_lt
  exact ⟨fairFiltration T, fairWalk T,
    ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h ⟨0, hT1⟩⟩,
    fun ω ↦ by simp [fairWalk], fairWalk_condExp_eq T, htail, hcosh_int⟩

end Witnesses

end ProbabilityTheory
