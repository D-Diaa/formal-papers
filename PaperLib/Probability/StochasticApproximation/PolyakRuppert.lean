module

public import PaperLib.Probability.StochasticApproximation.RobbinsMonro

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Polyak–Ruppert Trajectory Averaging and Polyak–Juditsky Asymptotic Optimality

Polyak–Ruppert trajectory averages, Abelian summation-by-parts decompositions for linear stochastic
approximation recursions, and Polyak–Juditsky step-size-free `O(1 / (n + 1))` mean-square
convergence rates and exact asymptotic variance across slow polynomial step-size exponents
`p ∈ (1 / 2, 1)` in arbitrary complete real inner product spaces.

## Main declarations

* `ProbabilityTheory.polyakRuppertAvg`, `ProbabilityTheory.polyakJuditskyRemainder`,
  `ProbabilityTheory.tendsto_polyakRuppertAvg`,
  `ProbabilityTheory.gladyshev_polyakRuppertAvg_ae_tendsto`,
  `ProbabilityTheory.exists_not_tendsto_and_tendsto_polyakRuppertAvg`.
* `ProbabilityTheory.linearMap_polyakRuppertAvg_sub_eq_remainder_sub_noise`,
  `ProbabilityTheory.apply_polyakRuppertAvg_sub_eq_remainder_sub_noise`,
  `ProbabilityTheory.apply_polyakRuppertAvg_sub_eq_sum_by_parts`,
  `ProbabilityTheory.apply_polyakRuppertAvg_robbinsMonroIter_sub_eq`.
* `ProbabilityTheory.tendsto_polyakJuditskyRemainder_l2`,
  `ProbabilityTheory.polyakJuditsky_l2_rate`, `ProbabilityTheory.polyakJuditsky_limsup_le`,
  `ProbabilityTheory.tendsto_polyakJuditsky_asymptotic_variance`,
  `ProbabilityTheory.tendsto_polyakRuppertAvg_gain_one_fourth_zero`.
-/
public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Polyak–Ruppert trajectory averages and transient telescoping remainder -/
section AvgMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Polyak–Ruppert arithmetic trajectory average
`x̄_n = ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), x k` of `x : ℕ → E` in a real module `E`. -/
noncomputable def polyakRuppertAvg (x : ℕ → E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), x k

/-- Evaluation formula for `ProbabilityTheory.polyakRuppertAvg` as the arithmetic mean of the
first `n + 1` terms `x 0, ..., x n`. -/
@[simp low, grind =] theorem polyakRuppertAvg_apply (x : ℕ → E) (n : ℕ) :
    polyakRuppertAvg x n = ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), x k := by rfl

/-- At step `0`, the Polyak–Ruppert trajectory average `ProbabilityTheory.polyakRuppertAvg`
equals `x 0`. -/
@[simp, grind =] theorem polyakRuppertAvg_zero (x : ℕ → E) : polyakRuppertAvg x 0 = x 0 := by
  simp [polyakRuppertAvg_apply]

/-- Additivity of `ProbabilityTheory.polyakRuppertAvg` in the sequence argument. -/
theorem polyakRuppertAvg_add (x y : ℕ → E) (n : ℕ) :
    polyakRuppertAvg (x + y) n = polyakRuppertAvg x n + polyakRuppertAvg y n := by
  simp [polyakRuppertAvg_apply, Finset.sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `ProbabilityTheory.polyakRuppertAvg`. -/
theorem polyakRuppertAvg_smul (c : ℝ) (x : ℕ → E) (n : ℕ) :
    polyakRuppertAvg (c • x) n = c • polyakRuppertAvg x n := by
  rw [polyakRuppertAvg_apply, polyakRuppertAvg_apply, smul_comm c (((n : ℝ) + 1)⁻¹)]
  exact congrArg (((n : ℝ) + 1)⁻¹ • ·) (Finset.smul_sum).symm

/-- The Polyak–Ruppert trajectory average of `fun _ ↦ xStar` equals `xStar` at every step `n`. -/
@[simp] theorem polyakRuppertAvg_const (xStar : E) (n : ℕ) :
    polyakRuppertAvg (fun _ ↦ xStar) n = xStar := by
  rw [polyakRuppertAvg_apply, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_add, Nat.cast_one, inv_smul_smul₀ (by positivity)]

/-- The Polyak–Ruppert trajectory average of `Function.const ℕ xStar` equals `xStar` at every
step `n`. -/
@[simp, grind =] theorem polyakRuppertAvg_function_const (xStar : E) (n : ℕ) :
    polyakRuppertAvg (Function.const ℕ xStar) n = xStar := polyakRuppertAvg_const xStar n

end AvgMonoid
section AvgGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Centering identity for `ProbabilityTheory.polyakRuppertAvg` around `xStar : E`. -/
theorem polyakRuppertAvg_sub_const (x : ℕ → E) (xStar : E) (n : ℕ) :
    polyakRuppertAvg x n - xStar =
      ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (x k - xStar) := by
  nth_rw 1 [← polyakRuppertAvg_const xStar n]
  simp [polyakRuppertAvg_apply, Finset.sum_sub_distrib, smul_sub]

/-- Polyak–Juditsky summation-by-parts transient remainder
`R_n = ((n : ℝ) + 1)⁻¹ • ((a 0)⁻¹ • Δ_0 - (a n)⁻¹ • Δ_{n+1} +
∑_{k=0}^{n-1} ((a (k+1))⁻¹ - (a k)⁻¹) • Δ_{k+1})` with `Δ_k = x_k - xStar`. -/
noncomputable def polyakJuditskyRemainder (a : ℕ → ℝ) (x : ℕ → E) (xStar : E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ((a 0)⁻¹ • (x 0 - xStar) - (a n)⁻¹ • (x (n + 1) - xStar) +
    ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) • (x (k + 1) - xStar))

/-- Evaluation formula for the Polyak–Juditsky transient summation-by-parts remainder
`ProbabilityTheory.polyakJuditskyRemainder`. -/
@[simp, grind =] theorem polyakJuditskyRemainder_apply
    (a : ℕ → ℝ) (x : ℕ → E) (xStar : E) (n : ℕ) :
    polyakJuditskyRemainder a x xStar n =
      ((n : ℝ) + 1)⁻¹ • ((a 0)⁻¹ • (x 0 - xStar) - (a n)⁻¹ • (x (n + 1) - xStar) +
        ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) • (x (k + 1) - xStar)) := by rfl

/-- **Algebraic Abelian summation-by-parts decomposition for linear iterations**: for any
`A : E →ₗ[ℝ] E`, nonzero step sizes `a k ≠ 0` (`k ≤ n`), and recursion
`x (k + 1) = x k - a k • (A (x k - xStar) + ξ k)` (`k ≤ n`), `A (polyakRuppertAvg x n - xStar)`
equals `polyakJuditskyRemainder a x xStar n - ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k`. -/
theorem linearMap_polyakRuppertAvg_sub_eq_remainder_sub_noise
    (A : E →ₗ[ℝ] E) {a : ℕ → ℝ} {x ξ : ℕ → E} {xStar : E} {n : ℕ} (ha : ∀ k ≤ n, a k ≠ 0)
    (hx_rec : ∀ k ≤ n, x (k + 1) = x k - a k • (A (x k - xStar) + ξ k)) :
    A (polyakRuppertAvg x n - xStar) =
      polyakJuditskyRemainder a x xStar n -
        ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k := by
  have hsbp : ∀ (b : ℕ → ℝ) (Δ : ℕ → E) (m : ℕ),
      ∑ k ∈ Finset.range (m + 1), b k • (Δ k - Δ (k + 1)) =
        b 0 • Δ 0 - b m • Δ (m + 1) + ∑ k ∈ Finset.range m, (b (k + 1) - b k) • Δ (k + 1) := by
    intro b Δ m; induction m with
    | zero => simp [smul_sub]
    | succ k ih =>
      rw [Finset.sum_range_succ (n := k + 1), ih, Finset.sum_range_succ (n := k), smul_sub,
        sub_smul (b (k + 1)) (b k) (Δ (k + 1))]; abel
  rw [polyakRuppertAvg_sub_const, map_smul, map_sum,
    show ∑ k ∈ Finset.range (n + 1), A (x k - xStar) =
      ∑ k ∈ Finset.range (n + 1), ((a k)⁻¹ • ((x k - xStar) - (x (k + 1) - xStar)) - ξ k) from
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show (x k - xStar) - (x (k + 1) - xStar) = a k • (A (x k - xStar) + ξ k) by
          rw [hx_rec k hk_le]; abel, inv_smul_smul₀ (ha k hk_le), add_sub_cancel_right],
    Finset.sum_sub_distrib, hsbp (fun k ↦ (a k)⁻¹) (fun k ↦ x k - xStar) n, smul_sub,
    ← polyakJuditskyRemainder_apply]

end AvgGroup

/-! ### Cesàro convergence preservation, Gladyshev inheritance, and summation by parts -/
section CesaroConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cesàro convergence preservation for Polyak–Ruppert averages**: in any real normed space `E`,
if `x_n → xStar` as `n → ∞`, then `polyakRuppertAvg x n → xStar` as `n → ∞`. -/
theorem tendsto_polyakRuppertAvg {x : ℕ → E} {xStar : E} (hx : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (polyakRuppertAvg x) atTop (𝓝 xStar) :=
  (hx.cesaro_smul.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp [polyakRuppertAvg_apply]

/-- **Converse sharpness of Cesàro convergence for Polyak–Ruppert averages**: on any nontrivial
real normed space `E`, `(-1)^k • v` (`v ≠ 0`) fails to converge while its Polyak–Ruppert average
converges to `0`. -/
theorem exists_not_tendsto_and_tendsto_polyakRuppertAvg [Nontrivial E] :
    ∃ v : E, v ≠ 0 ∧ (¬ ∃ l : E, Tendsto (fun k ↦ ((-1 : ℝ) ^ k) • v) atTop (𝓝 l)) ∧
      Tendsto (polyakRuppertAvg (fun k ↦ ((-1 : ℝ) ^ k) • v)) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, hv, fun ⟨l, hl⟩ ↦ ?_, ?_⟩
  · have hnorm : Tendsto (fun k ↦ ‖((-1 : ℝ) ^ (k + 1)) • v - ((-1 : ℝ) ^ k) • v‖) atTop (𝓝 0) :=
      by simpa [sub_self] using (((tendsto_add_atTop_iff_nat 1).mpr hl).sub hl).norm
    have hconst : ∀ k : ℕ, ‖((-1 : ℝ) ^ (k + 1)) • v - ((-1 : ℝ) ^ k) • v‖ = 2 * ‖v‖ := fun k ↦ by
      rw [← sub_smul, pow_succ, show (-1 : ℝ) ^ k * -1 - (-1) ^ k = -2 * (-1) ^ k by ring,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]; norm_num
    linarith [norm_pos_iff.mpr hv,
      tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) hnorm]
  · have hsum : ∀ n : ℕ, |∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k| ≤ 1 := fun n ↦ by
      rw [show ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k = ((-1 : ℝ) ^ (n + 1) - 1) / (-2) by
        simpa [show (-1 : ℝ) - 1 = -2 by norm_num] using
          geom_sum_eq (x := (-1 : ℝ)) (by norm_num) (n + 1),
        abs_div, show |(-2 : ℝ)| = 2 by norm_num, div_le_one (by positivity)]
      exact (abs_sub _ _).trans_eq (by rw [abs_pow]; norm_num)
    have htop := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖v‖) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp htop).mul_const ‖v‖
    refine squeeze_zero_norm (fun n ↦ ?_) hinv
    have hn : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    rw [polyakRuppertAvg_apply,
      (Finset.sum_smul (s := Finset.range (n + 1)) (f := fun k ↦ (-1 : ℝ) ^ k) (x := v)).symm,
      smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg v) (hsum n)) hn

end CesaroConvergence
section GladyshevAvg
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Gladyshev almost-sure convergence for Polyak–Ruppert averaged iterates**: under the
hypotheses of `ProbabilityTheory.gladyshev_robbinsMonro_ae_tendsto`, the Polyak–Ruppert trajectory
averages converge in norm to `xStar` almost surely. -/
theorem gladyshev_polyakRuppertAvg_ae_tendsto
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {C₁ C₂ : ℝ}
    (ha : IsRobbinsMonroStepSize a) (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp X₀ 2 μ) (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hHX_meas : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ H (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n)))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hH_growth : ∀ x : E, ‖H x‖ ^ 2 ≤ C₁ * (1 + ‖x - xStar‖ ^ 2))
    (hξ_growth : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 + ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2))
    (hH_nonneg : ∀ x : E, 0 ≤ ⟪H x, x - xStar⟫_ℝ)
    (hH_coercive : ∀ ε > 0, ∃ δ > 0, ∀ x : E, ε ≤ ‖x - xStar‖ → δ ≤ ⟪H x, x - xStar⟫_ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (polyakRuppertAvg (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω))) atTop (𝓝 xStar) :=
  (gladyshev_robbinsMonro_ae_tendsto ha hX₀_meas hX₀_L2 hξ hξ_L2 hHX_meas hC₁ hC₂ hH_growth
    hξ_growth hH_nonneg hH_coercive).2.2.2.mono fun _ hω ↦ tendsto_polyakRuppertAvg hω

end GladyshevAvg
section SummationByPartsContinuous
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Polyak–Juditsky summation-by-parts decomposition for continuous linear iterations**: for
`A : E →L[ℝ] E`, `a k ≠ 0`, and `x (k + 1) = x k - a k • (A (x k - xStar) + ξ k)`,
`A (polyakRuppertAvg x n - xStar) = polyakJuditskyRemainder a x xStar n -
((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k`. -/
theorem apply_polyakRuppertAvg_sub_eq_remainder_sub_noise
    (A : E →L[ℝ] E) {a : ℕ → ℝ} {x ξ : ℕ → E} {xStar : E} (ha : ∀ k, a k ≠ 0)
    (hx_rec : ∀ k, x (k + 1) = x k - a k • (A (x k - xStar) + ξ k)) (n : ℕ) :
    A (polyakRuppertAvg x n - xStar) =
      polyakJuditskyRemainder a x xStar n - ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k :=
  linearMap_polyakRuppertAvg_sub_eq_remainder_sub_noise A.toLinearMap
    (fun k _ ↦ ha k) (fun k _ ↦ hx_rec k)

/-- Expanded summation-by-parts identity for `A (polyakRuppertAvg x n - xStar)` under a
continuous `ℝ`-linear recursion `x (k + 1) = x k - a k • (A (x k - xStar) + ξ k)` with `a k ≠ 0`. -/
theorem apply_polyakRuppertAvg_sub_eq_sum_by_parts
    (A : E →L[ℝ] E) {a : ℕ → ℝ} {x ξ : ℕ → E} {xStar : E} (ha : ∀ k, a k ≠ 0)
    (hx_rec : ∀ k, x (k + 1) = x k - a k • (A (x k - xStar) + ξ k)) (n : ℕ) :
    A (polyakRuppertAvg x n - xStar) =
      ((n : ℝ) + 1)⁻¹ • ((a 0)⁻¹ • (x 0 - xStar) - (a n)⁻¹ • (x (n + 1) - xStar) +
        ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) • (x (k + 1) - xStar)) -
        ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k := by
  rw [apply_polyakRuppertAvg_sub_eq_remainder_sub_noise A ha hx_rec n,
    polyakJuditskyRemainder_apply]

/-- Specialization of `ProbabilityTheory.apply_polyakRuppertAvg_sub_eq_remainder_sub_noise` to
`ProbabilityTheory.robbinsMonroIter (fun y ↦ A (y - xStar)) a ξ x₀`. -/
theorem apply_polyakRuppertAvg_robbinsMonroIter_sub_eq
    (A : E →L[ℝ] E) {a : ℕ → ℝ} (ha : ∀ k, a k ≠ 0) (ξ : ℕ → E) (x₀ xStar : E) (n : ℕ) :
    A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) a ξ x₀) n - xStar) =
      polyakJuditskyRemainder a (robbinsMonroIter (fun y ↦ A (y - xStar)) a ξ x₀) xStar n -
        ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k :=
  apply_polyakRuppertAvg_sub_eq_remainder_sub_noise A ha
    (fun k ↦ robbinsMonroIter_succ (fun y ↦ A (y - xStar)) a ξ x₀ k) n

end SummationByPartsContinuous

/-! ### Polyak–Juditsky step-size-free `O(1 / (n + 1))` rate and asymptotic variance -/
section PolyakJuditskyHelpers

private lemma polyStepSize_inv_sub_bounds {c γ p : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ (polyStepSize c γ p (k + 1))⁻¹ - (polyStepSize c γ p k)⁻¹ ∧
      (polyStepSize c γ p (k + 1))⁻¹ - (polyStepSize c γ p k)⁻¹ ≤
        (p / c) * ((k : ℝ) + γ) ^ (p - 1) := by
  let x : ℝ := (k : ℝ) + γ
  have hx : 0 < x := by positivity
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Set.Icc x (x + 1)) := fun u hu ↦
    (Real.continuousAt_rpow_const u p (Or.inl (hx.trans_le hu.1).ne')).continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo x (x + 1), HasDerivAt (fun t : ℝ ↦ t ^ p) (p * u ^ (p - 1)) u :=
    fun _ hu ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans hu.1).ne')
  obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ p)
    (fun u : ℝ ↦ p * u ^ (p - 1)) (by linarith : x < x + 1) hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  have hle : (x + 1) ^ p - x ^ p ≤ p * x ^ (p - 1) := hslope ▸
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hζ.1.le (by linarith)) hp0.le
  rw [show (polyStepSize c γ p (k + 1))⁻¹ - (polyStepSize c γ p k)⁻¹ =
      c⁻¹ * ((x + 1) ^ p - x ^ p) by
    dsimp only [x]; rw [polyStepSize_apply, polyStepSize_apply, inv_div, inv_div,
      Nat.cast_add, Nat.cast_one, add_right_comm (k : ℝ) 1 γ]; ring]
  exact ⟨mul_nonneg (inv_nonneg.mpr hc.le)
      (sub_nonneg.mpr (Real.rpow_le_rpow hx.le (by linarith) hp0.le)),
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)).trans_eq (by rw [div_eq_mul_inv]; ring)⟩

private lemma tendsto_inv_sqrt_mul_rpow_half_zero {γ p : ℝ}
    (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹ * ((n : ℝ) + γ) ^ (p / 2)) atTop (𝓝 0) := by
  let K : ℝ := max 1 γ
  have hK_pos : 0 < K := lt_max_of_lt_left one_pos
  have htop := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun n : ℕ ↦ K ^ (p / 2) * ((n : ℝ) + 1) ^ (-((1 - p) / 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - p) / 2)).comp htop).const_mul (K ^ (p / 2))
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hrpow_zero
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hlin : (n : ℝ) + γ ≤ K * ((n : ℝ) + 1) := by
    nlinarith [le_max_left 1 γ, le_max_right 1 γ, Nat.cast_nonneg (α := ℝ) n]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hlin (by positivity)) (by positivity)).trans_eq (by
      rw [Real.mul_rpow hK_pos.le hn1_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hn1_pos.le,
        mul_left_comm, ← Real.rpow_add hn1_pos]; congr 2; ring)

private lemma tendsto_stolz_cesaro_rpow_sum_zero {γ p : ℝ} (hγ : 0 < γ) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹ * ∑ k ∈ Finset.range n, ((k : ℝ) + γ) ^ (p / 2 - 1))
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n ↦ √((n : ℝ) + 1)
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ((k : ℝ) + γ) ^ (p / 2 - 1)
  have hb_mono : StrictMono b :=
    strictMono_nat_of_lt_succ fun _ ↦ Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
  have hb_top := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let K₀ : ℝ := max 1 γ⁻¹
  have h1_le_K₀γ : 1 ≤ K₀ * γ := (inv_mul_cancel₀ hγ.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right 1 γ⁻¹) hγ.le)
  have htop_γ := tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
  have hmaj_zero : Tendsto (fun k : ℕ ↦ (2 * √(2 * K₀)) * ((k : ℝ) + γ) ^ (-((1 - p) / 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - p) / 2)).comp htop_γ).const_mul
        (2 * √(2 * K₀))
  have hdiff_zero : Tendsto (fun k ↦ (b (k + 1) - b k)⁻¹ • (s (k + 1) - s k))
      atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun k ↦ by
      rw [smul_eq_mul, show s (k + 1) - s k = ((k : ℝ) + γ) ^ (p / 2 - 1) by
        dsimp only [s]; rw [Finset.sum_range_succ, add_sub_cancel_left]]
      exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (hb_mono (Nat.lt_succ_self k))).le)
        (Real.rpow_nonneg (by positivity) _))
    (fun k ↦ by
      have hbk_inv : (b (k + 1) - b k)⁻¹ = b (k + 1) + b k := inv_eq_of_mul_eq_one_right (by
        have h1 : b (k + 1) ^ 2 = ((k + 1 : ℕ) : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have h0 : b k ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
        nlinarith [Nat.cast_add_one (R := ℝ) k])
      have hkγ_pos : 0 < (k : ℝ) + γ := by positivity
      have hk2_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ (2 * K₀) * ((k : ℝ) + γ) := by
        push_cast; nlinarith [le_max_left 1 γ⁻¹, Nat.cast_nonneg (α := ℝ) k]
      have hb_sum_le : b (k + 1) + b k ≤ (2 * √(2 * K₀)) * ((k : ℝ) + γ) ^ (1 / 2 : ℝ) :=
        (by linarith [(hb_mono (Nat.lt_succ_self k)).le] : b (k + 1) + b k ≤ 2 * b (k + 1)).trans
          ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk2_le) zero_le_two).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((k : ℝ) + γ), mul_assoc]))
      rw [smul_eq_mul, hbk_inv, show s (k + 1) - s k = ((k : ℝ) + γ) ^ (p / 2 - 1) by
        dsimp only [s]; rw [Finset.sum_range_succ, add_sub_cancel_left]]
      exact (mul_le_mul_of_nonneg_right hb_sum_le (Real.rpow_nonneg hkγ_pos.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hkγ_pos]; congr 2; ring)) hmaj_zero
  simpa only [smul_eq_mul, b, s] using tendsto_stolz_cesaro_atTop hb_mono hb_top hdiff_zero

private lemma memLp_two_polyakRuppertAvg_robbinsMonroIter {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (A : E →L[ℝ] E) (a : ℕ → ℝ) {ξ : ℕ → Ω → E} {X₀ : Ω → E} (xStar : E)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ polyakRuppertAvg
        (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar) 2 μ ∧
      MemLp (fun ω ↦ A (polyakRuppertAvg
        (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)) 2 μ ∧
      MemLp (fun ω ↦ polyakJuditskyRemainder a
        (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω)) xStar n) 2 μ := by
  let H : E → E := fun y ↦ A (y - xStar)
  have hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ ‖A‖ * ‖x - y‖ := fun x y ↦ by
    dsimp only [H]; rw [← map_sub, sub_sub_sub_cancel_right]; exact A.le_opNorm (x - y)
  obtain ⟨hX_L2, _⟩ := memLp_two_robbinsMonroIter_of_lipschitz (xStar := xStar) (norm_nonneg A)
    hH_lip (by dsimp only [H]; rw [sub_self, map_zero]) hX₀_meas hX₀_L2 hξ hξ_L2 (a := a)
  let Δ : ℕ → Ω → E := fun k ω ↦ robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω) k - xStar
  have hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ := fun k ↦ (hX_L2 k).sub (memLp_const xStar)
  have havg_L2 : MemLp (fun ω ↦ polyakRuppertAvg
      (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar) 2 μ := by
    rw [show (fun ω ↦ polyakRuppertAvg (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar) =
      ((n : ℝ) + 1)⁻¹ • fun ω ↦ ∑ k ∈ Finset.range (n + 1), Δ k ω from
      funext fun _ ↦ polyakRuppertAvg_sub_const _ xStar n]
    exact (memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦ hΔ_L2 k).const_smul (((n : ℝ) + 1)⁻¹)
  have hsum_L2 := memLp_finsetSum (Finset.range n) fun k _ ↦
    (hΔ_L2 (k + 1)).const_smul ((a (k + 1))⁻¹ - (a k)⁻¹)
  exact ⟨havg_L2, A.comp_memLp' havg_L2,
    ((((hΔ_L2 0).const_smul (a 0)⁻¹).sub
      ((hΔ_L2 (n + 1)).const_smul (a n)⁻¹)).add hsum_L2).const_smul (((n : ℝ) + 1)⁻¹)⟩

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_toLp_polyakJuditskyRemainder_le {a : ℕ → ℝ} {x : ℕ → Ω → E} {xStar : E}
    (ha_pos : ∀ k, 0 < a k) (ha_inv_mono : ∀ k, 0 ≤ (a (k + 1))⁻¹ - (a k)⁻¹)
    (hΔ_L2 : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ)
    (hR_L2 : ∀ n, MemLp (fun ω ↦ polyakJuditskyRemainder a (fun k ↦ x k ω) xStar n) 2 μ)
    (n : ℕ) :
    ‖(hR_L2 n).toLp (fun ω ↦ polyakJuditskyRemainder a (fun k ↦ x k ω) xStar n)‖ ≤
      ((n : ℝ) + 1)⁻¹ * ((a 0)⁻¹ * ‖(hΔ_L2 0).toLp _‖ + (a n)⁻¹ * ‖(hΔ_L2 (n + 1)).toLp _‖ +
        ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) * ‖(hΔ_L2 (k + 1)).toLp _‖) := by
  let Δ_Lp : ℕ → Lp E 2 μ := fun k ↦ (hΔ_L2 k).toLp (fun ω ↦ x k ω - xStar)
  have hS_L2 : ∀ m, MemLp (fun ω ↦ ∑ k ∈ Finset.range m,
      ((a (k + 1))⁻¹ - (a k)⁻¹) • (x (k + 1) ω - xStar)) 2 μ := fun m ↦
    memLp_finsetSum (Finset.range m) fun k _ ↦ (hΔ_L2 (k + 1)).const_smul _
  have hS_sum : ∀ m, (hS_L2 m).toLp _ =
      ∑ k ∈ Finset.range m, ((a (k + 1))⁻¹ - (a k)⁻¹) • Δ_Lp (k + 1) := by
    intro m; induction m with
    | zero =>
      exact (MemLp.toLp_congr (hS_L2 0) MemLp.zero (ae_of_all _ fun _ ↦ by simp)).trans (by simp)
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun _ ↦ Finset.sum_range_succ _ k)
  let U : Lp E 2 μ := (a 0)⁻¹ • Δ_Lp 0 - (a n)⁻¹ • Δ_Lp (n + 1)
  let S : Lp E 2 μ := (hS_L2 n).toLp _
  have hR_eq : (hR_L2 n).toLp _ = ((n : ℝ) + 1)⁻¹ • (U + S) := Lp.ext_iff.mpr (by
    filter_upwards [MemLp.coeFn_toLp (hR_L2 n), Lp.coeFn_smul (((n : ℝ) + 1)⁻¹) (U + S),
      Lp.coeFn_add U S, Lp.coeFn_sub ((a 0)⁻¹ • Δ_Lp 0) ((a n)⁻¹ • Δ_Lp (n + 1)),
      Lp.coeFn_smul (a 0)⁻¹ (Δ_Lp 0), Lp.coeFn_smul (a n)⁻¹ (Δ_Lp (n + 1)),
      MemLp.coeFn_toLp (hΔ_L2 0), MemLp.coeFn_toLp (hΔ_L2 (n + 1)),
      MemLp.coeFn_toLp (hS_L2 n)] with ω hR hsm hadd hsub hs0 hsn hd0 hdn hS
    rw [hR, polyakJuditskyRemainder_apply, hsm, Pi.smul_apply, hadd, Pi.add_apply, hsub,
      Pi.sub_apply, hs0, hsn, Pi.smul_apply, Pi.smul_apply, hd0, hdn, hS])
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  rw [hR_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn1_pos)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le U S).trans ?_) (inv_nonneg.mpr hn1_pos.le)
  rw [show S = ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) • Δ_Lp (k + 1) from hS_sum n]
  refine (add_le_add (norm_sub_le _ _) (norm_sum_le _ _)).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha_pos 0)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha_pos n))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha_inv_mono k)])

end PolyakJuditskyHelpers
section PolyakJuditskyMain
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Polyak–Juditsky `L^2` transient remainder vanishing**: in any complete real inner product
space `E` on a finite measure space, for an `m`-strongly monotone (`0 < m`) continuous linear
operator `A : E →L[ℝ] E`, `L^2` martingale-difference noise `ξ` with `∫ ‖ξ_n‖^2 ∂μ ≤ σ^2`, and
slow polynomial step sizes `polyStepSize c γ p` (`0 < c`, `0 < γ`, `1 / 2 < p < 1`),
`((n : ℝ) + 1) * ∫ ω, ‖R_n ω‖ ^ 2 ∂μ → 0` as `n → ∞`. -/
theorem tendsto_polyakJuditskyRemainder_l2
    {A : E →L[ℝ] E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {m σ c γ p : ℝ}
    (hm : 0 < m) (hA_mono : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hc : 0 < c) (hγ : 0 < γ) (hp_low : 1 / 2 < p) (hp_high : p < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
      ‖polyakJuditskyRemainder (polyStepSize c γ p)
        (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p) (fun j ↦ ξ j ω) (X₀ ω))
        xStar n‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let a : ℕ → ℝ := polyStepSize c γ p
  let X : ℕ → Ω → E := fun k ω ↦ robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω) k
  have hp_pos : 0 < p := by linarith
  have ha_pos : ∀ k, 0 < a k := polyStepSize_pos hc hγ
  have hH_lip : ∀ x y : E, ‖A (x - xStar) - A (y - xStar)‖ ≤ ‖A‖ * ‖x - y‖ := fun x y ↦ by
    rw [← map_sub, sub_sub_sub_cancel_right]; exact A.le_opNorm (x - y)
  have hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪A (x - xStar) - A (y - xStar), x - y⟫_ℝ :=
    fun x y ↦ by rw [← map_sub, sub_sub_sub_cancel_right]; exact hA_mono (x - y)
  have hH_root : A (xStar - xStar) = 0 := by rw [sub_self, map_zero]
  obtain ⟨hX_L2, _⟩ := memLp_two_robbinsMonroIter_of_lipschitz (norm_nonneg A) hH_lip hH_root
    hX₀_meas hX₀_L2 hξ hξ_L2 (a := a)
  obtain ⟨M, hM_nn, hM_rate⟩ := robbinsMonroIter_l2_rate_subharmonic (norm_nonneg A) hH_lip
    hm hH_mono hH_root hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var hc hγ hp_low hp_high
  have hΔ_L2 : ∀ k, MemLp (fun ω ↦ X k ω - xStar) 2 μ := fun k ↦ (hX_L2 k).sub (memLp_const xStar)
  let Δ_Lp : ℕ → Lp E 2 μ := fun k ↦ (hΔ_L2 k).toLp _
  have hΔ_norm : ∀ k, ‖Δ_Lp k‖ ≤ √M * √(a k) := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (Δ_Lp k)), (hΔ_L2 k).norm_toLp_sq, ← Real.sqrt_mul hM_nn]
    exact Real.sqrt_le_sqrt (hM_rate k)
  have hR_L2 : ∀ n, MemLp (fun ω ↦ polyakJuditskyRemainder a (fun k ↦ X k ω) xStar n) 2 μ :=
    fun n ↦ (memLp_two_polyakRuppertAvg_robbinsMonroIter A a xStar hX₀_meas hX₀_L2 hξ hξ_L2 n).2.2
  have hsqrt_R_bound : ∀ n : ℕ, √((n : ℝ) + 1) * ‖(hR_L2 n).toLp _‖ ≤
      (√((n : ℝ) + 1))⁻¹ * ((a 0)⁻¹ * ‖Δ_Lp 0‖) +
      (√M * (√c)⁻¹) * ((√((n : ℝ) + 1))⁻¹ * ((n : ℝ) + γ) ^ (p / 2)) +
      (√M * √c * (p / c)) *
        ((√((n : ℝ) + 1))⁻¹ * ∑ k ∈ Finset.range n, ((k : ℝ) + γ) ^ (p / 2 - 1)) := fun n ↦ by
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hscale : √((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = (√((n : ℝ) + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by
        rw [← mul_assoc, Real.mul_self_sqrt hn1_pos.le, mul_inv_cancel₀ hn1_pos.ne'])
    have htri := norm_toLp_polyakJuditskyRemainder_le ha_pos
      (fun k ↦ (polyStepSize_inv_sub_bounds hc hγ hp_pos hp_high.le k).1) hΔ_L2 hR_L2 n
    have hmid : (a n)⁻¹ * ‖Δ_Lp (n + 1)‖ ≤ (√M * (√c)⁻¹) * ((n : ℝ) + γ) ^ (p / 2) := by
      have hnγ_pos : 0 < (n : ℝ) + γ := by positivity
      have han_sqrt : (a n)⁻¹ * √(a n) = (√c)⁻¹ * ((n : ℝ) + γ) ^ (p / 2) := by
        have hinv_sqrt : (a n)⁻¹ * √(a n) = (√(a n))⁻¹ := eq_inv_of_mul_eq_one_left
          (by rw [mul_assoc, Real.mul_self_sqrt (ha_pos n).le, inv_mul_cancel₀ (ha_pos n).ne'])
        rw [hinv_sqrt]; dsimp only [a]
        rw [polyStepSize_apply, Real.sqrt_div hc.le, inv_div, div_eq_inv_mul,
          Real.sqrt_eq_rpow (((n : ℝ) + γ) ^ p), ← Real.rpow_mul hnγ_pos.le,
          show p * (1 / 2 : ℝ) = p / 2 by ring]
      exact (mul_le_mul_of_nonneg_left ((hΔ_norm (n + 1)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (polyStepSize_antitone hc.le hγ hp_pos.le (Nat.le_succ n)))
        (Real.sqrt_nonneg M)))
        (inv_nonneg.mpr (ha_pos n).le)).trans_eq (by rw [mul_left_comm, han_sqrt, mul_assoc])
    have hsum_le : ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) * ‖Δ_Lp (k + 1)‖ ≤
        (√M * √c * (p / c)) * ∑ k ∈ Finset.range n, ((k : ℝ) + γ) ^ (p / 2 - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨_, hinv_ub⟩ := polyStepSize_inv_sub_bounds hc hγ hp_pos hp_high.le k
      have hkγ_pos : 0 < (k : ℝ) + γ := by positivity
      have hsqrt_ak : √(a k) = √c * ((k : ℝ) + γ) ^ (-(p / 2)) := by
        dsimp only [a]
        rw [polyStepSize_apply, Real.sqrt_div hc.le, div_eq_mul_inv,
          Real.sqrt_eq_rpow (((k : ℝ) + γ) ^ p), ← Real.rpow_mul hkγ_pos.le,
          ← Real.rpow_neg hkγ_pos.le, show -(p * (1 / 2 : ℝ)) = -(p / 2) by ring]
      exact (mul_le_mul hinv_ub ((hΔ_norm (k + 1)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (polyStepSize_antitone hc.le hγ hp_pos.le (Nat.le_succ k)))
        (Real.sqrt_nonneg M))) (norm_nonneg _) (by positivity)).trans_eq (by
          rw [hsqrt_ak, show ((p / c) * ((k : ℝ) + γ) ^ (p - 1)) *
              (√M * (√c * ((k : ℝ) + γ) ^ (-(p / 2)))) =
            (√M * √c * (p / c)) * (((k : ℝ) + γ) ^ (p - 1) * ((k : ℝ) + γ) ^ (-(p / 2))) by ring,
            ← Real.rpow_add hkγ_pos]; congr 2; ring)
    calc √((n : ℝ) + 1) * ‖(hR_L2 n).toLp _‖
        ≤ (√((n : ℝ) + 1))⁻¹ * ((a 0)⁻¹ * ‖Δ_Lp 0‖ + (a n)⁻¹ * ‖Δ_Lp (n + 1)‖ +
            ∑ k ∈ Finset.range n, ((a (k + 1))⁻¹ - (a k)⁻¹) * ‖Δ_Lp (k + 1)‖) := by
          rw [← hscale, mul_assoc]; exact mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
      _ ≤ (√((n : ℝ) + 1))⁻¹ * ((a 0)⁻¹ * ‖Δ_Lp 0‖ + (√M * (√c)⁻¹) * ((n : ℝ) + γ) ^ (p / 2) +
            (√M * √c * (p / c)) * ∑ k ∈ Finset.range n, ((k : ℝ) + γ) ^ (p / 2 - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hmid) hsum_le) (by positivity)
      _ = _ := by ring
  have h1 : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹ * ((a 0)⁻¹ * ‖Δ_Lp 0‖)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop))).mul_const ((a 0)⁻¹ * ‖Δ_Lp 0‖)
  have hrhs_zero := (h1.add ((tendsto_inv_sqrt_mul_rpow_half_zero hγ hp_pos hp_high).const_mul
    (√M * (√c)⁻¹))).add ((tendsto_stolz_cesaro_rpow_sum_zero hγ hp_high).const_mul
    (√M * √c * (p / c))); rw [mul_zero, mul_zero, add_zero, add_zero] at hrhs_zero
  have hsq_lim : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1) * ‖(hR_L2 n).toLp _‖) ^ 2) atTop (𝓝 0) := by
    simpa using (squeeze_zero (fun _ ↦ by positivity) hsqrt_R_bound hrhs_zero).pow 2
  exact hsq_lim.congr fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (by positivity), (hR_L2 n).norm_toLp_sq]

private lemma abs_sqrt_apply_avg_sub_sqrt_noise_le_remainder
    (A : E →L[ℝ] E) {a : ℕ → ℝ} (ha_ne : ∀ k, a k ≠ 0) {ξ : ℕ → Ω → E} {X₀ : Ω → E} (xStar : E)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (n : ℕ) :
    |√(((n : ℝ) + 1) * ∫ ω,
        ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω))
          n - xStar)‖ ^ 2 ∂μ) -
      √(((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ)| ≤
      √(((n : ℝ) + 1) * ∫ ω,
        ‖polyakJuditskyRemainder a
          (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω)) xStar n‖ ^ 2 ∂μ) := by
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨_, hAavg_L2, hR_L2⟩ := memLp_two_polyakRuppertAvg_robbinsMonroIter A a xStar
    hX₀_meas hX₀_L2 hξ hξ_L2 n
  let Z_fn : Ω → E := fun ω ↦ ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ξ k ω
  have hZ_L2 : MemLp Z_fn 2 μ :=
    (memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦ hξ_L2 k).const_smul _
  have hZ_var : ((n : ℝ) + 1) * ∫ ω, ‖Z_fn ω‖ ^ 2 ∂μ =
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
    simp_rw [show ∀ ω, ‖Z_fn ω‖ ^ 2 = (((n : ℝ) + 1)⁻¹) ^ 2 * ‖martingaleSum ξ (n + 1) ω‖ ^ 2 from
      fun ω ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← martingaleSum_def]]
    rw [integral_const_mul, hξ.integral_norm_martingaleSum_sq_eq hξ_L2 (n + 1), sq,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hAX_toLp : hAavg_L2.toLp _ = hR_L2.toLp _ - hZ_L2.toLp Z_fn := Lp.ext_iff.mpr (by
    filter_upwards [MemLp.coeFn_toLp hAavg_L2, Lp.coeFn_sub (hR_L2.toLp _) (hZ_L2.toLp Z_fn),
      MemLp.coeFn_toLp hR_L2, MemLp.coeFn_toLp hZ_L2] with ω h1 h2 h3 h4
    rw [h1, apply_polyakRuppertAvg_robbinsMonroIter_sub_eq A ha_ne (fun j ↦ ξ j ω) (X₀ ω) xStar n,
      h2, Pi.sub_apply, h3, h4])
  rw [← hZ_var, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le,
    ← hAavg_L2.norm_toLp_sq, ← hZ_L2.norm_toLp_sq, ← hR_L2.norm_toLp_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hn_pos), hAX_toLp]
  have h0 := abs_norm_sub_norm_le (hR_L2.toLp _ - hZ_L2.toLp Z_fn) (-hZ_L2.toLp Z_fn)
  rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at h0
  exact mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)

private lemma polyakJuditsky_master_bound
    {A : E →L[ℝ] E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {m σ c γ p : ℝ}
    (hm : 0 < m) (hA_mono : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hc : 0 < c) (hγ : 0 < γ) (hp_low : 1 / 2 < p) (hp_high : p < 1) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 (σ ^ 2)) ∧ (∃ B ≥ 0, ∀ n : ℕ, w n ≤ B) ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) * ∫ ω, ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar))
        (polyStepSize c γ p) (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ ≤ w n ∧
      ((n : ℝ) + 1) * ∫ ω, ‖polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar))
        (polyStepSize c γ p) (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ ≤ w n / m ^ 2 := by
  let a : ℕ → ℝ := polyStepSize c γ p
  let H : E → E := fun y ↦ A (y - xStar)
  have ha_ne : ∀ k, a k ≠ 0 := fun k ↦ (polyStepSize_pos hc hγ k).ne'
  have hrem_sq_lim := tendsto_polyakJuditskyRemainder_l2 (xStar := xStar) hm hA_mono
    hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var hc hγ hp_low hp_high
  let ρ : ℕ → ℝ := fun n ↦ √(((n : ℝ) + 1) * ∫ ω,
    ‖polyakJuditskyRemainder a (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) xStar n‖ ^ 2 ∂μ)
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hrem_sq_lim
  obtain ⟨R₀, hR₀_mem⟩ := hρ_lim.bddAbove_range
  let w : ℕ → ℝ := fun n ↦ (ρ n + |σ|) ^ 2
  have hw_lim : Tendsto w atTop (𝓝 (σ ^ 2)) := by
    simpa only [zero_add, sq_abs] using (hρ_lim.add (tendsto_const_nhds (x := |σ|))).pow 2
  refine ⟨w, hw_lim, ⟨(R₀ + |σ|) ^ 2, sq_nonneg _, fun n ↦
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (add_le_add (hR₀_mem ⟨n, rfl⟩) le_rfl) 2⟩, fun n ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  have hnoise_le : √(((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) ≤ |σ| := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hξ_var k)
        (inv_nonneg.mpr hn_pos.le)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel_left₀ hn_pos.ne']
  have habs := abs_sqrt_apply_avg_sub_sqrt_noise_le_remainder A ha_ne xStar
    hX₀_meas hX₀_L2 hξ hξ_L2 n
  have hα_le : √(((n : ℝ) + 1) * ∫ ω,
      ‖A (polyakRuppertAvg (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ) ≤
      ρ n + |σ| := by linarith [le_of_abs_le habs]
  have hAX_sq_le : ((n : ℝ) + 1) * ∫ ω,
      ‖A (polyakRuppertAvg (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ ≤
      w n := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hα_le 2
    rwa [Real.sq_sqrt (mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))] at hsq
  obtain ⟨havg_L2, hAavg_L2, _⟩ := memLp_two_polyakRuppertAvg_robbinsMonroIter A a xStar
    hX₀_meas hX₀_L2 hξ hξ_L2 n
  have hpt : ∀ v : E, ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 / m ^ 2 := fun v ↦ by
    have hm_norm : m * ‖v‖ ≤ ‖A v‖ := by
      rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
      · rw [← hv0, mul_zero]; exact norm_nonneg (A v)
      · exact le_of_mul_le_mul_right ((by ring : m * ‖v‖ * ‖v‖ = m * ‖v‖ ^ 2).trans_le
          ((hA_mono v).trans (real_inner_le_norm (A v) v))) hv_pos
    have hsq : m ^ 2 * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg v)) hm_norm 2
    exact (le_div_iff₀ (sq_pos_of_pos hm)).mpr (by linarith)
  have hint_le : ∫ ω, ‖polyakRuppertAvg
      (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ ≤
        (∫ ω, ‖A (polyakRuppertAvg
          (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ) / m ^ 2 := by
    rw [← integral_div]
    exact integral_mono (havg_L2.integrable_norm_pow (by norm_num))
      ((hAavg_L2.integrable_norm_pow (by norm_num)).div_const (m ^ 2)) fun _ ↦ hpt _
  exact ⟨hAX_sq_le, (mul_le_mul_of_nonneg_left hint_le hn_pos.le).trans
    ((mul_div_assoc _ _ _).symm.trans_le (div_le_div_of_nonneg_right hAX_sq_le (sq_nonneg m)))⟩

/-- **Polyak–Juditsky step-size-free `O(1 / (n + 1))` mean-square rate**: for an `m`-strongly
monotone (`0 < m`) continuous linear operator `A : E →L[ℝ] E`, `L^2` martingale-difference noise
`ξ` with `∫ ‖ξ_n‖^2 ∂μ ≤ σ^2`, and slow polynomial step sizes `polyStepSize c γ p` (`0 < c`,
`0 < γ`, `1 / 2 < p < 1`) with arbitrary gain `c > 0`, both
`((n : ℝ) + 1) * ∫ ‖A (X̄_n - xStar)‖^2 ∂μ` and `((n : ℝ) + 1) * ∫ ‖X̄_n - xStar‖^2 ∂μ` are
uniformly bounded over all `n : ℕ`. -/
theorem polyakJuditsky_l2_rate
    {A : E →L[ℝ] E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {m σ c γ p : ℝ}
    (hm : 0 < m) (hA_mono : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hc : 0 < c) (hγ : 0 < γ) (hp_low : 1 / 2 < p) (hp_high : p < 1) :
    (∃ B ≥ 0, ∀ n : ℕ, ((n : ℝ) + 1) * ∫ ω,
        ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
          (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ ≤ B) ∧
      (∃ C ≥ 0, ∀ n : ℕ, ((n : ℝ) + 1) * ∫ ω,
        ‖polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
          (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ ≤ C) := by
  obtain ⟨w, _, ⟨B, hB_nn, hw_le⟩, hbounds⟩ := polyakJuditsky_master_bound (xStar := xStar) hm
    hA_mono hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var hc hγ hp_low hp_high
  exact ⟨⟨B, hB_nn, fun n ↦ (hbounds n).1.trans (hw_le n)⟩,
    ⟨B / m ^ 2, div_nonneg hB_nn (sq_nonneg m), fun n ↦
      (hbounds n).2.trans (div_le_div_of_nonneg_right (hw_le n) (sq_nonneg m))⟩⟩

/-- **Polyak–Juditsky asymptotic variance upper bounds**: under the hypotheses of
`ProbabilityTheory.polyakJuditsky_l2_rate`, both scaled mean-square sequences are bounded and
cobounded along `atTop`, and satisfy `limsup ((n + 1) * ∫ ‖A (X̄_n - xStar)‖^2 ∂μ) ≤ σ^2` and
`limsup ((n + 1) * ∫ ‖X̄_n - xStar‖^2 ∂μ) ≤ σ^2 / m^2`. -/
theorem polyakJuditsky_limsup_le
    {A : E →L[ℝ] E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {m σ c γ p : ℝ}
    (hm : 0 < m) (hA_mono : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hc : 0 < c) (hγ : 0 < γ) (hp_low : 1 / 2 < p) (hp_high : p < 1) :
    (IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
          ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
            (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
          ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
            (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ) ∧
        Filter.limsup (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
          ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
            (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ) atTop ≤ σ ^ 2) ∧
      (IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
          ‖polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
            (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
          ‖polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
            (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ) ∧
        Filter.limsup (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
          ‖polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
            (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ) atTop ≤ σ ^ 2 / m ^ 2) := by
  obtain ⟨w, hw_lim, ⟨B, _, hw_le⟩, hbounds⟩ := polyakJuditsky_master_bound (xStar := xStar) hm
    hA_mono hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var hc hγ hp_low hp_high
  let u₁ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * ∫ ω, ‖A (polyakRuppertAvg (robbinsMonroIter
    (fun y ↦ A (y - xStar)) (polyStepSize c γ p) (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ
  let u₂ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * ∫ ω, ‖polyakRuppertAvg (robbinsMonroIter
    (fun y ↦ A (y - xStar)) (polyStepSize c γ p) (fun j ↦ ξ j ω) (X₀ ω)) n - xStar‖ ^ 2 ∂μ
  have hcbu₁ : IsCoboundedUnder (· ≤ ·) atTop u₁ := (isBoundedUnder_of ⟨0, fun _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)⟩).isCoboundedUnder_le
  have hcbu₂ : IsCoboundedUnder (· ≤ ·) atTop u₂ := (isBoundedUnder_of ⟨0, fun _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)⟩).isCoboundedUnder_le
  exact ⟨⟨isBoundedUnder_of ⟨B, fun n ↦ (hbounds n).1.trans (hw_le n)⟩, hcbu₁,
      (limsup_le_limsup (Eventually.of_forall fun n ↦ (hbounds n).1) hcbu₁
        (isBoundedUnder_of ⟨B, hw_le⟩)).trans_eq hw_lim.limsup_eq⟩,
    ⟨isBoundedUnder_of ⟨B / m ^ 2, fun n ↦
        (hbounds n).2.trans (div_le_div_of_nonneg_right (hw_le n) (sq_nonneg m))⟩, hcbu₂,
      (limsup_le_limsup (Eventually.of_forall fun n ↦ (hbounds n).2) hcbu₂
        (isBoundedUnder_of ⟨B / m ^ 2, fun n ↦
          div_le_div_of_nonneg_right (hw_le n) (sq_nonneg m)⟩)).trans_eq
        (hw_lim.div_const (m ^ 2)).limsup_eq⟩⟩

/-- **Polyak–Juditsky exact asymptotic variance**: when `∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = σ ^ 2` for every
`k : ℕ`, the Polyak–Ruppert averaged iterates with slow polynomial step sizes `polyStepSize c γ p`
(`0 < c`, `0 < γ`, `1 / 2 < p < 1`) satisfy
`((n : ℝ) + 1) * ∫ ω, ‖A (X̄_n ω - xStar)‖ ^ 2 ∂μ → σ ^ 2` as `n → ∞`. -/
theorem tendsto_polyakJuditsky_asymptotic_variance
    {A : E →L[ℝ] E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {m σ c γ p : ℝ}
    (hm : 0 < m) (hA_mono : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_eq : ∀ k : ℕ, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = σ ^ 2)
    (hc : 0 < c) (hγ : 0 < γ) (hp_low : 1 / 2 < p) (hp_high : p < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω,
      ‖A (polyakRuppertAvg (robbinsMonroIter (fun y ↦ A (y - xStar)) (polyStepSize c γ p)
        (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ) atTop (𝓝 (σ ^ 2)) := by
  let a : ℕ → ℝ := polyStepSize c γ p
  have hrem_sq_lim := tendsto_polyakJuditskyRemainder_l2 (xStar := xStar) hm hA_mono
    hX₀_meas hX₀_L2 hξ hξ_L2 (fun k ↦ (hξ_eq k).le) hc hγ hp_low hp_high
  have hρ_lim : Tendsto (fun n : ℕ ↦ √(((n : ℝ) + 1) * ∫ ω, ‖polyakJuditskyRemainder a
      (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω)) xStar n‖ ^ 2 ∂μ))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hrem_sq_lim
  have hα_lim : Tendsto (fun n : ℕ ↦ √(((n : ℝ) + 1) * ∫ ω, ‖A (polyakRuppertAvg
      (robbinsMonroIter (fun y ↦ A (y - xStar)) a (fun j ↦ ξ j ω) (X₀ ω)) n - xStar)‖ ^ 2 ∂μ))
      atTop (𝓝 |σ|) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      have hnoise_eq :
          √(((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) = |σ| := by
        simp_rw [hξ_eq]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, inv_mul_cancel_left₀ hn_pos.ne', Real.sqrt_sq_eq_abs]
      rw [Real.norm_eq_abs, ← hnoise_eq]
      exact abs_sqrt_apply_avg_sub_sqrt_noise_le_remainder A
        (fun k ↦ (polyStepSize_pos hc hγ k).ne') xStar hX₀_meas hX₀_L2 hξ hξ_L2 n) hρ_lim
  have hsq_lim := hα_lim.pow 2; rw [sq_abs] at hsq_lim
  exact hsq_lim.congr fun n ↦
    Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Gain-insensitivity of Polyak–Ruppert averaging at sub-threshold gain `c = 1 / 4`**: in
contrast to `ProbabilityTheory.robbinsMonroIter_harmonic_gain_one_fourth_diverge` (where unaveraged
harmonic iteration at `c = 1 / 4` satisfies `((n : ℝ) + 1) * x_n ^ 2 → +∞`), slow polynomial step
size `polyStepSize (1 / 4) 1 (3 / 4)` with `polyakRuppertAvg` satisfies
`((n : ℝ) + 1) * (polyakRuppertAvg x n) ^ 2 → 0` as `n → ∞`. -/
theorem tendsto_polyakRuppertAvg_gain_one_fourth_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      (polyakRuppertAvg (robbinsMonroIter id (polyStepSize (1 / 4) 1 (3 / 4)) 0 (1 : ℝ)) n) ^ 2)
      atTop (𝓝 0) := by
  let μ₀ : Measure ℝ := Measure.dirac 0
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hlim := tendsto_polyakJuditsky_asymptotic_variance (Ω := ℝ) (E := ℝ) (μ := μ₀) (ℱ := ℱ₀)
    (A := .id ℝ ℝ) (ξ := 0) (X₀ := fun _ ↦ 1) (xStar := 0) (m := 1) (σ := 0) (c := 1 / 4) (γ := 1)
    (p := 3 / 4) one_pos (fun _ ↦ by simp [Real.norm_eq_abs]) stronglyMeasurable_const
    (memLp_const (1 : ℝ)) (isMartingaleDifference_zero ℱ₀ μ₀) (fun _ ↦ memLp_const (0 : ℝ))
    (fun _ ↦ by simp)
    (by norm_num) one_pos (by norm_num) (by norm_num)
  rw [zero_pow (by norm_num)] at hlim; refine hlim.congr fun n ↦ ?_
  dsimp only [μ₀]; rw [integral_dirac, show (fun y : ℝ ↦ ContinuousLinearMap.id ℝ ℝ (y - 0)) = id
    by ext; simp, show (fun j : ℕ ↦ (0 : ℕ → ℝ → ℝ) j 0) = 0 from rfl, ContinuousLinearMap.id_apply,
    sub_zero, Real.norm_eq_abs, sq_abs]

end PolyakJuditskyMain
end ProbabilityTheory
