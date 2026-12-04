module

public import PaperLib.Probability.SingularSPDE.WickChaos.Polynomial
public import TauCeti.Probability.Distributions.Gaussian.Mehler

import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mehler Eigenfunction Law, Gaussian Chaos Contractions, and Mass Renormalization

This module establishes the Mehler Ornstein–Uhlenbeck eigenfunction identity for variance-scaled
Wick–Hermite polynomials, single-variable and correlated bivariate Gaussian chaos orthogonality and
contractions, law-invariant transfer to arbitrary probability spaces, and ultraviolet counterterm
stabilization against logarithmic variance divergences.

## Main declarations

* `ProbabilityTheory.mehler_wickPoly_one`: Mehler Ornstein–Uhlenbeck eigenfunction identity
  `TauCeti.Probability.mehler s (wickPoly n 1) x = exp (-n * s) * wickPoly n 1 x`.
* `ProbabilityTheory.integrable_wickPoly_mul_wickPoly_gaussianReal`,
  `ProbabilityTheory.integrable_wickPoly_gaussianReal`,
  `ProbabilityTheory.integral_wickPoly_mul_wickPoly_gaussianReal`,
  `ProbabilityTheory.integral_wickPoly_gaussianReal_eq_zero`: single-variable Gaussian chaos
  integrability and orthogonality.
* `ProbabilityTheory.correlatedGaussianFst`, `ProbabilityTheory.correlatedGaussianSnd`,
  `ProbabilityTheory.integral_sq_correlatedGaussianFst`,
  `ProbabilityTheory.integral_sq_correlatedGaussianSnd`,
  `ProbabilityTheory.integral_correlatedGaussianFst_mul_snd`,
  `ProbabilityTheory.integrable_wickPoly_correlatedGaussian_prod`,
  `ProbabilityTheory.integral_wickPoly_correlatedGaussian_prod`,
  `ProbabilityTheory.integral_wickPoly_of_hasLaw_correlatedGaussian`: correlated bivariate Gaussian
  pair, exact Wick contraction `n! * c^n * δ_{m, n}`, and `HasLaw` probability-space transfer.
* `ProbabilityTheory.integral_sq_correlatedGaussian_prod`,
  `ProbabilityTheory.integral_wickPoly_two_correlatedGaussian_prod`,
  `ProbabilityTheory.tendsto_integral_sq_correlatedGaussian_atTop`,
  `ProbabilityTheory.integral_cube_correlatedGaussian_prod`,
  `ProbabilityTheory.integral_wickPoly_three_correlatedGaussian_prod`,
  `ProbabilityTheory.tendsto_norm_integral_cube_correlatedGaussian_atTop`,
  `ProbabilityTheory.greenLogCutoffVar`,
  `ProbabilityTheory.tendsto_greenLogCutoffVar_nhdsWithin_zero_atTop`: ultraviolet divergence of raw
  powers versus Wick counterterm stabilization and radial Green-kernel logarithmic cutoff variance.
* `ProbabilityTheory.exists_nontrivial_wickChaos_renorm_witness`: non-vacuity and separation
  witness on a nontrivial probability space.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Mehler Ornstein–Uhlenbeck eigenfunction law -/

section Mehler

private lemma integrable_eval_gaussianReal (μ : ℝ) (v : ℝ≥0) (q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ q.eval x) (gaussianReal μ v) :=
  TauCeti.integrable_eval_of_forall_integrable_pow
    (fun k ↦ TauCeti.integrable_pow_gaussianReal μ v k) q

private lemma integral_hermite_gaussianReal_zero_one (m : ℕ) :
    (∫ z : ℝ, aeval z (hermite m) ∂(gaussianReal 0 1)) = if m = 0 then 1 else 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 m
  simp only [hermite_zero, map_one, one_mul, eq_comm (a := (0 : ℕ))] at h
  rw [h]; split_ifs with hm; · subst hm; simp
  · rfl

private lemma integral_wickPoly_sq_var_gaussianReal_zero_one (m : ℕ) (b : ℝ) :
    (∫ z : ℝ, wickPoly m (b ^ 2) (b * z) ∂(gaussianReal 0 1)) = if m = 0 then 1 else 0 := by
  simp_rw [wickPoly_sq_var, integral_const_mul, integral_hermite_gaussianReal_zero_one]
  split_ifs with hm; · subst hm; simp
  · simp

private lemma integrable_wickPoly_sq_var_gaussianReal_zero_one (m : ℕ) (b : ℝ) :
    Integrable (fun z : ℝ ↦ wickPoly m (b ^ 2) (b * z)) (gaussianReal 0 1) := by
  let q : ℝ[X] := (wickPolynomial m (b ^ 2)).comp (Polynomial.C b * Polynomial.X)
  exact (integrable_eval_gaussianReal 0 1 q).congr (Eventually.of_forall fun z ↦ by simp [q])

/-- **Mehler Ornstein–Uhlenbeck eigenfunction law** for unit-variance Wick polynomials:
for every `n : ℕ`, `s ≥ 0`, and `x : ℝ`,
`TauCeti.Probability.mehler s (wickPoly n 1) x = exp (-n * s) * wickPoly n 1 x`. -/
theorem mehler_wickPoly_one (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    TauCeti.Probability.mehler s (wickPoly n 1) x =
      Real.exp (-(n : ℝ) * s) * wickPoly n 1 x := by
  set a : ℝ := Real.exp (-s)
  set b : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  have hs1 : 0 ≤ 1 - Real.exp (-2 * s) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * s ≤ 0)]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have ha2 : a ^ 2 = Real.exp (-2 * s) := by
      dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [Real.sq_sqrt hs1]
  have hexpand : (fun y : ℝ ↦ wickPoly n 1 (a * x + b * y)) = fun y ↦
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * wickPoly k (a ^ 2) (a * x)) * wickPoly (n - k) (b ^ 2) (b * y) := by
    ext y; rw [← hab, wickPoly_add_add]
  rw [TauCeti.Probability.mehler_def]
  change (∫ y, wickPoly n 1 (a * x + b * y) ∂(gaussianReal 0 1)) = _
  rw [hexpand, integral_finsetSum _ fun k _ ↦
    (integrable_wickPoly_sq_var_gaussianReal_zero_one (n - k) b).const_mul _]
  simp_rw [integral_const_mul, integral_wickPoly_sq_var_gaussianReal_zero_one]
  rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self, ↓reduceIte, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
      wickPoly_sq_var, ← wickPoly_one_var]
    congr 1; dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  · intro k hk hkn
    simp [Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn)]
  · simp

end Mehler

/-! ### Gaussian chaos orthogonality, correlated contractions, and counterterm stabilization -/

section ChaosAndRenorm

/-- Product of two Wick polynomials `x ↦ W_m(v, x) * W_n(v, x)` is integrable under the centered
Gaussian law `gaussianReal 0 v` for every `v : ℝ≥0`. -/
theorem integrable_wickPoly_mul_wickPoly_gaussianReal (v : ℝ≥0) (m n : ℕ) :
    Integrable (fun x : ℝ ↦ wickPoly m (v : ℝ) x * wickPoly n (v : ℝ) x) (gaussianReal 0 v) := by
  let q : ℝ[X] := wickPolynomial m (v : ℝ) * wickPolynomial n (v : ℝ)
  exact (integrable_eval_gaussianReal 0 v q).congr (Eventually.of_forall fun x ↦ by simp [q])

/-- Every Wick polynomial `x ↦ W_n(v, x)` is integrable under `gaussianReal 0 v`. -/
theorem integrable_wickPoly_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (wickPoly n (v : ℝ)) (gaussianReal 0 v) := by
  simpa only [wickPoly_zero, one_mul] using integrable_wickPoly_mul_wickPoly_gaussianReal v 0 n

/-- **Single-variable Gaussian chaos orthogonality**: under `gaussianReal 0 v` (`v : ℝ≥0`),
`∫ W_m(v, x) * W_n(v, x) ∂(gaussianReal 0 v) = if m = n then n! * v^n else 0`. -/
theorem integral_wickPoly_mul_wickPoly_gaussianReal (v : ℝ≥0) (m n : ℕ) :
    (∫ x : ℝ, wickPoly m (v : ℝ) x * wickPoly n (v : ℝ) x ∂(gaussianReal 0 v)) =
      if m = n then (n.factorial : ℝ) * (v : ℝ) ^ n else 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [gaussianReal_zero_var, NNReal.coe_zero]
    rw [integral_dirac' (fun x : ℝ ↦ wickPoly m 0 x * wickPoly n 0 x) 0
      (((continuous_wickPoly_right m 0).mul (continuous_wickPoly_right n 0)).stronglyMeasurable)]
    simp only [wickPoly_zero_var]
    rcases m with _ | m <;> rcases n with _ | n <;> simp
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set s : ℝ := Real.sqrt (v : ℝ)
    have hs_sq : NNReal.mk (s ^ 2) (sq_nonneg s) * (1 : ℝ≥0) = v := by
      ext; simp [s, Real.sq_sqrt hv_pos.le]
    have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ s * z) = gaussianReal 0 v := by
      simpa [hs_sq] using gaussianReal_map_const_mul (μ := 0) (v := 1) s
    rw [← hmap, integral_map (f := fun x : ℝ ↦ wickPoly m (v : ℝ) x * wickPoly n (v : ℝ) x)
      (by fun_prop)
      (((continuous_wickPoly_right m (v : ℝ)).mul
        (continuous_wickPoly_right n (v : ℝ))).aestronglyMeasurable)]
    have hpoint : (fun z : ℝ ↦ wickPoly m (v : ℝ) (s * z) * wickPoly n (v : ℝ) (s * z)) =
        fun z : ℝ ↦ (s ^ m * s ^ n) * (aeval z (hermite m) * aeval z (hermite n)) := by
      ext z; rw [(Real.sq_sqrt hv_pos.le).symm, wickPoly_sq_var, wickPoly_sq_var]; ring
    rw [hpoint, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
    split_ifs with hmn
    · subst hmn
      rw [show s ^ m * s ^ m = (v : ℝ) ^ m by rw [← mul_pow, Real.mul_self_sqrt hv_pos.le],
        mul_comm]
    · simp

/-- Centered expectation of positive-degree Wick polynomials: for every `v : ℝ≥0` and `1 ≤ n`,
`∫ W_n(v, x) ∂(gaussianReal 0 v) = 0`. -/
theorem integral_wickPoly_gaussianReal_eq_zero (v : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ, wickPoly n (v : ℝ) x ∂(gaussianReal 0 v)) = 0 := by
  have h := integral_wickPoly_mul_wickPoly_gaussianReal v 0 n
  simpa [wickPoly_zero, (Nat.pos_of_ne_zero (by omega) : 0 < n).ne] using h

/-- First coordinate `X(z₁, z₂) = √v₁ * z₁` of the canonical correlated centered Gaussian pair on
`(ℝ × ℝ, (gaussianReal 0 1).prod (gaussianReal 0 1))`. -/
def correlatedGaussianFst (v₁ : ℝ≥0) (z : ℝ × ℝ) : ℝ := Real.sqrt (v₁ : ℝ) * z.1

/-- Defining equation for `ProbabilityTheory.correlatedGaussianFst`. -/
theorem correlatedGaussianFst_def (v₁ : ℝ≥0) :
    correlatedGaussianFst v₁ = fun z : ℝ × ℝ ↦ Real.sqrt (v₁ : ℝ) * z.1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.correlatedGaussianFst`. -/
@[simp, grind =]
theorem correlatedGaussianFst_apply (v₁ : ℝ≥0) (z : ℝ × ℝ) :
    correlatedGaussianFst v₁ z = Real.sqrt (v₁ : ℝ) * z.1 := rfl

/-- Second coordinate `Y(z₁, z₂)` of the canonical correlated centered Gaussian pair of marginal
variances `v₁, v₂` and covariance `c`: `(c / √v₁) * z₁ + √(v₂ - c^2 / v₁) * z₂` when `v₁ > 0`, and
`√v₂ * z₂` when `v₁ = 0`. -/
def correlatedGaussianSnd (v₁ v₂ : ℝ≥0) (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  if (v₁ : ℝ) = 0 then Real.sqrt (v₂ : ℝ) * z.2
  else (c / Real.sqrt (v₁ : ℝ)) * z.1 + Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ)) * z.2

/-- Defining equation for `ProbabilityTheory.correlatedGaussianSnd`. -/
theorem correlatedGaussianSnd_def (v₁ v₂ : ℝ≥0) (c : ℝ) :
    correlatedGaussianSnd v₁ v₂ c = fun z : ℝ × ℝ ↦
      if (v₁ : ℝ) = 0 then Real.sqrt (v₂ : ℝ) * z.2
      else (c / Real.sqrt (v₁ : ℝ)) * z.1 + Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ)) * z.2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.correlatedGaussianSnd`. -/
@[simp, grind =]
theorem correlatedGaussianSnd_apply (v₁ v₂ : ℝ≥0) (c : ℝ) (z : ℝ × ℝ) :
    correlatedGaussianSnd v₁ v₂ c z =
      if (v₁ : ℝ) = 0 then Real.sqrt (v₂ : ℝ) * z.2
      else (c / Real.sqrt (v₁ : ℝ)) * z.1 + Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ)) * z.2 := rfl

/-- At `v₁ = 0`, `correlatedGaussianSnd` reduces to `√v₂ * z₂`. -/
@[grind =]
theorem correlatedGaussianSnd_zero_left (v₂ : ℝ≥0) (c : ℝ) (z : ℝ × ℝ) :
    correlatedGaussianSnd 0 v₂ c z = Real.sqrt (v₂ : ℝ) * z.2 := by simp

/-- When `v₁ > 0`, `correlatedGaussianSnd` evaluates to the Cholesky linear combination
`(c / √v₁) * z₁ + √(v₂ - c^2 / v₁) * z₂`. -/
theorem correlatedGaussianSnd_of_pos {v₁ : ℝ≥0} (hv₁ : 0 < (v₁ : ℝ)) (v₂ : ℝ≥0) (c : ℝ)
    (z : ℝ × ℝ) :
    correlatedGaussianSnd v₁ v₂ c z =
      (c / Real.sqrt (v₁ : ℝ)) * z.1 + Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ)) * z.2 :=
  ite_eq_right hv₁.ne'

/-- Continuity of `correlatedGaussianFst v₁`. -/
@[fun_prop]
theorem continuous_correlatedGaussianFst (v₁ : ℝ≥0) : Continuous (correlatedGaussianFst v₁) :=
  continuous_const.mul continuous_fst

/-- Borel measurability of `correlatedGaussianFst v₁`. -/
@[fun_prop]
theorem measurable_correlatedGaussianFst (v₁ : ℝ≥0) : Measurable (correlatedGaussianFst v₁) :=
  (continuous_correlatedGaussianFst v₁).measurable

/-- Continuity of `correlatedGaussianSnd v₁ v₂ c`. -/
@[fun_prop]
theorem continuous_correlatedGaussianSnd (v₁ v₂ : ℝ≥0) (c : ℝ) :
    Continuous (correlatedGaussianSnd v₁ v₂ c) := by
  rw [correlatedGaussianSnd_def]
  by_cases hv₁ : (v₁ : ℝ) = 0 <;> simp only [hv₁, ↓reduceIte]
  · exact continuous_const.mul continuous_snd
  · exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

/-- Borel measurability of `correlatedGaussianSnd v₁ v₂ c`. -/
@[fun_prop]
theorem measurable_correlatedGaussianSnd (v₁ v₂ : ℝ≥0) (c : ℝ) :
    Measurable (correlatedGaussianSnd v₁ v₂ c) :=
  (continuous_correlatedGaussianSnd v₁ v₂ c).measurable

private lemma integral_sq_gaussianReal_zero_one : (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

/-- Marginal second moment `E[X^2] = v₁` of `correlatedGaussianFst v₁` under
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem integral_sq_correlatedGaussianFst (v₁ : ℝ≥0) :
    (∫ z : ℝ × ℝ, (correlatedGaussianFst v₁ z) ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = (v₁ : ℝ) := by
  have hpoint : (fun z : ℝ × ℝ ↦ (correlatedGaussianFst v₁ z) ^ 2) =
      fun z : ℝ × ℝ ↦ ((v₁ : ℝ) * z.1 ^ 2) * (1 : ℝ) := by
    ext z; rw [correlatedGaussianFst_apply, mul_pow, Real.sq_sqrt v₁.coe_nonneg, mul_one]
  rw [hpoint, integral_prod_mul (fun x : ℝ ↦ (v₁ : ℝ) * x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_const_mul, integral_sq_gaussianReal_zero_one, integral_const]
  simp

/-- Marginal second moment `E[Y^2] = v₂` of `correlatedGaussianSnd v₁ v₂ c` under
`(gaussianReal 0 1).prod (gaussianReal 0 1)` whenever `c^2 ≤ v₁ * v₂`. -/
theorem integral_sq_correlatedGaussianSnd {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hc : c ^ 2 ≤ (v₁ : ℝ) * (v₂ : ℝ)) :
    (∫ z : ℝ × ℝ, (correlatedGaussianSnd v₁ v₂ c z) ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = (v₂ : ℝ) := by
  by_cases hv₁ : (v₁ : ℝ) = 0
  · have hpoint : (fun z : ℝ × ℝ ↦ (correlatedGaussianSnd v₁ v₂ c z) ^ 2) =
        fun z : ℝ × ℝ ↦ (1 : ℝ) * ((v₂ : ℝ) * z.2 ^ 2) := by
      ext z; simp [correlatedGaussianSnd_apply, hv₁, mul_pow, Real.sq_sqrt v₂.coe_nonneg]
    rw [hpoint, integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ (v₂ : ℝ) * y ^ 2),
      integral_const, integral_const_mul, integral_sq_gaussianReal_zero_one]; simp
  · have hv₁_pos : 0 < (v₁ : ℝ) := lt_of_le_of_ne v₁.coe_nonneg (Ne.symm hv₁)
    set a : ℝ := c / Real.sqrt (v₁ : ℝ)
    set b : ℝ := Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ))
    have hb_nn : 0 ≤ (v₂ : ℝ) - c ^ 2 / (v₁ : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hv₁_pos]; linarith
    have hab : a ^ 2 + b ^ 2 = (v₂ : ℝ) := by
      dsimp only [a, b]; rw [div_pow, Real.sq_sqrt v₁.coe_nonneg, Real.sq_sqrt hb_nn]; ring
    let L : ℝ × ℝ → ℝ := fun z ↦ a * z.1 + b * z.2
    have hpoint : (fun z : ℝ × ℝ ↦ (correlatedGaussianSnd v₁ v₂ c z) ^ 2) = fun z ↦ (L z) ^ 2 :=
      funext fun z ↦ by simp [correlatedGaussianSnd_apply, hv₁, L, a, b]
    have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map L = gaussianReal 0 v₂ := by
      have hconv : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map L =
          ((gaussianReal 0 1).map (fun x ↦ a * x)) ∗ ((gaussianReal 0 1).map (fun y ↦ b * y)) := by
        rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [hconv, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one, gaussianReal_conv_gaussianReal, zero_add]
      congr 1; ext; simpa using hab
    rw [hpoint, ← integral_map (by fun_prop) (continuous_pow 2).aestronglyMeasurable, hmap]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v₂

/-- Exact covariance `E[X * Y] = c` of `(correlatedGaussianFst v₁, correlatedGaussianSnd v₁ v₂ c)`
whenever `c^2 ≤ v₁ * v₂`. -/
theorem integral_correlatedGaussianFst_mul_snd {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hc : c ^ 2 ≤ (v₁ : ℝ) * (v₂ : ℝ)) :
    (∫ z : ℝ × ℝ, correlatedGaussianFst v₁ z * correlatedGaussianSnd v₁ v₂ c z
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = c := by
  by_cases hv₁ : (v₁ : ℝ) = 0
  · have hc0 : c = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [mul_eq_zero_of_left hv₁ (v₂ : ℝ)]) (sq_nonneg c))
    have hpoint : (fun z : ℝ × ℝ ↦ correlatedGaussianFst v₁ z * correlatedGaussianSnd v₁ v₂ c z) =
        fun _ ↦ 0 := funext fun z ↦ by simp [correlatedGaussianFst_apply, hv₁]
    rw [hpoint, hc0, integral_zero]
  · have hv₁_pos : 0 < (v₁ : ℝ) := lt_of_le_of_ne v₁.coe_nonneg (Ne.symm hv₁)
    set s : ℝ := Real.sqrt (v₁ : ℝ)
    set b : ℝ := Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ))
    have hpoint : (fun z : ℝ × ℝ ↦ correlatedGaussianFst v₁ z * correlatedGaussianSnd v₁ v₂ c z) =
        fun z : ℝ × ℝ ↦ (c * z.1 ^ 2) * (1 : ℝ) + (s * z.1) * (b * z.2) := by
      ext z; simp only [correlatedGaussianFst_apply, correlatedGaussianSnd_apply, hv₁, ↓reduceIte]
      dsimp only [s, b]; field_simp [(Real.sqrt_pos.mpr hv₁_pos).ne']
    have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
      simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
    rw [hpoint, integral_add
        (((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul c).mul_prod (integrable_const 1))
        ((hid.const_mul s).mul_prod (hid.const_mul b)),
      integral_prod_mul (fun x : ℝ ↦ c * x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (fun x : ℝ ↦ s * x) (fun y : ℝ ↦ b * y),
      integral_const_mul, integral_sq_gaussianReal_zero_one, integral_const,
      integral_const_mul, integral_id_gaussianReal]; simp

private lemma integrable_wickProd_term (m k : ℕ) (s a b : ℝ) (n : ℕ) :
    Integrable
      (fun z : ℝ × ℝ ↦
        ((n.choose k : ℝ) * wickPoly m (s ^ 2) (s * z.1) * wickPoly k (a ^ 2) (a * z.1)) *
          wickPoly (n - k) (b ^ 2) (b * z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let q : ℝ[X] := Polynomial.C (n.choose k : ℝ) *
    (wickPolynomial m (s ^ 2)).comp (Polynomial.C s * Polynomial.X) *
    (wickPolynomial k (a ^ 2)).comp (Polynomial.C a * Polynomial.X)
  have hleft : Integrable
      (fun x : ℝ ↦ (n.choose k : ℝ) * wickPoly m (s ^ 2) (s * x) * wickPoly k (a ^ 2) (a * x))
      (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal 0 1 q).congr (Eventually.of_forall fun x ↦ by simp [q])
  exact hleft.mul_prod (integrable_wickPoly_sq_var_gaussianReal_zero_one (n - k) b)

private lemma wickPoly_correlatedGaussian_prod_expand {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hv₁ : 0 < (v₁ : ℝ)) (hc : c ^ 2 ≤ (v₁ : ℝ) * (v₂ : ℝ)) (m n : ℕ) (z : ℝ × ℝ) :
    let s : ℝ := Real.sqrt (v₁ : ℝ)
    let a : ℝ := c / s
    let b : ℝ := Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ))
    wickPoly m (v₁ : ℝ) (correlatedGaussianFst v₁ z) *
        wickPoly n (v₂ : ℝ) (correlatedGaussianSnd v₁ v₂ c z) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * wickPoly m (s ^ 2) (s * z.1) * wickPoly k (a ^ 2) (a * z.1)) *
          wickPoly (n - k) (b ^ 2) (b * z.2) := by
  intro s a b
  have hb_nn : 0 ≤ (v₂ : ℝ) - c ^ 2 / (v₁ : ℝ) := by rw [sub_nonneg, div_le_iff₀ hv₁]; linarith
  have hab : a ^ 2 + b ^ 2 = (v₂ : ℝ) := by
    dsimp only [a, b, s]; rw [div_pow, Real.sq_sqrt v₁.coe_nonneg, Real.sq_sqrt hb_nn]; ring
  have hs2 : (v₁ : ℝ) = s ^ 2 := (Real.sq_sqrt v₁.coe_nonneg).symm
  have hfst : correlatedGaussianFst v₁ z = s * z.1 := rfl
  have hsnd : correlatedGaussianSnd v₁ v₂ c z = a * z.1 + b * z.2 :=
    correlatedGaussianSnd_of_pos hv₁ v₂ c z
  rw [hfst, hsnd, hs2, ← hab, wickPoly_add_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Product integrability of `z ↦ W_m(v₁, X(z)) * W_n(v₂, Y(z))` on
`(ℝ × ℝ, (gaussianReal 0 1).prod (gaussianReal 0 1))` whenever `c^2 ≤ v₁ * v₂`. -/
theorem integrable_wickPoly_correlatedGaussian_prod {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hc : c ^ 2 ≤ (v₁ : ℝ) * (v₂ : ℝ)) (m n : ℕ) :
    Integrable
      (fun z : ℝ × ℝ ↦
        wickPoly m (v₁ : ℝ) (correlatedGaussianFst v₁ z) *
          wickPoly n (v₂ : ℝ) (correlatedGaussianSnd v₁ v₂ c z))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  by_cases hv₁ : (v₁ : ℝ) = 0
  · have hv₁0 : v₁ = 0 := NNReal.eq hv₁
    subst hv₁0
    have h2 : Integrable (fun y : ℝ ↦ wickPoly n (v₂ : ℝ) (Real.sqrt (v₂ : ℝ) * y))
        (gaussianReal 0 1) := by
      have hv₂ := integrable_wickPoly_sq_var_gaussianReal_zero_one n (Real.sqrt (v₂ : ℝ))
      rwa [Real.sq_sqrt v₂.coe_nonneg] at hv₂
    exact ((integrable_const (wickPoly m 0 0)).mul_prod h2).congr (Eventually.of_forall fun z ↦ by
      simp [correlatedGaussianFst_apply, correlatedGaussianSnd_apply])
  · have hv₁_pos : 0 < (v₁ : ℝ) := lt_of_le_of_ne v₁.coe_nonneg (Ne.symm hv₁)
    rw [funext (wickPoly_correlatedGaussian_prod_expand hv₁_pos hc m n)]
    exact integrable_finsetSum _ fun k _ ↦ integrable_wickProd_term m k _ _ _ n

/-- **Correlated bivariate Wick contraction** (diagrammatic two-point formula): for `v₁, v₂ : ℝ≥0`
and `c : ℝ` satisfying `c^2 ≤ v₁ * v₂`,
`∫ W_m(v₁, X(z)) * W_n(v₂, Y(z)) ∂(γ ⊗ γ)(z) = if m = n then n! * c^n else 0`. -/
theorem integral_wickPoly_correlatedGaussian_prod {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hc : c ^ 2 ≤ (v₁ : ℝ) * (v₂ : ℝ)) (m n : ℕ) :
    (∫ z : ℝ × ℝ,
        wickPoly m (v₁ : ℝ) (correlatedGaussianFst v₁ z) *
          wickPoly n (v₂ : ℝ) (correlatedGaussianSnd v₁ v₂ c z)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      if m = n then (n.factorial : ℝ) * c ^ n else 0 := by
  by_cases hv₁ : (v₁ : ℝ) = 0
  · have hc0 : c = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [mul_eq_zero_of_left hv₁ (v₂ : ℝ)]) (sq_nonneg c))
    have hv₁0 : v₁ = 0 := NNReal.eq hv₁
    subst hv₁0 hc0
    have hpoint : (fun z : ℝ × ℝ ↦
          wickPoly m ((0 : ℝ≥0) : ℝ) (correlatedGaussianFst 0 z) *
            wickPoly n (v₂ : ℝ) (correlatedGaussianSnd 0 v₂ 0 z)) =
        fun z : ℝ × ℝ ↦
          (0 : ℝ) ^ m * wickPoly n (Real.sqrt (v₂ : ℝ) ^ 2) (Real.sqrt (v₂ : ℝ) * z.2) := by
      ext z; simp [correlatedGaussianFst_apply, correlatedGaussianSnd_apply, wickPoly_zero_var,
        Real.sq_sqrt v₂.coe_nonneg]
    rw [hpoint,
      integral_prod_mul (fun _ : ℝ ↦ (0 : ℝ) ^ m)
        (fun y : ℝ ↦ wickPoly n (Real.sqrt (v₂ : ℝ) ^ 2) (Real.sqrt (v₂ : ℝ) * y)),
      integral_const, integral_wickPoly_sq_var_gaussianReal_zero_one]
    rcases m with _ | m <;> rcases n with _ | n <;> simp
  · have hv₁_pos : 0 < (v₁ : ℝ) := lt_of_le_of_ne v₁.coe_nonneg (Ne.symm hv₁)
    set s : ℝ := Real.sqrt (v₁ : ℝ)
    set a : ℝ := c / s
    set b : ℝ := Real.sqrt ((v₂ : ℝ) - c ^ 2 / (v₁ : ℝ))
    rw [funext (wickPoly_correlatedGaussian_prod_expand hv₁_pos hc m n),
      integral_finsetSum _ fun k _ ↦ integrable_wickProd_term m k s a b n]
    have hterm_eval : ∀ k ∈ Finset.range (n + 1),
        (∫ z : ℝ × ℝ,
            ((n.choose k : ℝ) * wickPoly m (s ^ 2) (s * z.1) * wickPoly k (a ^ 2) (a * z.1)) *
              wickPoly (n - k) (b ^ 2) (b * z.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
        (∫ x : ℝ,
            (n.choose k : ℝ) * wickPoly m (s ^ 2) (s * x) * wickPoly k (a ^ 2) (a * x)
          ∂(gaussianReal 0 1)) *
          if n - k = 0 then 1 else 0 := fun k _ ↦ by
      rw [integral_prod_mul
        (fun x : ℝ ↦ (n.choose k : ℝ) * wickPoly m (s ^ 2) (s * x) * wickPoly k (a ^ 2) (a * x))
        (fun y : ℝ ↦ wickPoly (n - k) (b ^ 2) (b * y)),
        integral_wickPoly_sq_var_gaussianReal_zero_one]
    rw [Finset.sum_congr rfl hterm_eval, Finset.sum_eq_single n]
    · simp only [Nat.sub_self, ↓reduceIte, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
      have hrewrite : (fun x : ℝ ↦ wickPoly m (s ^ 2) (s * x) * wickPoly n (a ^ 2) (a * x)) =
          fun x : ℝ ↦ (s ^ m * a ^ n) * (aeval x (hermite m) * aeval x (hermite n)) := by
        ext x; rw [wickPoly_sq_var, wickPoly_sq_var]; ring
      rw [hrewrite, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
      split_ifs with hmn
      · subst hmn
        rw [← mul_pow, mul_div_cancel₀ c (Real.sqrt_pos.mpr hv₁_pos).ne', mul_comm]
      · simp
    · intro k hk hkn
      simp [Nat.sub_ne_zero_of_lt
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn)]
    · simp

/-- **Law-invariant correlated Wick contraction on an arbitrary probability space**:
if `(X̃, Ỹ)` on `(Ω, P)` has the law of `(correlatedGaussianFst v₁, correlatedGaussianSnd v₁ v₂ c)`
under `(gaussianReal 0 1).prod (gaussianReal 0 1)` with `c^2 ≤ v₁ * v₂`, then
`∫ W_m(v₁, X̃ ω) * W_n(v₂, Ỹ ω) ∂P = if m = n then n! * c^n else 0`. -/
theorem integral_wickPoly_of_hasLaw_correlatedGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0} {c : ℝ}
    (hc : c ^ 2 ≤ (v₁ : ℝ) * (v₂ : ℝ))
    (hlaw : HasLaw (fun ω ↦ (X ω, Y ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun z : ℝ × ℝ ↦ (correlatedGaussianFst v₁ z, correlatedGaussianSnd v₁ v₂ c z))) P)
    (m n : ℕ) :
    ∫ ω, wickPoly m (v₁ : ℝ) (X ω) * wickPoly n (v₂ : ℝ) (Y ω) ∂P =
      if m = n then (n.factorial : ℝ) * c ^ n else 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ wickPoly m (v₁ : ℝ) p.1 * wickPoly n (v₂ : ℝ) p.2
  have hg_cont : Continuous g :=
    ((continuous_wickPoly_right m (v₁ : ℝ)).comp continuous_fst).mul
      ((continuous_wickPoly_right n (v₂ : ℝ)).comp continuous_snd)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (correlatedGaussianFst v₁ z, correlatedGaussianSnd v₁ v₂ c z)
  have hΦ_meas : Measurable Φ := by fun_prop
  calc
    ∫ ω, wickPoly m (v₁ : ℝ) (X ω) * wickPoly n (v₂ : ℝ) (Y ω) ∂P
        = ∫ ω, (g ∘ fun ω' ↦ (X ω', Y ω')) ω ∂P := rfl
    _ = ∫ p, g p ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map Φ) :=
          hlaw.integral_comp hg_cont.aestronglyMeasurable
    _ = ∫ z, g (Φ z) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          integral_map hΦ_meas.aemeasurable hg_cont.aestronglyMeasurable
    _ = if m = n then (n.factorial : ℝ) * c ^ n else 0 :=
          integral_wickPoly_correlatedGaussian_prod hc m n

/-- **Unrenormalized quadratic two-point correlation**: for marginal variance `v : ℝ≥0` and
covariance `c : ℝ` with `|c| ≤ v`, `E[X^2 * Y^2] = v^2 + 2 * c^2`. -/
theorem integral_sq_correlatedGaussian_prod {v : ℝ≥0} {c : ℝ} (hc : |c| ≤ (v : ℝ)) :
    (∫ z : ℝ × ℝ,
        (correlatedGaussianFst v z) ^ 2 * (correlatedGaussianSnd v v c z) ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = (v : ℝ) ^ 2 + 2 * c ^ 2 := by
  have hc2 : c ^ 2 ≤ (v : ℝ) * (v : ℝ) := by
    simpa [sq_abs, sq] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  let f22 : ℝ × ℝ → ℝ := fun z ↦
    wickPoly 2 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 2 (v : ℝ) (correlatedGaussianSnd v v c z)
  let f20 : ℝ × ℝ → ℝ := fun z ↦
    (v : ℝ) * (wickPoly 2 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 0 (v : ℝ) (correlatedGaussianSnd v v c z))
  let f02 : ℝ × ℝ → ℝ := fun z ↦
    (v : ℝ) * (wickPoly 0 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 2 (v : ℝ) (correlatedGaussianSnd v v c z))
  let f00 : ℝ × ℝ → ℝ := fun _ ↦ (v : ℝ) ^ 2
  have h22 : Integrable f22 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_wickPoly_correlatedGaussian_prod hc2 2 2
  have h20 : Integrable f20 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_wickPoly_correlatedGaussian_prod hc2 2 0).const_mul (v : ℝ)
  have h02 : Integrable f02 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_wickPoly_correlatedGaussian_prod hc2 0 2).const_mul (v : ℝ)
  have h00 : Integrable f00 ((gaussianReal 0 1).prod (gaussianReal 0 1)) := integrable_const _
  have hpoint : (fun z : ℝ × ℝ ↦
        (correlatedGaussianFst v z) ^ 2 * (correlatedGaussianSnd v v c z) ^ 2) =
      fun z ↦ (f22 z + f20 z) + (f02 z + f00 z) := funext fun z ↦ by
    dsimp only [f22, f20, f02, f00]
    rw [sq_eq_wickPoly_two_add (v : ℝ) (correlatedGaussianFst v z),
      sq_eq_wickPoly_two_add (v : ℝ) (correlatedGaussianSnd v v c z), wickPoly_zero, wickPoly_zero]
    ring
  have hf00 : ∫ _ : ℝ × ℝ, (v : ℝ) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (v : ℝ) ^ 2 := by simp
  rw [hpoint,
    integral_add (f := fun z ↦ f22 z + f20 z) (g := fun z ↦ f02 z + f00 z)
      (h22.add h20) (h02.add h00),
    integral_add h22 h20, integral_add h02 h00]
  dsimp only [f22, f20, f02, f00]
  rw [integral_const_mul, integral_const_mul, hf00]
  simp only [integral_wickPoly_correlatedGaussian_prod hc2, ↓reduceIte,
    (by decide : (2 : ℕ) ≠ 0), (by decide : (0 : ℕ) ≠ 2), Nat.factorial]; ring

/-- **Wick-renormalized quadratic two-point correlation**: subtracting the variance counterterm `v`
yields `E[W_2(v, X) * W_2(v, Y)] = 2 * c^2`, completely independent of `v`. -/
theorem integral_wickPoly_two_correlatedGaussian_prod {v : ℝ≥0} {c : ℝ} (hc : |c| ≤ (v : ℝ)) :
    (∫ z : ℝ × ℝ,
        wickPoly 2 (v : ℝ) (correlatedGaussianFst v z) *
          wickPoly 2 (v : ℝ) (correlatedGaussianSnd v v c z)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = 2 * c ^ 2 := by
  have hc2 : c ^ 2 ≤ (v : ℝ) * (v : ℝ) := by
    simpa [sq_abs, sq] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  rw [integral_wickPoly_correlatedGaussian_prod hc2 2 2]; simp [Nat.factorial]

/-- **Ultraviolet divergence of unrenormalized quadratic correlations**: along any variance sequence
`v_k → +∞`, the raw quadratic correlation `E[X_k^2 * Y_k^2]` diverges to `+∞`. -/
theorem tendsto_integral_sq_correlatedGaussian_atTop {v : ℕ → ℝ≥0} (c : ℝ)
    (hv : Tendsto (fun k ↦ (v k : ℝ)) atTop atTop) :
    Tendsto
      (fun k ↦ ∫ z : ℝ × ℝ,
        (correlatedGaussianFst (v k) z) ^ 2 * (correlatedGaussianSnd (v k) (v k) c z) ^ 2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      atTop atTop := by
  have hdiv : Tendsto (fun k ↦ (v k : ℝ) ^ 2 + 2 * c ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hv |>.atTop_add tendsto_const_nhds
  refine hdiv.congr' ?_
  filter_upwards [hv.eventually_ge_atTop |c|] with k hk
  exact (integral_sq_correlatedGaussian_prod hk).symm

/-- **Unrenormalized cubic two-point correlation**: for marginal variance `v : ℝ≥0` and covariance
`c : ℝ` with `|c| ≤ v`, `E[X^3 * Y^3] = 9 * c * v^2 + 6 * c^3`. -/
theorem integral_cube_correlatedGaussian_prod {v : ℝ≥0} {c : ℝ} (hc : |c| ≤ (v : ℝ)) :
    (∫ z : ℝ × ℝ,
        (correlatedGaussianFst v z) ^ 3 * (correlatedGaussianSnd v v c z) ^ 3
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = 9 * c * (v : ℝ) ^ 2 + 6 * c ^ 3 := by
  have hc2 : c ^ 2 ≤ (v : ℝ) * (v : ℝ) := by
    simpa [sq_abs, sq] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  let f33 : ℝ × ℝ → ℝ := fun z ↦
    wickPoly 3 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 3 (v : ℝ) (correlatedGaussianSnd v v c z)
  let f31 : ℝ × ℝ → ℝ := fun z ↦
    (3 * (v : ℝ)) * (wickPoly 3 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 1 (v : ℝ) (correlatedGaussianSnd v v c z))
  let f13 : ℝ × ℝ → ℝ := fun z ↦
    (3 * (v : ℝ)) * (wickPoly 1 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 3 (v : ℝ) (correlatedGaussianSnd v v c z))
  let f11 : ℝ × ℝ → ℝ := fun z ↦
    (9 * (v : ℝ) ^ 2) * (wickPoly 1 (v : ℝ) (correlatedGaussianFst v z) *
      wickPoly 1 (v : ℝ) (correlatedGaussianSnd v v c z))
  have h33 : Integrable f33 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_wickPoly_correlatedGaussian_prod hc2 3 3
  have h31 : Integrable f31 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_wickPoly_correlatedGaussian_prod hc2 3 1).const_mul (3 * (v : ℝ))
  have h13 : Integrable f13 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_wickPoly_correlatedGaussian_prod hc2 1 3).const_mul (3 * (v : ℝ))
  have h11 : Integrable f11 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_wickPoly_correlatedGaussian_prod hc2 1 1).const_mul (9 * (v : ℝ) ^ 2)
  have hpoint : (fun z : ℝ × ℝ ↦
        (correlatedGaussianFst v z) ^ 3 * (correlatedGaussianSnd v v c z) ^ 3) =
      fun z ↦ (f33 z + f31 z) + (f13 z + f11 z) := funext fun z ↦ by
    dsimp only [f33, f31, f13, f11]
    rw [cube_eq_wickPoly_three_add (v : ℝ) (correlatedGaussianFst v z),
      cube_eq_wickPoly_three_add (v : ℝ) (correlatedGaussianSnd v v c z)]; ring
  rw [hpoint,
    integral_add (f := fun z ↦ f33 z + f31 z) (g := fun z ↦ f13 z + f11 z)
      (h33.add h31) (h13.add h11),
    integral_add h33 h31, integral_add h13 h11]
  dsimp only [f33, f31, f13, f11]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [integral_wickPoly_correlatedGaussian_prod hc2, ↓reduceIte,
    (by decide : (3 : ℕ) ≠ 1), (by decide : (1 : ℕ) ≠ 3), Nat.factorial]; ring

/-- **Wick-renormalized cubic two-point correlation**: subtracting the linear mass counterterm
`3 * v * X` yields `E[W_3(v, X) * W_3(v, Y)] = 6 * c^3`, completely independent of `v`. -/
theorem integral_wickPoly_three_correlatedGaussian_prod {v : ℝ≥0} {c : ℝ} (hc : |c| ≤ (v : ℝ)) :
    (∫ z : ℝ × ℝ,
        wickPoly 3 (v : ℝ) (correlatedGaussianFst v z) *
          wickPoly 3 (v : ℝ) (correlatedGaussianSnd v v c z)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = 6 * c ^ 3 := by
  have hc2 : c ^ 2 ≤ (v : ℝ) * (v : ℝ) := by
    simpa [sq_abs, sq] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  rw [integral_wickPoly_correlatedGaussian_prod hc2 3 3]; norm_num [Nat.factorial]

/-- **Ultraviolet norm divergence of unrenormalized cubic correlations**: along any variance
sequence `v_k → +∞`, `‖E[X_k^3 * Y_k^3]‖ → +∞` whenever the covariance `c` is nonzero. -/
theorem tendsto_norm_integral_cube_correlatedGaussian_atTop {v : ℕ → ℝ≥0} {c : ℝ} (hc : c ≠ 0)
    (hv : Tendsto (fun k ↦ (v k : ℝ)) atTop atTop) :
    Tendsto
      (fun k ↦ ‖∫ z : ℝ × ℝ,
        (correlatedGaussianFst (v k) z) ^ 3 * (correlatedGaussianSnd (v k) (v k) c z) ^ 3
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))‖)
      atTop atTop := by
  have hc_pos : 0 < 9 * |c| := mul_pos (by norm_num) (abs_pos.mpr hc)
  have hsq : Tendsto (fun k ↦ (v k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hv
  have hlow : Tendsto (fun k ↦ (9 * |c|) * (v k : ℝ) ^ 2 - 6 * |c| ^ 3) atTop atTop :=
    (hsq.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [hv.eventually_ge_atTop |c|] with k hk
  rw [integral_cube_correlatedGaussian_prod hk, Real.norm_eq_abs]
  have htri : |9 * c * (v k : ℝ) ^ 2| - |6 * c ^ 3| ≤ |9 * c * (v k : ℝ) ^ 2 + 6 * c ^ 3| := by
    have h := abs_sub_abs_le_abs_sub (9 * c * (v k : ℝ) ^ 2) (-(6 * c ^ 3))
    rwa [abs_neg, sub_neg_eq_add] at h
  have ha : |9 * c * (v k : ℝ) ^ 2| = (9 * |c|) * (v k : ℝ) ^ 2 := by
    rw [abs_mul (9 * c) ((v k : ℝ) ^ 2), abs_mul 9 c, abs_of_pos (by norm_num : (0 : ℝ) < 9),
      abs_of_nonneg (sq_nonneg (v k : ℝ))]
  have hb : |6 * c ^ 3| = 6 * |c| ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
  linarith

/-- Two-dimensional radial Green-kernel ultraviolet cutoff variance
`v_ε = ∫_{r ∈ ε..1} r⁻¹ dr` at mollification scale `ε`. -/
def greenLogCutoffVar (ε : ℝ) : ℝ := ∫ r in ε..1, r⁻¹

/-- Defining interval-integral formula for `ProbabilityTheory.greenLogCutoffVar`. -/
theorem greenLogCutoffVar_def (ε : ℝ) : greenLogCutoffVar ε = ∫ r in ε..1, r⁻¹ := rfl

/-- At unit cutoff `ε = 1`, the radial Green-kernel cutoff variance vanishes. -/
@[simp, grind =]
theorem greenLogCutoffVar_one : greenLogCutoffVar 1 = 0 := by simp [greenLogCutoffVar]

/-- Closed logarithmic evaluation `greenLogCutoffVar ε = -log ε` for every positive cutoff `ε > 0`.
-/
theorem greenLogCutoffVar_eq_neg_log {ε : ℝ} (hε : 0 < ε) :
    greenLogCutoffVar ε = -Real.log ε := by
  rw [greenLogCutoffVar_def, integral_inv_of_pos hε one_pos, one_div, Real.log_inv]

/-- On `ε ∈ (0, 1]`, the radial Green-kernel cutoff variance `greenLogCutoffVar ε` is nonnegative.
-/
theorem greenLogCutoffVar_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    0 ≤ greenLogCutoffVar ε := by
  rw [greenLogCutoffVar_eq_neg_log hε.1, neg_nonneg]; exact Real.log_nonpos hε.1.le hε.2

/-- **Logarithmic ultraviolet variance divergence**: as the cutoff `ε → 0⁺`,
`greenLogCutoffVar ε → +∞`. -/
theorem tendsto_greenLogCutoffVar_nhdsWithin_zero_atTop :
    Tendsto greenLogCutoffVar (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (greenLogCutoffVar_eq_neg_log hε).symm

end ChaosAndRenorm

/-! ### Non-vacuity and separation witnesses on nontrivial probability spaces -/

section Witnesses

/-- Non-vacuity witness on a `[Nontrivial]` probability space: at `v = 2` and `c = 1` on
`ℝ × ℝ` equipped with `(gaussianReal 0 1).prod (gaussianReal 0 1)`, the unrenormalized cubic
two-point correlation equals `42`, whereas the Wick-renormalized cubic correlation equals `6` and
distinct Wick chaos degrees `(3, 1)` are strictly orthogonal (`0`). -/
theorem exists_nontrivial_wickChaos_renorm_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧
      ∫ ω, (X ω) ^ 3 * (Y ω) ^ 3 ∂P = 42 ∧
      ∫ ω, wickPoly 3 2 (X ω) * wickPoly 3 2 (Y ω) ∂P = 6 ∧
      ∫ ω, wickPoly 3 2 (X ω) * wickPoly 1 2 (Y ω) ∂P = 0 := by
  refine ⟨ℝ × ℝ, inferInstance, (gaussianReal 0 1).prod (gaussianReal 0 1),
    correlatedGaussianFst 2, correlatedGaussianSnd 2 2 1, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · have h := integral_cube_correlatedGaussian_prod (v := 2) (c := 1) (by norm_num)
    norm_num at h ⊢; exact h
  · have h := integral_wickPoly_three_correlatedGaussian_prod (v := 2) (c := 1) (by norm_num)
    norm_num at h ⊢; exact h
  · simpa using integral_wickPoly_correlatedGaussian_prod (v₁ := 2) (v₂ := 2) (c := 1)
      (by norm_num) 3 1

end Witnesses

end ProbabilityTheory
