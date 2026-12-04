module

public import PaperLib.Optimization.ConsensusBased.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Standard Gaussian Moments and Discrete-Time Quartic Bump Mass Lower Bound

This module establishes the Gaussian moment identities and the discrete-time probability mass
lower bound near the global minimizer for isotropic consensus-based optimization (CBO) on
`EuclideanSpace ℝ (Fin d)`, under standard Lean axioms:

1. **Standard Gaussian moment identities**: integrability of all polynomial norm moments, odd
   symmetry cancellation, directional second-moment identity `∫ ⟪u, z⟫^2 = ‖u‖^2`, and isotropic
   norm second moment `∫ ‖z‖^2 = d` for `stdGaussian (EuclideanSpace ℝ (Fin d))`.
2. **Single-step isotropic Euler–Maruyama map**: `ConsensusBased.meanFieldStepMap` and its
   continuity.
3. **Quartic bump mass lower bound**: using the purely algebraic global inequality
   `a^4 + 4 a^3 b + 6 a^2 b^2 + 4 a b^3 ≤ (max 0 (a + b))^4` for `a ≥ 0`, proves a uniform
   one-step lower bound on the integral of `ConsensusBased.quarticBump` under any isotropic
   Euler–Maruyama pushforward with bounded consensus deviation `‖m - xStar‖ ≤ B`, independent
   of the inverse temperature `β`.

## Main definitions

- `ConsensusBased.meanFieldStepMap`: single-step isotropic Euler–Maruyama transition map
  `(x, η) ↦ x + (Δt * lam) • (xBar - x) + (Real.sqrt Δt * σ * ‖xBar - x‖) • η`.
- `ConsensusBased.quarticBump`: compactly supported quartic bump
  `(max 0 (1 - ‖x - xStar‖^2 / r^2))^4`.

## Main results

- `ConsensusBased.integrable_norm_pow_stdGaussian`, `ConsensusBased.integral_odd_stdGaussian`,
  `ConsensusBased.integral_inner_sq_stdGaussian`, `ConsensusBased.integral_norm_sq_stdGaussian`.
- `ConsensusBased.max_zero_pow_four_ge`: global algebraic quartic truncation lower bound.
- `ConsensusBased.integral_quarticBump_pos_of_mem_support`: strict positivity when
  `xStar ∈ ρ.support`.
- `ConsensusBased.integral_quarticBump_step_ge`: discrete-time one-step mass lower bound.

## References

- M. Fornasier, T. Klock, and K. Riedl, *Consensus-Based Optimization Methods Converge Globally*,
  SIAM Journal on Optimization, 34(3), 2024, pp. 2973–3004,
  DOI: `10.1137/22m1527805`.
- R. Pinnau, C. Totzeck, O. Tse, and S. Martin, *A consensus-based model for global optimization
  and its mean-field limit*, Mathematical Models and Methods in Applied Sciences, 27(1), 2017,
  pp. 183–204, DOI: `10.1142/s0218202517400061`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace Topology

open ConsensusBased

namespace PaperLib.ConsensusBased

/-! ### Standard Gaussian moment identities on `EuclideanSpace ℝ (Fin d)` -/

/-- Every polynomial power `z ↦ ‖z‖ ^ p` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_norm_pow_stdGaussian (d p : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hchi : Integrable (fun r : ℝ ↦ r ^ p)
      (TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) 1) :=
    TauCeti.Probability.integrable_pow_chiMeasure _ _ p
  rw [← TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))] at hchi
  exact (integrable_map_measure (continuous_pow p).aestronglyMeasurable
    continuous_norm.aemeasurable).mp hchi

/-- The integral of any odd function under `stdGaussian (EuclideanSpace ℝ (Fin d))` vanishes. -/
theorem integral_odd_stdGaussian {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ∀ z, g (-z) = -g z) :
    ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨continuous_neg.measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have h1 : ∫ z, g (-z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [Function.comp_def] using hmp.integral_comp' (g := g)
  have h2 : ∫ z, g (-z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      -(∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    simp_rw [hg]
    exact integral_neg g
  have h3 : (2 : ℝ) • ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [two_smul]
    calc
      ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) +
          ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) +
            -(∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by rw [← h2, h1]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Directional second moment of `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`∫ ⟪u, z⟫ ^ 2 ∂stdGaussian = ‖u‖ ^ 2`. -/
theorem integral_inner_sq_stdGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪u, z⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ‖u‖ ^ 2 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ u
  have hvar : Var[L; stdGaussian (EuclideanSpace ℝ (Fin d))] = ‖L‖ ^ 2 :=
    variance_dual_stdGaussian L
  have hmean : (stdGaussian (EuclideanSpace ℝ (Fin d)))[L] = 0 :=
    integral_strongDual_stdGaussian L
  have hint : MemLp L 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine memLp_two_iff_integrable_sq L.continuous.aestronglyMeasurable |>.mpr ?_
    refine ((integrable_norm_pow_stdGaussian d 2).const_mul (‖u‖ ^ 2)).mono'
      (L.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs : |⟪u, z⟫| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
    have hsq : ⟪u, z⟫ ^ 2 ≤ (‖u‖ * ‖z‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa only [L, innerSL_apply_apply, mul_pow] using hsq
  rw [variance_eq_sub hint, hmean, zero_pow two_ne_zero, sub_zero] at hvar
  simpa only [L, Pi.pow_apply, innerSL_apply_apply, innerSL_apply_norm] using hvar

/-- Isotropic squared-norm expectation of `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`∫ ‖z‖ ^ 2 ∂stdGaussian = d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) := by
  have hsum : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z‖ ^ 2 = ∑ k : Fin d, ⟪EuclideanSpace.single k (1 : ℝ), z⟫ ^ 2 := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    ext k
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hsum]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [integral_inner_sq_stdGaussian]
    simp
  · intro k _
    refine ((integrable_norm_pow_stdGaussian d 2).const_mul 1).mono'
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
    have hcs := abs_real_inner_le_norm (EuclideanSpace.single k (1 : ℝ)) z
    have hn : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    rw [hn, one_mul] at hcs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-! ### Discrete-time mean-field law recursion and basic integrability -/

/-- Single-step isotropic Euler–Maruyama transition map `(x, η) ↦ x'`. -/
@[expose] noncomputable def meanFieldStepMap {d : ℕ} (Δt lam σ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  eulerMaruyamaStep Δt lam σ id isotropicDiffusionMatrix p.1 xBar p.2

/-- Definitional unfolding of `ConsensusBased.meanFieldStepMap`. -/
lemma meanFieldStepMap_def {d : ℕ} (Δt lam σ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    meanFieldStepMap Δt lam σ xBar p =
      p.1 + (Δt * lam) • (xBar - p.1) + (Real.sqrt Δt * σ * ‖xBar - p.1‖) • p.2 := by
  simp [meanFieldStepMap]

/-- Continuity of `ConsensusBased.meanFieldStepMap`. -/
theorem continuous_meanFieldStepMap {d : ℕ} (Δt lam σ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin d)) :
    Continuous (meanFieldStepMap Δt lam σ xBar) := by
  have hrew : meanFieldStepMap Δt lam σ xBar =
      fun p ↦ p.1 + (Δt * lam) • (xBar - p.1) + (Real.sqrt Δt * σ * ‖xBar - p.1‖) • p.2 :=
    funext (meanFieldStepMap_def Δt lam σ xBar)
  rw [hrew]
  exact (continuous_fst.add ((continuous_const.sub continuous_fst).const_smul (Δt * lam))).add
    ((continuous_const.mul (continuous_norm.comp (continuous_const.sub continuous_fst))).smul
      continuous_snd)


/-! ### Quartic bump function and discrete-time mass lower bound -/

/-- Compactly supported quartic bump `(max 0 (1 - ‖x - xStar‖ ^ 2 / r ^ 2)) ^ 4`. -/
@[expose] noncomputable def quarticBump {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max 0 (1 - ‖x - xStar‖ ^ 2 / r ^ 2)) ^ 4

lemma quarticBump_def {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quarticBump xStar r x = (max 0 (1 - ‖x - xStar‖ ^ 2 / r ^ 2)) ^ 4 := rfl

lemma quarticBump_nonneg {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quarticBump xStar r x := by
  rw [quarticBump_def]; positivity

lemma quarticBump_le_one {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quarticBump xStar r x ≤ 1 := by
  rw [quarticBump_def]
  have hle : max (0 : ℝ) (1 - ‖x - xStar‖ ^ 2 / r ^ 2) ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ ‖x - xStar‖ ^ 2 / r ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  calc
    (max (0 : ℝ) (1 - ‖x - xStar‖ ^ 2 / r ^ 2)) ^ 4 ≤ (1 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (le_max_left _ _) hle 4
    _ = 1 := one_pow 4

lemma continuous_quarticBump {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (quarticBump xStar r) := by
  have hrew : quarticBump xStar r = fun x ↦ (max 0 (1 - ‖x - xStar‖ ^ 2 / r ^ 2)) ^ 4 :=
    funext (quarticBump_def xStar r)
  rw [hrew]
  exact (continuous_const.max (continuous_const.sub
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).div_const (r ^ 2)))).pow 4

lemma quarticBump_eq_zero_of_le {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : r ≤ ‖x - xStar‖) :
    quarticBump xStar r x = 0 := by
  rw [quarticBump_def]
  have hsq : r ^ 2 ≤ ‖x - xStar‖ ^ 2 := pow_le_pow_left₀ hr.le hx 2
  have hdiv : 1 ≤ ‖x - xStar‖ ^ 2 / r ^ 2 := (one_le_div (sq_pos_of_pos hr)).mpr hsq
  rw [max_eq_left (by linarith)]
  norm_num

/-- Whenever `xStar ∈ ρ.support` and `r > 0`, the quartic bump integral is strictly positive. -/
theorem integral_quarticBump_pos_of_mem_support {d : ℕ}
    {xStar : EuclideanSpace ℝ (Fin d)} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r) (hsupp : xStar ∈ ρ.support) :
    0 < ∫ x, quarticBump xStar r x ∂ρ := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball xStar (r / 2)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_mem : xStar ∈ B := Metric.mem_ball_self (half_pos hr)
  have hB_pos : 0 < ρ B :=
    (Measure.mem_support_iff_forall xStar).mp hsupp B (hB_open.mem_nhds hB_mem)
  have hB_real : 0 < ρ.real B := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top ρ B)
  have hint : Integrable (quarticBump xStar r) ρ := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_quarticBump xStar r).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticBump_nonneg xStar r x)]
    exact quarticBump_le_one xStar r x
  have hlow : (3 / 4 : ℝ) ^ 4 * ρ.real B ≤ ∫ x, quarticBump xStar r x ∂ρ := by
    calc
      (3 / 4 : ℝ) ^ 4 * ρ.real B = ∫ _ in B, (3 / 4 : ℝ) ^ 4 ∂ρ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in B, quarticBump xStar r x ∂ρ := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top ρ B))
          hint.integrableOn hB_open.measurableSet fun x hx ↦ ?_
        rw [quarticBump_def]
        have hx' : ‖x - xStar‖ < r / 2 := by simpa [B, dist_eq_norm] using hx
        have hsq : ‖x - xStar‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx'.le 2
        have hdiv : ‖x - xStar‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hr)]
          linarith
        have hge : (3 / 4 : ℝ) ≤ max 0 (1 - ‖x - xStar‖ ^ 2 / r ^ 2) :=
          le_trans (by linarith) (le_max_right _ _)
        exact pow_le_pow_left₀ (by norm_num) hge 4
      _ ≤ ∫ x, quarticBump xStar r x ∂ρ :=
        setIntegral_le_integral hint (ae_of_all _ fun x ↦ quarticBump_nonneg xStar r x)
  exact lt_of_lt_of_le (mul_pos (by norm_num) hB_real) hlow

/-- Purely algebraic quartic truncation inequality: for every `a ≥ 0` and `b ∈ ℝ`,
`a^4 + 4 a^3 b + 6 a^2 b^2 + 4 a b^3 ≤ (max 0 (a + b))^4`. -/
lemma max_zero_pow_four_ge {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 ≤ (max 0 (a + b)) ^ 4 := by
  by_cases hab : 0 ≤ a + b
  · rw [max_eq_right hab]
    have hexp : (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 :=
      by ring
    linarith [pow_nonneg (sq_nonneg b) 2, show (b ^ 2) ^ 2 = b ^ 4 by ring]
  · rw [max_eq_left (le_of_not_ge hab)]
    have hneg : a + b < 0 := lt_of_not_ge hab
    have hle : -(a + b) ≤ -b := by linarith
    have hpow : (-(a + b)) ^ 4 ≤ (-b) ^ 4 := pow_le_pow_left₀ (by linarith) hle 4
    have hexp : a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 =
        (-(a + b)) ^ 4 - (-b) ^ 4 := by ring
    norm_num
    linarith

private lemma integrable_poly_cube_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hpoly : ∀ z : EuclideanSpace ℝ (Fin d),
      (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ≤ 27 * (1 + ‖z‖ ^ 3 + ‖z‖ ^ 6) := by
    intro z
    have h1 : 1 + ‖z‖ + ‖z‖ ^ 2 ≤ 3 * max (max 1 ‖z‖) (‖z‖ ^ 2) := by
      have := le_max_left (1 : ℝ) ‖z‖
      have := le_max_right (1 : ℝ) ‖z‖
      have := le_max_left (max (1 : ℝ) ‖z‖) (‖z‖ ^ 2)
      have := le_max_right (max (1 : ℝ) ‖z‖) (‖z‖ ^ 2)
      linarith
    have hnn : 0 ≤ 1 + ‖z‖ + ‖z‖ ^ 2 := by positivity
    have h3 : (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ≤ 27 * (max (max 1 ‖z‖) (‖z‖ ^ 2)) ^ 3 := by
      calc (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ≤ (3 * max (max 1 ‖z‖) (‖z‖ ^ 2)) ^ 3 :=
            pow_le_pow_left₀ hnn h1 3
        _ = 27 * (max (max 1 ‖z‖) (‖z‖ ^ 2)) ^ 3 := by ring
    have hm3 : (max (max (1 : ℝ) ‖z‖) (‖z‖ ^ 2)) ^ 3 ≤ 1 + ‖z‖ ^ 3 + ‖z‖ ^ 6 := by
      rcases le_total (max (1 : ℝ) ‖z‖) (‖z‖ ^ 2) with h | h
      · rw [max_eq_right h]
        have : (‖z‖ ^ 2) ^ 3 = ‖z‖ ^ 6 := by ring
        linarith [pow_nonneg (norm_nonneg z) 3]
      · rw [max_eq_left h]
        rcases le_total (1 : ℝ) ‖z‖ with h' | h'
        · rw [max_eq_right h']; linarith [pow_nonneg (norm_nonneg z) 6]
        · rw [max_eq_left h']
          linarith [pow_nonneg (norm_nonneg z) 3, pow_nonneg (norm_nonneg z) 6]
    linarith
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ 27 * (1 + ‖z‖ ^ 3 + ‖z‖ ^ 6))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (((integrable_const (1 : ℝ)).add (integrable_norm_pow_stdGaussian d 3)).add
      (integrable_norm_pow_stdGaussian d 6)).const_mul 27
  refine hdom.mono'
    (((continuous_const.add continuous_norm).add (continuous_norm.pow 2)).pow 3
      |>.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hpoly z

private lemma quarticBump_drift_diffusion_ge {d : ℕ} {r V_max lam σ : ℝ}
    (hr : 0 < r) (hVmax : 0 < V_max) (hlam : 0 < lam) (hσ : 0 < σ)
    {u v : EuclideanSpace ℝ (Fin d)} (hu_le : ‖u‖ ≤ r) (hv_le : ‖v‖ ≤ V_max) :
    let a : ℝ := 1 - ‖u‖ ^ 2 / r ^ 2
    let q₁ : ℝ := 2 * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
    let q₂ : ℝ := ((d : ℝ) + 1) * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
    let q₃ : ℝ := 2 * lam ^ 2 / σ ^ 2
    let q : ℝ := max (max q₁ q₂) q₃ + 1;
    (-q) * a ^ 4 ≤
      -(8 * lam / r ^ 2) * a ^ 3 * ⟪u, v⟫ -
        (4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3 * ‖v‖ ^ 2 +
        (24 * σ ^ 2 / r ^ 4) * a ^ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  dsimp only
  set a : ℝ := 1 - ‖u‖ ^ 2 / r ^ 2
  set q₁ : ℝ := 2 * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
  set q₂ : ℝ := ((d : ℝ) + 1) * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
  set q₃ : ℝ := 2 * lam ^ 2 / σ ^ 2
  set q : ℝ := max (max q₁ q₂) q₃ + 1
  have ha_nn : 0 ≤ a := by
    dsimp [a]
    have : ‖u‖ ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) hu_le 2)
    linarith
  have huv_bd : |⟪u, v⟫| ≤ r * V_max :=
    (abs_real_inner_le_norm u v).trans (mul_le_mul hu_le hv_le (norm_nonneg _) hr.le)
  have hdrift_bd : -(8 * lam * V_max / r) * a ^ 3 ≤ -(8 * lam / r ^ 2) * a ^ 3 * ⟪u, v⟫ := by
    have h1 : ⟪u, v⟫ ≤ r * V_max := (le_abs_self _).trans huv_bd
    have h2 : (8 * lam / r ^ 2) * a ^ 3 * ⟪u, v⟫ ≤ (8 * lam / r ^ 2) * a ^ 3 * (r * V_max) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (8 * lam / r ^ 2) * a ^ 3 * (r * V_max) = (8 * lam * V_max / r) * a ^ 3 := by
      field_simp
    linarith
  have hdiff_neg_bd : -(4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2) * a ^ 3 ≤
      -(4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3 * ‖v‖ ^ 2 := by
    have hv2 : ‖v‖ ^ 2 ≤ V_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    have hmul := mul_le_mul_of_nonneg_left hv2
      (by positivity : 0 ≤ (4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3)
    have heq : (4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3 * V_max ^ 2 =
        (4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2) * a ^ 3 := by ring
    linarith
  have hpos_term : 0 ≤ (24 * σ ^ 2 / r ^ 4) * a ^ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  by_cases ha_half : (1 / 2 : ℝ) ≤ a
  · have ha3_le : a ^ 3 ≤ 2 * a ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [ha_half] : (1 : ℝ) ≤ 2 * a)
        (pow_nonneg ha_nn 3)
      have he : 2 * a * a ^ 3 = 2 * a ^ 4 := by ring
      linarith only [hm, he]
    have hq1_le : q₁ ≤ q := by
      have h1 : q₁ ≤ max q₁ q₂ := le_max_left _ _
      have h2 : max q₁ q₂ ≤ max (max q₁ q₂) q₃ := le_max_left _ _
      dsimp [q]; linarith only [h1, h2]
    have h1 : -(q₁ * a ^ 4) ≤ -(8 * lam * V_max / r +
        4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2) * a ^ 3 := by
      have hnn : 0 ≤ 8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2 := by
        positivity
      have hm := mul_le_mul_of_nonneg_left ha3_le hnn
      have he : (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2) * (2 * a ^ 4) =
          q₁ * a ^ 4 := by dsimp [q₁]; ring
      linarith only [hm, he]
    have h2 : -q * a ^ 4 ≤ -(q₁ * a ^ 4) := by
      have hm := mul_le_mul_of_nonneg_right hq1_le (pow_nonneg ha_nn 4)
      linarith only [hm]
    linarith only [hdrift_bd, hdiff_neg_bd, hpos_term, h1, h2]
  · have hu2_ge : r ^ 2 / 2 ≤ ‖u‖ ^ 2 := by
      have ha_lt : 1 - ‖u‖ ^ 2 / r ^ 2 < 1 / 2 := lt_of_not_ge ha_half
      have hdiv : 1 / 2 < ‖u‖ ^ 2 / r ^ 2 := by linarith only [ha_lt]
      rw [lt_div_iff₀ (sq_pos_of_pos hr)] at hdiv
      linarith only [hdiv]
    by_cases ha_d : 1 / ((d : ℝ) + 1) ≤ a
    · have ha3_le : a ^ 3 ≤ ((d : ℝ) + 1) * a ^ 4 := by
        have h1 : 1 ≤ ((d : ℝ) + 1) * a := by
          rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1), mul_comm] at ha_d
        have hm := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha_nn 3)
        have he : ((d : ℝ) + 1) * a * a ^ 3 = ((d : ℝ) + 1) * a ^ 4 := by ring
        linarith only [hm, he]
      have hq2_le : q₂ ≤ q := by
        have h1 : q₂ ≤ max q₁ q₂ := le_max_right _ _
        have h2 : max q₁ q₂ ≤ max (max q₁ q₂) q₃ := le_max_left _ _
        dsimp [q]; linarith only [h1, h2]
      have h1 : -(q₂ * a ^ 4) ≤ -(8 * lam * V_max / r +
          4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2) * a ^ 3 := by
        have hnn : 0 ≤ 8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2 := by
          positivity
        have hm := mul_le_mul_of_nonneg_left ha3_le hnn
        have he : (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2) *
            (((d : ℝ) + 1) * a ^ 4) = q₂ * a ^ 4 := by dsimp [q₂]; ring
        linarith only [hm, he]
      have h2 : -q * a ^ 4 ≤ -(q₂ * a ^ 4) := by
        have hm := mul_le_mul_of_nonneg_right hq2_le (pow_nonneg ha_nn 4)
        linarith only [hm]
      linarith only [hdrift_bd, hdiff_neg_bd, hpos_term, h1, h2]
    · have ha_lt_d : (d : ℝ) * a ≤ 1 := by
        have h1 : a ≤ 1 / ((d : ℝ) + 1) := le_of_not_ge ha_d
        have h2 : a * ((d : ℝ) + 1) ≤ 1 := by
          rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)] at h1
        have he : a * ((d : ℝ) + 1) = (d : ℝ) * a + a := by ring
        linarith only [h2, he, ha_nn]
      have hdiff_pos : (12 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 ≤
          (24 * σ ^ 2 / r ^ 4) * a ^ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hu2_ge
          (by positivity : 0 ≤ (24 * σ ^ 2 / r ^ 4) * a ^ 2 * ‖v‖ ^ 2)
        have h2 : (24 * σ ^ 2 / r ^ 4) * a ^ 2 * ‖v‖ ^ 2 * (r ^ 2 / 2) =
            (12 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 := by
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp; ring
        linarith only [h1, h2]
      have hdiff_neg : (4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3 * ‖v‖ ^ 2 ≤
          (4 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left ha_lt_d
          (by positivity : 0 ≤ (4 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2)
        have heq : (4 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 * ((d : ℝ) * a) =
            (4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3 * ‖v‖ ^ 2 := by ring
        linarith only [h1, heq]
      have ham : (8 * lam / r) * a ^ 3 * ‖v‖ ≤
          (8 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 + q₃ * a ^ 4 := by
        have hsq : 0 ≤ 2 * (2 * σ ^ 2 * ‖v‖ - lam * r * a) ^ 2 * a ^ 2 / (σ ^ 2 * r ^ 2) := by
          positivity
        have hexp : 2 * (2 * σ ^ 2 * ‖v‖ - lam * r * a) ^ 2 * a ^ 2 / (σ ^ 2 * r ^ 2) =
            (8 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 + (2 * lam ^ 2 / σ ^ 2) * a ^ 4 -
              (8 * lam / r) * a ^ 3 * ‖v‖ := by
          have hσ_ne : σ ≠ 0 := hσ.ne'
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp
          ring
        dsimp [q₃]
        linarith only [hsq, hexp]
      have hdrift_v : (8 * lam / r ^ 2) * a ^ 3 * ⟪u, v⟫ ≤ (8 * lam / r) * a ^ 3 * ‖v‖ := by
        have h1 : ⟪u, v⟫ ≤ r * ‖v‖ :=
          (le_abs_self _).trans ((abs_real_inner_le_norm u v).trans
            (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (8 * lam / r ^ 2) * a ^ 3)
        have h3 : (8 * lam / r ^ 2) * a ^ 3 * (r * ‖v‖) = (8 * lam / r) * a ^ 3 * ‖v‖ := by
          field_simp
        linarith only [h2, h3]
      have hq3_le : q₃ ≤ q := by
        have h1 : q₃ ≤ max (max q₁ q₂) q₃ := le_max_right _ _
        dsimp [q]; linarith only [h1]
      have hq3_a : -q * a ^ 4 ≤ -(q₃ * a ^ 4) := by
        have hm := mul_le_mul_of_nonneg_right hq3_le (pow_nonneg ha_nn 4)
        linarith only [hm]
      have hsplit : (12 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 =
          (4 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 + (8 * σ ^ 2 / r ^ 2) * a ^ 2 * ‖v‖ ^ 2 := by ring
      linarith only [hdiff_pos, hdiff_neg, ham, hdrift_v, hq3_a, hsplit]

private lemma quarticBump_cubic_tail_bound {d : ℕ} {r V_max lam σ Δt : ℝ}
    (hr : 0 < r) (hVmax : 0 < V_max) (hlam : 0 < lam) (hσ : 0 < σ)
    (hΔt : 0 < Δt) (hΔt1 : Δt ≤ 1)
    {u v : EuclideanSpace ℝ (Fin d)} (hu_le : ‖u‖ ≤ r) (hv_le : ‖v‖ ≤ V_max)
    (η : EuclideanSpace ℝ (Fin d)) :
    let c₁ : ℝ := Δt * lam
    let c₂ : ℝ := Real.sqrt Δt * σ * ‖v‖
    let X : ℝ := -(2 * c₂ / r ^ 2) * ⟪u, η⟫
    let Y : ℝ := -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
    let Z : ℝ := -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2) / r ^ 2
    let b : ℝ := X + Y + Z
    let K₁ : ℝ := 2 * σ * V_max / r
    let K₂ : ℝ := (2 * lam * r * V_max + lam ^ 2 * V_max ^ 2 +
      2 * lam * σ * V_max ^ 2 + σ ^ 2 * V_max ^ 2) / r ^ 2
    let K₃ : ℝ := 3 * ((K₁ + K₂) ^ 2 + K₁ ^ 2)
    |X| ≤ K₁ * Real.sqrt Δt * ‖η‖ ∧
      X ^ 3 - K₂ * K₃ * Δt ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3 ≤ b ^ 3 := by
  dsimp only
  set c₁ : ℝ := Δt * lam
  set c₂ : ℝ := Real.sqrt Δt * σ * ‖v‖
  set X : ℝ := -(2 * c₂ / r ^ 2) * ⟪u, η⟫
  set Y : ℝ := -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
  set Z : ℝ := -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2) / r ^ 2
  set b : ℝ := X + Y + Z
  set K₁ : ℝ := 2 * σ * V_max / r
  set K₂ : ℝ := (2 * lam * r * V_max + lam ^ 2 * V_max ^ 2 +
    2 * lam * σ * V_max ^ 2 + σ ^ 2 * V_max ^ 2) / r ^ 2
  set K₃ : ℝ := 3 * ((K₁ + K₂) ^ 2 + K₁ ^ 2)
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg hΔt.le hlam.le
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ.le) (norm_nonneg _)
  have hc₂_sq : c₂ ^ 2 = Δt * σ ^ 2 * ‖v‖ ^ 2 := by
    dsimp [c₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hΔt.le]
  have hsqrt_le : Real.sqrt Δt ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hΔt1
  have hΔt_le_sqrt : Δt ≤ Real.sqrt Δt := by
    calc Δt = Real.sqrt Δt * Real.sqrt Δt := (Real.mul_self_sqrt hΔt.le).symm
      _ ≤ Real.sqrt Δt * 1 := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = Real.sqrt Δt := mul_one _
  have hX_bd : |X| ≤ K₁ * Real.sqrt Δt * ‖η‖ := by
    dsimp [X, K₁, c₂]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hcs : |⟪u, η⟫| ≤ r * ‖η‖ :=
      (abs_real_inner_le_norm u η).trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _))
    have hmul : 2 * (Real.sqrt Δt * σ * ‖v‖) ≤ 2 * (Real.sqrt Δt * σ * V_max) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv_le (mul_nonneg (Real.sqrt_nonneg _) hσ.le)) (by norm_num)
    have hfac : 2 * (Real.sqrt Δt * σ * ‖v‖) / r ^ 2 ≤ 2 * (Real.sqrt Δt * σ * V_max) / r ^ 2 :=
      div_le_div_of_nonneg_right hmul (sq_nonneg r)
    calc
      2 * (Real.sqrt Δt * σ * ‖v‖) / r ^ 2 * |⟪u, η⟫|
        ≤ 2 * (Real.sqrt Δt * σ * V_max) / r ^ 2 * (r * ‖η‖) :=
          mul_le_mul hfac hcs (abs_nonneg _) (by positivity)
      _ = 2 * σ * V_max / r * Real.sqrt Δt * ‖η‖ := by field_simp
  refine ⟨hX_bd, ?_⟩
  have hYZ_bd : |Y + Z| ≤ K₂ * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) := by
    have hY : |Y| ≤ (2 * lam * σ * V_max ^ 2 / r ^ 2) * Δt * ‖η‖ := by
      dsimp [Y, c₁, c₂]
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hcs : |⟪v, η⟫| ≤ V_max * ‖η‖ :=
        (abs_real_inner_le_norm v η).trans (mul_le_mul_of_nonneg_right hv_le (norm_nonneg _))
      have hfac : 2 * (Δt * lam) * (Real.sqrt Δt * σ * ‖v‖) / r ^ 2 ≤
          2 * (Δt * lam) * (1 * σ * V_max) / r ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
        have : Real.sqrt Δt * σ * ‖v‖ ≤ 1 * σ * V_max :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_le hσ.le) hv_le
            (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left this (by positivity)
      calc
        2 * (Δt * lam) * (Real.sqrt Δt * σ * ‖v‖) / r ^ 2 * |⟪v, η⟫|
          ≤ 2 * (Δt * lam) * (1 * σ * V_max) / r ^ 2 * (V_max * ‖η‖) :=
            mul_le_mul hfac hcs (abs_nonneg _) (by positivity)
        _ = 2 * lam * σ * V_max ^ 2 / r ^ 2 * Δt * ‖η‖ := by ring
    have hZ : |Z| ≤
        ((2 * lam * r * V_max + lam ^ 2 * V_max ^ 2) / r ^ 2) * Δt +
          (σ ^ 2 * V_max ^ 2 / r ^ 2) * Δt * ‖η‖ ^ 2 := by
      dsimp [Z]
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hr)]
      have htri : |2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2| ≤
          2 * c₁ * |⟪u, v⟫| + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2 := by
        have h1 := abs_add_le (2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2) (c₂ ^ 2 * ‖η‖ ^ 2)
        have h2 := abs_add_le (2 * c₁ * ⟪u, v⟫) (c₁ ^ 2 * ‖v‖ ^ 2)
        rw [abs_of_nonneg (by positivity : 0 ≤ c₂ ^ 2 * ‖η‖ ^ 2)] at h1
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c₁),
          abs_of_nonneg (by positivity : 0 ≤ c₁ ^ 2 * ‖v‖ ^ 2)] at h2
        linarith
      have huv : |⟪u, v⟫| ≤ r * V_max :=
        (abs_real_inner_le_norm u v).trans (mul_le_mul hu_le hv_le (norm_nonneg _) hr.le)
      have h1 : 2 * c₁ * |⟪u, v⟫| ≤ 2 * lam * r * V_max * Δt := by
        have := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 2 * c₁)
        dsimp [c₁] at this; linarith
      have h2 : c₁ ^ 2 * ‖v‖ ^ 2 ≤ lam ^ 2 * V_max ^ 2 * Δt := by
        have hΔ2 : Δt ^ 2 ≤ Δt := by nlinarith
        have hv2 : ‖v‖ ^ 2 ≤ V_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        calc c₁ ^ 2 * ‖v‖ ^ 2 = Δt ^ 2 * (lam ^ 2 * ‖v‖ ^ 2) := by dsimp [c₁]; ring
          _ ≤ Δt * (lam ^ 2 * V_max ^ 2) :=
              mul_le_mul hΔ2 (mul_le_mul_of_nonneg_left hv2 (sq_nonneg lam))
                (by positivity) hΔt.le
          _ = lam ^ 2 * V_max ^ 2 * Δt := by ring
      have h3 : c₂ ^ 2 * ‖η‖ ^ 2 ≤ σ ^ 2 * V_max ^ 2 * Δt * ‖η‖ ^ 2 := by
        rw [hc₂_sq]
        have hv2 : ‖v‖ ^ 2 ≤ V_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        have : Δt * σ ^ 2 * ‖v‖ ^ 2 ≤ Δt * σ ^ 2 * V_max ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (by positivity)
        have h3' := mul_le_mul_of_nonneg_right this (sq_nonneg ‖η‖)
        linarith
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      calc
        |2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2|
          ≤ 2 * lam * r * V_max * Δt + lam ^ 2 * V_max ^ 2 * Δt +
              σ ^ 2 * V_max ^ 2 * Δt * ‖η‖ ^ 2 := by linarith
        _ = (((2 * lam * r * V_max + lam ^ 2 * V_max ^ 2) / r ^ 2) * Δt +
              (σ ^ 2 * V_max ^ 2 / r ^ 2) * Δt * ‖η‖ ^ 2) * r ^ 2 := by field_simp
    have htri := abs_add_le Y Z
    have h1_le : (1 : ℝ) ≤ 1 + ‖η‖ + ‖η‖ ^ 2 := by linarith [norm_nonneg η, sq_nonneg ‖η‖]
    have hη_le : ‖η‖ ≤ 1 + ‖η‖ + ‖η‖ ^ 2 := by linarith [sq_nonneg ‖η‖]
    have hη2_le : ‖η‖ ^ 2 ≤ 1 + ‖η‖ + ‖η‖ ^ 2 := by linarith [norm_nonneg η]
    have hA_nn : 0 ≤ ((2 * lam * r * V_max + lam ^ 2 * V_max ^ 2) / r ^ 2) * Δt := by positivity
    have hA : ((2 * lam * r * V_max + lam ^ 2 * V_max ^ 2) / r ^ 2) * Δt ≤
        ((2 * lam * r * V_max + lam ^ 2 * V_max ^ 2) / r ^ 2) * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le hA_nn
    have hB' : (2 * lam * σ * V_max ^ 2 / r ^ 2) * Δt * ‖η‖ ≤
        (2 * lam * σ * V_max ^ 2 / r ^ 2) * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have hC' : (σ ^ 2 * V_max ^ 2 / r ^ 2) * Δt * ‖η‖ ^ 2 ≤
        (σ ^ 2 * V_max ^ 2 / r ^ 2) * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hη2_le (by positivity)
    have hsum :
        ((2 * lam * r * V_max + lam ^ 2 * V_max ^ 2) / r ^ 2) * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) +
          (2 * lam * σ * V_max ^ 2 / r ^ 2) * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) +
          (σ ^ 2 * V_max ^ 2 / r ^ 2) * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) =
        K₂ * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) := by
      dsimp [K₂]; ring
    linarith
  have hdiff : b ^ 3 - X ^ 3 = (Y + Z) * (b ^ 2 + b * X + X ^ 2) := by dsimp [b]; ring
  have hX_s : |X| ≤ K₁ * Real.sqrt Δt * (1 + ‖η‖ + ‖η‖ ^ 2) :=
    hX_bd.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖η‖]) (by positivity))
  have hb_abs : |b| ≤ (K₁ + K₂) * Real.sqrt Δt * (1 + ‖η‖ + ‖η‖ ^ 2) := by
    have htri : |b| ≤ |X| + |Y + Z| := by
      simpa only [b, add_assoc] using abs_add_le X (Y + Z)
    have hYZ_s : |Y + Z| ≤ K₂ * Real.sqrt Δt * (1 + ‖η‖ + ‖η‖ ^ 2) :=
      hYZ_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔt_le_sqrt (by dsimp [K₂]; positivity)) (by positivity))
    linarith
  have hquad : |b ^ 2 + b * X + X ^ 2| ≤ K₃ * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by
    have h1 : |b ^ 2 + b * X + X ^ 2| ≤ 3 * (|b| ^ 2 + |X| ^ 2) := by
      have ha1 := abs_add_le (b ^ 2 + b * X) (X ^ 2)
      have ha2 := abs_add_le (b ^ 2) (b * X)
      rw [abs_of_nonneg (sq_nonneg X)] at ha1
      rw [abs_of_nonneg (sq_nonneg b), abs_mul] at ha2
      nlinarith [sq_nonneg (|b| - |X|), sq_abs b, sq_abs X]
    have hb2 : |b| ^ 2 ≤ (K₁ + K₂) ^ 2 * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by
      calc |b| ^ 2 ≤ ((K₁ + K₂) * Real.sqrt Δt * (1 + ‖η‖ + ‖η‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
        _ = (K₁ + K₂) ^ 2 * (Real.sqrt Δt) ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by ring
        _ = (K₁ + K₂) ^ 2 * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by rw [Real.sq_sqrt hΔt.le]
    have hX2 : |X| ^ 2 ≤ K₁ ^ 2 * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by
      calc |X| ^ 2 ≤ (K₁ * Real.sqrt Δt * (1 + ‖η‖ + ‖η‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hX_s 2
        _ = K₁ ^ 2 * (Real.sqrt Δt) ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by ring
        _ = K₁ ^ 2 * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2 := by rw [Real.sq_sqrt hΔt.le]
    dsimp [K₃]
    linarith
  have hprod : |b ^ 3 - X ^ 3| ≤ K₂ * K₃ * Δt ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3 := by
    rw [hdiff, abs_mul]
    calc
      |Y + Z| * |b ^ 2 + b * X + X ^ 2|
        ≤ (K₂ * Δt * (1 + ‖η‖ + ‖η‖ ^ 2)) * (K₃ * Δt * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 2) :=
          mul_le_mul hYZ_bd hquad (abs_nonneg _) (by dsimp [K₂]; positivity)
      _ = K₂ * K₃ * Δt ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3 := by ring
  linarith [neg_abs_le (b ^ 3 - X ^ 3)]

private lemma integral_quarticBump_XY_ge {d : ℕ} {r V_max lam σ Δt : ℝ}
    (hr : 0 < r) (hVmax : 0 < V_max) (hlam : 0 < lam) (hσ : 0 < σ) (hΔt : 0 < Δt)
    {u v : EuclideanSpace ℝ (Fin d)} (hu_le : ‖u‖ ≤ r) (hv_le : ‖v‖ ≤ V_max) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : Measure E := stdGaussian E
    let c₁ : ℝ := Δt * lam
    let c₂ : ℝ := Real.sqrt Δt * σ * ‖v‖
    let X : E → ℝ := fun η ↦ -(2 * c₂ / r ^ 2) * ⟪u, η⟫
    let Y : E → ℝ := fun η ↦ -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
    let M_2 : ℝ := ∫ z : E, ‖z‖ ^ 2 ∂γ
    (-(4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3)) * Δt ^ 2 ≤ ∫ η, X η * Y η ∂γ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  set c₁ : ℝ := Δt * lam
  set c₂ : ℝ := Real.sqrt Δt * σ * ‖v‖
  let X : E → ℝ := fun η ↦ -(2 * c₂ / r ^ 2) * ⟪u, η⟫
  let Y : E → ℝ := fun η ↦ -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
  set M_2 : ℝ := ∫ z : E, ‖z‖ ^ 2 ∂γ
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg hΔt.le hlam.le
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ.le) (norm_nonneg _)
  have hc₂_sq : c₂ ^ 2 = Δt * σ ^ 2 * ‖v‖ ^ 2 := by
    dsimp [c₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hΔt.le]
  have hc_pos : 0 ≤ 2 * c₂ / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hc₂_nn) (sq_nonneg r)
  have hcc_pos : 0 ≤ 2 * c₁ * c₂ / r ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₁_nn) hc₂_nn) (sq_nonneg r)
  have hint_XY : Integrable (fun η ↦ X η * Y η) γ := by
    refine ((integrable_norm_pow_stdGaussian d 2).const_mul
        (|2 * c₂ / r ^ 2| * |2 * c₁ * c₂ / r ^ 2| * ‖u‖ * ‖v‖)).mono'
      ((((continuous_const.inner continuous_id).const_mul _).mul
        ((continuous_const.inner continuous_id).const_mul _))).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    dsimp [X, Y]
    simp only [abs_mul, abs_neg]
    calc
      |2 * c₂ / r ^ 2| * |⟪u, η⟫| * (|2 * c₁ * c₂ / r ^ 2| * |⟪v, η⟫|)
        ≤ |2 * c₂ / r ^ 2| * (‖u‖ * ‖η‖) * (|2 * c₁ * c₂ / r ^ 2| * (‖v‖ * ‖η‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u η) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v η) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = |2 * c₂ / r ^ 2| * |2 * c₁ * c₂ / r ^ 2| * ‖u‖ * ‖v‖ * ‖η‖ ^ 2 := by ring
  have hpt_xy (η : E) :
      -(4 * lam * σ ^ 2 * V_max ^ 3 / r ^ 3) * Δt ^ 2 * ‖η‖ ^ 2 ≤ X η * Y η := by
    have habs : |X η * Y η| ≤ (4 * lam * σ ^ 2 * V_max ^ 3 / r ^ 3) * Δt ^ 2 * ‖η‖ ^ 2 := by
      dsimp [X, Y]
      simp only [abs_mul, abs_neg]
      rw [abs_of_nonneg hc_pos, abs_of_nonneg hcc_pos]
      have h1 : |⟪u, η⟫| ≤ r * ‖η‖ :=
        (abs_real_inner_le_norm u η).trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _))
      have h2 : |⟪v, η⟫| ≤ V_max * ‖η‖ :=
        (abs_real_inner_le_norm v η).trans (mul_le_mul_of_nonneg_right hv_le (norm_nonneg _))
      have hprod : (2 * c₂ / r ^ 2) * |⟪u, η⟫| * ((2 * c₁ * c₂ / r ^ 2) * |⟪v, η⟫|) ≤
          (2 * c₂ / r ^ 2) * (r * ‖η‖) * ((2 * c₁ * c₂ / r ^ 2) * (V_max * ‖η‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hc_pos)
          (mul_le_mul_of_nonneg_left h2 hcc_pos)
          (mul_nonneg hcc_pos (abs_nonneg _))
          (mul_nonneg hc_pos (mul_nonneg hr.le (norm_nonneg _)))
      have hv2 : ‖v‖ ^ 2 ≤ V_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      have hrew : (2 * c₂ / r ^ 2) * (r * ‖η‖) * ((2 * c₁ * c₂ / r ^ 2) * (V_max * ‖η‖)) =
          4 * c₁ * c₂ ^ 2 * V_max / r ^ 3 * ‖η‖ ^ 2 := by field_simp; ring
      have hstep1 : 4 * c₁ * c₂ ^ 2 * V_max / r ^ 3 * ‖η‖ ^ 2 =
          4 * lam * σ ^ 2 * ‖v‖ ^ 2 * V_max / r ^ 3 * Δt ^ 2 * ‖η‖ ^ 2 := by
        rw [hc₂_sq]; dsimp [c₁]; ring
      have hstep2 : 4 * lam * σ ^ 2 * ‖v‖ ^ 2 * V_max / r ^ 3 ≤
          4 * lam * σ ^ 2 * V_max ^ 2 * V_max / r ^ 3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv2 (mul_nonneg (mul_nonneg (by norm_num) hlam.le)
              (sq_nonneg σ))) hVmax.le) (pow_nonneg hr.le 3)
      have hstep3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hstep2 (sq_nonneg Δt)) (sq_nonneg ‖η‖)
      have hstep4 : 4 * lam * σ ^ 2 * V_max ^ 2 * V_max / r ^ 3 * Δt ^ 2 * ‖η‖ ^ 2 =
          4 * lam * σ ^ 2 * V_max ^ 3 / r ^ 3 * Δt ^ 2 * ‖η‖ ^ 2 := by ring
      linarith
    linarith [neg_abs_le (X η * Y η)]
  have hres := integral_mono ((integrable_norm_pow_stdGaussian d 2).const_mul _) hint_XY hpt_xy
  rw [integral_const_mul] at hres
  have hM2_eq : -(4 * lam * σ ^ 2 * V_max ^ 3 / r ^ 3) * Δt ^ 2 * M_2 =
      -(4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3) * Δt ^ 2 := by ring
  dsimp [M_2] at hM2_eq
  linarith

private lemma integral_quarticBump_lower_poly_eval {d : ℕ} {r c₁ c₂ a rem : ℝ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : Measure E := stdGaussian E
    let X : E → ℝ := fun η ↦ -(2 * c₂ / r ^ 2) * ⟪u, η⟫
    let Y : E → ℝ := fun η ↦ -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
    let Z : E → ℝ := fun η ↦ -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2) / r ^ 2
    let b : E → ℝ := fun η ↦ X η + Y η + Z η
    let L : E → ℝ := fun η ↦
      a ^ 4 + 4 * a ^ 3 * b η + 6 * a ^ 2 * (X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η) +
        4 * a * (X η ^ 3 - rem * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3)
    Integrable L γ ∧
      ∫ η, L η ∂γ =
        a ^ 4 + 4 * a ^ 3 * (-(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * (d : ℝ)) / r ^ 2) +
          6 * a ^ 2 * (4 * c₂ ^ 2 * ‖u‖ ^ 2 / r ^ 4 + 2 * ∫ η, X η * Y η ∂γ) -
          4 * a * (rem * ∫ z : E, (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ∂γ) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let X : E → ℝ := fun η ↦ -(2 * c₂ / r ^ 2) * ⟪u, η⟫
  let Y : E → ℝ := fun η ↦ -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
  let Z : E → ℝ := fun η ↦ -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2) / r ^ 2
  let b : E → ℝ := fun η ↦ X η + Y η + Z η
  let L : E → ℝ := fun η ↦
    a ^ 4 + 4 * a ^ 3 * b η + 6 * a ^ 2 * (X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η) +
      4 * a * (X η ^ 3 - rem * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3)
  have hM6_int : Integrable (fun z : E ↦ (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3) γ :=
    integrable_poly_cube_stdGaussian d
  have hX_abs (η : E) : |X η| ≤ |2 * c₂ / r ^ 2| * ‖u‖ * ‖η‖ := by
    dsimp [X]
    simp only [abs_mul, abs_neg]
    calc |2 * c₂ / r ^ 2| * |⟪u, η⟫| ≤ |2 * c₂ / r ^ 2| * (‖u‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u η) (abs_nonneg _)
      _ = |2 * c₂ / r ^ 2| * ‖u‖ * ‖η‖ := by ring
  have hint_X : Integrable X γ := by
    refine ((integrable_norm_pow_stdGaussian d 1).const_mul (|2 * c₂ / r ^ 2| * ‖u‖)).mono'
      ((continuous_const.inner continuous_id).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun η ↦ by simpa only [Real.norm_eq_abs, pow_one] using hX_abs η)
  have hint_Y : Integrable Y γ := by
    refine ((integrable_norm_pow_stdGaussian d 1).const_mul (|2 * c₁ * c₂ / r ^ 2| * ‖v‖)).mono'
      ((continuous_const.inner continuous_id).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    dsimp [Y]
    simp only [abs_mul, abs_neg, pow_one]
    calc |2 * c₁ * c₂ / r ^ 2| * |⟪v, η⟫| ≤ |2 * c₁ * c₂ / r ^ 2| * (‖v‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v η) (abs_nonneg _)
      _ = |2 * c₁ * c₂ / r ^ 2| * ‖v‖ * ‖η‖ := by ring
  have hint_Z : Integrable Z γ := by
    have hrew : Z = fun η ↦
        (-(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2) / r ^ 2) + (-(c₂ ^ 2 / r ^ 2)) * ‖η‖ ^ 2 := by
      funext η; dsimp [Z]; ring
    rw [hrew]
    exact (integrable_const _).add ((integrable_norm_pow_stdGaussian d 2).const_mul _)
  have hint_b : Integrable b γ := (hint_X.add hint_Y).add hint_Z
  have hint_X2 : Integrable (fun η ↦ X η ^ 2) γ := by
    refine ((integrable_norm_pow_stdGaussian d 2).const_mul ((|2 * c₂ / r ^ 2| * ‖u‖) ^ 2)).mono'
      (((continuous_const.inner continuous_id).const_mul _).pow 2).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |X η| ^ 2 ≤ (|2 * c₂ / r ^ 2| * ‖u‖ * ‖η‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hX_abs η) 2
      _ = (|2 * c₂ / r ^ 2| * ‖u‖) ^ 2 * ‖η‖ ^ 2 := by ring
  have hint_XY : Integrable (fun η ↦ X η * Y η) γ := by
    refine ((integrable_norm_pow_stdGaussian d 2).const_mul
        (|2 * c₂ / r ^ 2| * |2 * c₁ * c₂ / r ^ 2| * ‖u‖ * ‖v‖)).mono'
      ((((continuous_const.inner continuous_id).const_mul _).mul
        ((continuous_const.inner continuous_id).const_mul _))).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    dsimp [X, Y]
    simp only [abs_mul, abs_neg]
    calc
      |2 * c₂ / r ^ 2| * |⟪u, η⟫| * (|2 * c₁ * c₂ / r ^ 2| * |⟪v, η⟫|)
        ≤ |2 * c₂ / r ^ 2| * (‖u‖ * ‖η‖) * (|2 * c₁ * c₂ / r ^ 2| * (‖v‖ * ‖η‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u η) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v η) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = |2 * c₂ / r ^ 2| * |2 * c₁ * c₂ / r ^ 2| * ‖u‖ * ‖v‖ * ‖η‖ ^ 2 := by ring
  have hint_XZ : Integrable (fun η ↦ X η * Z η) γ := by
    have hrew : (fun η ↦ X η * Z η) = fun η ↦
        (-(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2) / r ^ 2) * X η +
          (2 * c₂ ^ 3 / r ^ 4) * (⟪u, η⟫ * ‖η‖ ^ 2) := by
      funext η; dsimp [X, Z]; ring
    rw [hrew]
    have hint_u3 : Integrable (fun η : E ↦ ⟪u, η⟫ * ‖η‖ ^ 2) γ := by
      refine ((integrable_norm_pow_stdGaussian d 3).const_mul ‖u‖).mono'
        ((continuous_const.inner continuous_id).mul (continuous_norm.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖η‖)]
      calc |⟪u, η⟫| * ‖η‖ ^ 2 ≤ (‖u‖ * ‖η‖) * ‖η‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u η) (sq_nonneg _)
        _ = ‖u‖ * ‖η‖ ^ 3 := by ring
    exact (hint_X.const_mul _).add (hint_u3.const_mul _)
  have hint_X3 : Integrable (fun η ↦ X η ^ 3) γ := by
    refine ((integrable_norm_pow_stdGaussian d 3).const_mul ((|2 * c₂ / r ^ 2| * ‖u‖) ^ 3)).mono'
      (((continuous_const.inner continuous_id).const_mul _).pow 3).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    calc |X η| ^ 3 ≤ (|2 * c₂ / r ^ 2| * ‖u‖ * ‖η‖) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (hX_abs η) 3
      _ = (|2 * c₂ / r ^ 2| * ‖u‖) ^ 3 * ‖η‖ ^ 3 := by ring
  have h2XY : Integrable (fun η ↦ 2 * X η * Y η) γ :=
    (hint_XY.const_mul 2).congr (ae_of_all _ fun _ ↦ by ring)
  have h2XZ : Integrable (fun η ↦ 2 * X η * Z η) γ :=
    (hint_XZ.const_mul 2).congr (ae_of_all _ fun _ ↦ by ring)
  have hint_A : Integrable (fun η ↦ a ^ 4 + 4 * a ^ 3 * b η) γ :=
    (integrable_const _).add (hint_b.const_mul _)
  have hint_B : Integrable (fun η ↦ 6 * a ^ 2 * (X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η)) γ :=
    ((hint_X2.add h2XY).add h2XZ).const_mul _
  have hint_C : Integrable (fun η ↦ 4 * a * (X η ^ 3 - rem * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3)) γ :=
    (hint_X3.sub (hM6_int.const_mul _)).const_mul _
  refine ⟨(hint_A.add hint_B).add hint_C, ?_⟩
  have hX_zero : ∫ η, X η ∂γ = 0 :=
    integral_odd_stdGaussian fun η ↦ by dsimp [X]; simp only [inner_neg_right, mul_neg]
  have hY_zero : ∫ η, Y η ∂γ = 0 :=
    integral_odd_stdGaussian fun η ↦ by dsimp [Y]; simp only [inner_neg_right, mul_neg]
  have hXZ_zero : ∫ η, X η * Z η ∂γ = 0 :=
    integral_odd_stdGaussian fun η ↦ by
      dsimp [X, Z]; simp only [inner_neg_right, norm_neg, mul_neg, neg_mul]
  have hX3_zero : ∫ η, X η ^ 3 ∂γ = 0 :=
    integral_odd_stdGaussian fun η ↦ by dsimp [X]; simp only [inner_neg_right]; ring
  have hZ_val : ∫ η, Z η ∂γ =
      -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * (d : ℝ)) / r ^ 2 := by
    have hrew : Z = fun η ↦
        (-(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2) / r ^ 2) + (-(c₂ ^ 2 / r ^ 2)) * ‖η‖ ^ 2 := by
      funext η; dsimp [Z]; ring
    rw [hrew, integral_add (integrable_const _) ((integrable_norm_pow_stdGaussian d 2).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_norm_sq_stdGaussian d]
    ring
  have hb_val : ∫ η, b η ∂γ =
      -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * (d : ℝ)) / r ^ 2 := by
    dsimp [b]
    have hXY_int : Integrable (fun η ↦ X η + Y η) γ := hint_X.add hint_Y
    rw [integral_add hXY_int hint_Z, integral_add hint_X hint_Y,
      hX_zero, hY_zero, zero_add, zero_add, hZ_val]
  have hX2_val : ∫ η, X η ^ 2 ∂γ = 4 * c₂ ^ 2 * ‖u‖ ^ 2 / r ^ 4 := by
    have hrew : (fun η ↦ X η ^ 2) = fun η ↦ (4 * c₂ ^ 2 / r ^ 4) * ⟪u, η⟫ ^ 2 := by
      funext η; dsimp [X]; ring
    rw [hrew, integral_const_mul, integral_inner_sq_stdGaussian u]
    ring
  have hAB : Integrable (fun η ↦ a ^ 4 + 4 * a ^ 3 * b η +
      6 * a ^ 2 * (X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η)) γ := hint_A.add hint_B
  have hX2XY : Integrable (fun η ↦ X η ^ 2 + 2 * X η * Y η) γ := hint_X2.add h2XY
  rw [integral_add hAB hint_C, integral_add hint_A hint_B,
    integral_add (integrable_const _) (hint_b.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hb_val,
    integral_const_mul, integral_add hX2XY h2XZ, integral_add hint_X2 h2XY,
    hX2_val,
    show (∫ η, 2 * X η * Y η ∂γ) = 2 * ∫ η, X η * Y η ∂γ by
      rw [← integral_const_mul]; congr 1; funext η; ring,
    show (∫ η, 2 * X η * Z η ∂γ) = 0 by
      have : (fun η ↦ 2 * X η * Z η) = fun η ↦ 2 * (X η * Z η) := funext fun _ ↦ by ring
      rw [this, integral_const_mul, hXZ_zero, mul_zero],
    add_zero, integral_const_mul, integral_sub hint_X3 (hM6_int.const_mul _),
    hX3_zero, zero_sub, integral_const_mul]
  ring

private lemma integral_quarticBump_pointwise_inside {d : ℕ} {r B lam σ Δt : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hlam : 0 < lam) (hσ : 0 < σ)
    (hΔt : 0 < Δt) (hΔt1 : Δt ≤ 1)
    {xStar m x : EuclideanSpace ℝ (Fin d)} (hm : ‖m - xStar‖ ≤ B) (hxr : ‖x - xStar‖ ≤ r) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : Measure E := stdGaussian E
    let V_max : ℝ := B + r
    let M_2 : ℝ := ∫ z : E, ‖z‖ ^ 2 ∂γ
    let M_6 : ℝ := ∫ z : E, (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ∂γ
    let q₁ : ℝ := 2 * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
    let q₂ : ℝ := ((d : ℝ) + 1) * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
    let q₃ : ℝ := 2 * lam ^ 2 / σ ^ 2
    let q : ℝ := max (max q₁ q₂) q₃ + 1
    let K₁ : ℝ := 2 * σ * V_max / r
    let K₂ : ℝ := (2 * lam * r * V_max + lam ^ 2 * V_max ^ 2 +
      2 * lam * σ * V_max ^ 2 + σ ^ 2 * V_max ^ 2) / r ^ 2
    let K₃ : ℝ := 3 * ((K₁ + K₂) ^ 2 + K₁ ^ 2)
    let C_rem : ℝ := 4 * lam ^ 2 * V_max ^ 2 / r ^ 2 +
      48 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 + 4 * K₂ * K₃ * M_6
    (1 - q * Δt) * quarticBump xStar r x - C_rem * Δt ^ 2 ≤
      ∫ η, quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) ∂γ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  set V_max : ℝ := B + r
  have hVmax : 0 < V_max := by linarith
  set M_2 : ℝ := ∫ z : E, ‖z‖ ^ 2 ∂γ
  set M_6 : ℝ := ∫ z : E, (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ∂γ
  have hM2_nn : 0 ≤ M_2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hM6_nn : 0 ≤ M_6 := integral_nonneg fun _ ↦ by positivity
  set q₁ : ℝ := 2 * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
  set q₂ : ℝ := ((d : ℝ) + 1) * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
  set q₃ : ℝ := 2 * lam ^ 2 / σ ^ 2
  set q : ℝ := max (max q₁ q₂) q₃ + 1
  set K₁ : ℝ := 2 * σ * V_max / r
  set K₂ : ℝ := (2 * lam * r * V_max + lam ^ 2 * V_max ^ 2 +
    2 * lam * σ * V_max ^ 2 + σ ^ 2 * V_max ^ 2) / r ^ 2
  set K₃ : ℝ := 3 * ((K₁ + K₂) ^ 2 + K₁ ^ 2)
  set C_rem : ℝ := 4 * lam ^ 2 * V_max ^ 2 / r ^ 2 +
    48 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 + 4 * K₂ * K₃ * M_6
  set u : E := x - xStar
  set e : E := m - xStar
  set v : E := e - u
  have hu_le : ‖u‖ ≤ r := hxr
  have hv_le : ‖v‖ ≤ V_max := (norm_sub_le e u).trans (add_le_add hm hu_le)
  set a : ℝ := 1 - ‖u‖ ^ 2 / r ^ 2
  have ha_nn : 0 ≤ a := by
    dsimp [a]
    have : ‖u‖ ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) hu_le 2)
    linarith
  have ha_le1 : a ≤ 1 := by
    dsimp [a]; linarith [div_nonneg (sq_nonneg ‖u‖) (sq_nonneg r)]
  have hqb_eq : quarticBump xStar r x = a ^ 4 := by
    rw [quarticBump_def, max_eq_right ha_nn]
  set c₁ : ℝ := Δt * lam
  set c₂ : ℝ := Real.sqrt Δt * σ * ‖v‖
  have hc₂_sq : c₂ ^ 2 = Δt * σ ^ 2 * ‖v‖ ^ 2 := by
    dsimp [c₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hΔt.le]
  let X : E → ℝ := fun η ↦ -(2 * c₂ / r ^ 2) * ⟪u, η⟫
  let Y : E → ℝ := fun η ↦ -(2 * c₁ * c₂ / r ^ 2) * ⟪v, η⟫
  let Z : E → ℝ := fun η ↦ -(2 * c₁ * ⟪u, v⟫ + c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖η‖ ^ 2) / r ^ 2
  let b : E → ℝ := fun η ↦ X η + Y η + Z η
  have hstep_bump (η : E) :
      quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) = (max 0 (a + b η)) ^ 4 := by
    rw [quarticBump_def]
    congr 2
    have hdiff : meanFieldStepMap Δt lam σ m (x, η) - xStar = u + (c₁ • v + c₂ • η) := by
      dsimp [u, c₁, c₂]
      rw [meanFieldStepMap_def, show m - x = v by simp [v, e, u]]
      abel
    rw [hdiff]
    have hnorm_sq : ‖u + (c₁ • v + c₂ • η)‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * c₁ * ⟪u, v⟫ + 2 * c₂ * ⟪u, η⟫ +
          c₁ ^ 2 * ‖v‖ ^ 2 + 2 * c₁ * c₂ * ⟪v, η⟫ + c₂ ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      simp only [conj_trivial]
      ring
    rw [hnorm_sq]
    dsimp [a, b, X, Y, Z]
    ring
  have htail (η : E) := quarticBump_cubic_tail_bound hr hVmax hlam hσ hΔt hΔt1 hu_le hv_le η
  have hb3_ge (η : E) : X η ^ 3 - K₂ * K₃ * Δt ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3 ≤ b η ^ 3 :=
    (htail η).2
  have hb2_ge (η : E) : X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η ≤ b η ^ 2 := by
    have : b η ^ 2 = X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η + (Y η + Z η) ^ 2 := by
      dsimp [b]; ring
    linarith [sq_nonneg (Y η + Z η)]
  let L : E → ℝ := fun η ↦
    a ^ 4 + 4 * a ^ 3 * b η + 6 * a ^ 2 * (X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η) +
      4 * a * (X η ^ 3 - K₂ * K₃ * Δt ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3)
  have hL_le (η : E) : L η ≤ quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) := by
    rw [hstep_bump η]
    have h1 := max_zero_pow_four_ge ha_nn (b η)
    have h2 : 6 * a ^ 2 * (X η ^ 2 + 2 * X η * Y η + 2 * X η * Z η) ≤ 6 * a ^ 2 * b η ^ 2 :=
      mul_le_mul_of_nonneg_left (hb2_ge η) (by positivity)
    have h3 : 4 * a * (X η ^ 3 - K₂ * K₃ * Δt ^ 2 * (1 + ‖η‖ + ‖η‖ ^ 2) ^ 3) ≤ 4 * a * b η ^ 3 :=
      mul_le_mul_of_nonneg_left (hb3_ge η) (by positivity)
    dsimp [L]
    linarith
  obtain ⟨hint_L, hL_eval⟩ :=
    integral_quarticBump_lower_poly_eval (r := r) (c₁ := c₁) (c₂ := c₂) (a := a)
      (rem := K₂ * K₃ * Δt ^ 2) u v
  have hint_rhs :
      Integrable (fun η ↦ quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η))) γ := by
    refine (integrable_const (1 : ℝ)).mono'
      (((continuous_quarticBump xStar r).comp (continuous_meanFieldStepMap Δt lam σ m)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticBump_nonneg xStar r _)]
    exact quarticBump_le_one xStar r _
  have hmono := integral_mono hint_L hint_rhs hL_le
  have hXY_bd : -(4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3) * Δt ^ 2 ≤ ∫ η, X η * Y η ∂γ :=
    integral_quarticBump_XY_ge hr hVmax hlam hσ hΔt hu_le hv_le
  have hrem1 : -(4 * lam ^ 2 * V_max ^ 2 / r ^ 2) * Δt ^ 2 ≤
      -(4 * a ^ 3 * (c₁ ^ 2 * ‖v‖ ^ 2 / r ^ 2)) := by
    have ha3 : a ^ 3 ≤ 1 := by
      calc a ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ ha_nn ha_le1 3
        _ = 1 := one_pow 3
    have hv2 : ‖v‖ ^ 2 ≤ V_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    have hbd : a ^ 3 * (c₁ ^ 2 * ‖v‖ ^ 2 / r ^ 2) ≤ 1 * (Δt ^ 2 * lam ^ 2 * V_max ^ 2 / r ^ 2) :=
      mul_le_mul ha3 (div_le_div_of_nonneg_right
        (by dsimp [c₁]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left hv2 (by positivity))
        (sq_nonneg r)) (by positivity) zero_le_one
    have he : 4 * (1 * (Δt ^ 2 * lam ^ 2 * V_max ^ 2 / r ^ 2)) =
        (4 * lam ^ 2 * V_max ^ 2 / r ^ 2) * Δt ^ 2 := by ring
    linarith only [hbd, he]
  have hrem2 : -(48 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3) * Δt ^ 2 ≤
      12 * a ^ 2 * ∫ η, X η * Y η ∂γ := by
    have ha2 : a ^ 2 ≤ 1 := by
      calc a ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ ha_nn ha_le1 2
        _ = 1 := one_pow 2
    have h1 : 12 * a ^ 2 * (-(4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3) * Δt ^ 2) ≤
        12 * a ^ 2 * ∫ η, X η * Y η ∂γ :=
      mul_le_mul_of_nonneg_left hXY_bd (by positivity)
    have hnn : 0 ≤ 4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 * Δt ^ 2 := by positivity
    have h2 : a ^ 2 * (4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 * Δt ^ 2) ≤
        1 * (4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 * Δt ^ 2) :=
      mul_le_mul_of_nonneg_right ha2 hnn
    have he1 : 12 * a ^ 2 * (-(4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3) * Δt ^ 2) =
        -(12 * (a ^ 2 * (4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 * Δt ^ 2))) := by ring
    have he2 : 12 * (1 * (4 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 * Δt ^ 2)) =
        (48 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3) * Δt ^ 2 := by ring
    linarith only [h1, h2, he1, he2]
  have hrem3 : -(4 * K₂ * K₃ * M_6) * Δt ^ 2 ≤ -(4 * a * (K₂ * K₃ * Δt ^ 2 * M_6)) := by
    have hnn : 0 ≤ 4 * K₂ * K₃ * Δt ^ 2 * M_6 := by dsimp [K₂, K₃]; positivity
    have h2 : a * (4 * K₂ * K₃ * Δt ^ 2 * M_6) ≤ 1 * (4 * K₂ * K₃ * Δt ^ 2 * M_6) :=
      mul_le_mul_of_nonneg_right ha_le1 hnn
    linarith
  set S_lin : ℝ := -(8 * lam / r ^ 2) * a ^ 3 * ⟪u, v⟫ -
    (4 * σ ^ 2 * (d : ℝ) / r ^ 2) * a ^ 3 * ‖v‖ ^ 2 +
    (24 * σ ^ 2 / r ^ 4) * a ^ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 2
  have hSlin_ge : -q * a ^ 4 ≤ S_lin :=
    quarticBump_drift_diffusion_ge hr hVmax hlam hσ hu_le hv_le
  have hL_rewrite :
      ∫ η, L η ∂γ =
        a ^ 4 + Δt * S_lin - 4 * a ^ 3 * (c₁ ^ 2 * ‖v‖ ^ 2 / r ^ 2) +
          12 * a ^ 2 * (∫ η, X η * Y η ∂γ) - 4 * a * (K₂ * K₃ * Δt ^ 2 * M_6) := by
    rw [hL_eval, hc₂_sq]
    dsimp [S_lin, c₁, M_6]
    ring
  have hSlin_mul : -(q * Δt) * a ^ 4 ≤ Δt * S_lin := by
    have := mul_le_mul_of_nonneg_left hSlin_ge hΔt.le
    linarith
  rw [hqb_eq]
  dsimp [C_rem]
  linarith [hmono, hL_rewrite, hSlin_mul, hrem1, hrem2, hrem3]

/-- Discrete-time one-step lower bound on the quartic bump integral: for any `r > 0`, `B ≥ 0`,
`lam > 0`, `σ > 0`, there exist `q > 0` and `C_rem ≥ 0` (independent of `Δt` and `ρ`) such that
for all `0 < Δt ≤ 1`, any probability measure `ρ`, and any `m` with `‖m - xStar‖ ≤ B`,
`(1 - q Δt) ∫ quarticBump ∂ρ - C_rem Δt^2 ≤ ∫ quarticBump ∂ρ'`. -/
theorem integral_quarticBump_step_ge (d : ℕ) {r B lam σ : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hlam : 0 < lam) (hσ : 0 < σ) :
    ∃ q > 0, ∃ C_rem ≥ 0,
      ∀ {xStar m : EuclideanSpace ℝ (Fin d)}
        {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ],
        ‖m - xStar‖ ≤ B → ∀ ⦃Δt : ℝ⦄, 0 < Δt → Δt ≤ 1 →
          let ρ' := (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
            (meanFieldStepMap Δt lam σ m)
          (1 - q * Δt) * (∫ x, quarticBump xStar r x ∂ρ) - C_rem * Δt ^ 2 ≤
            ∫ x, quarticBump xStar r x ∂ρ' := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  set V_max : ℝ := B + r
  have hVmax : 0 < V_max := by linarith
  set M_2 : ℝ := ∫ z : E, ‖z‖ ^ 2 ∂γ
  set M_6 : ℝ := ∫ z : E, (1 + ‖z‖ + ‖z‖ ^ 2) ^ 3 ∂γ
  have hM2_nn : 0 ≤ M_2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hM6_nn : 0 ≤ M_6 := integral_nonneg fun _ ↦ by positivity
  set q₁ : ℝ := 2 * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
  set q₂ : ℝ := ((d : ℝ) + 1) * (8 * lam * V_max / r + 4 * σ ^ 2 * (d : ℝ) * V_max ^ 2 / r ^ 2)
  set q₃ : ℝ := 2 * lam ^ 2 / σ ^ 2
  set q : ℝ := max (max q₁ q₂) q₃ + 1
  have hq_pos : 0 < q := by
    have hq3_pos : 0 < q₃ := by dsimp [q₃]; positivity
    have : q₃ ≤ max (max q₁ q₂) q₃ := le_max_right _ _
    linarith
  set K₁ : ℝ := 2 * σ * V_max / r
  set K₂ : ℝ := (2 * lam * r * V_max + lam ^ 2 * V_max ^ 2 +
    2 * lam * σ * V_max ^ 2 + σ ^ 2 * V_max ^ 2) / r ^ 2
  set K₃ : ℝ := 3 * ((K₁ + K₂) ^ 2 + K₁ ^ 2)
  set C_rem : ℝ := 4 * lam ^ 2 * V_max ^ 2 / r ^ 2 +
    48 * lam * σ ^ 2 * V_max ^ 3 * M_2 / r ^ 3 + 4 * K₂ * K₃ * M_6
  have hCrem_nn : 0 ≤ C_rem := by dsimp [C_rem, K₁, K₂, K₃]; positivity
  refine ⟨q, hq_pos, C_rem, hCrem_nn, fun {xStar m ρ} _ hm Δt hΔt hΔt1 ↦ ?_⟩
  dsimp only
  set ρ' := (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (meanFieldStepMap Δt lam σ m)
  have hm_meas : Measurable (meanFieldStepMap Δt lam σ m) :=
    (continuous_meanFieldStepMap Δt lam σ m).measurable
  have hbump_int (μ : Measure E) [IsProbabilityMeasure μ] : Integrable (quarticBump xStar r) μ := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_quarticBump xStar r).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticBump_nonneg xStar r x)]
    exact quarticBump_le_one xStar r x
  have hprod_int :
      Integrable (fun p : E × E ↦ quarticBump xStar r (meanFieldStepMap Δt lam σ m p))
        (ρ.prod γ) := by
    refine (integrable_const (1 : ℝ)).mono'
      ((continuous_quarticBump xStar r).comp
        (continuous_meanFieldStepMap Δt lam σ m)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticBump_nonneg xStar r _)]
    exact quarticBump_le_one xStar r _
  have hmap_eq :
      ∫ x, quarticBump xStar r x ∂ρ' =
        ∫ x, (∫ η, quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) ∂γ) ∂ρ := by
    rw [integral_map hm_meas.aemeasurable (continuous_quarticBump xStar r).aestronglyMeasurable,
      integral_prod _ hprod_int]
  rw [hmap_eq]
  have hpt (x : E) :
      (1 - q * Δt) * quarticBump xStar r x - C_rem * Δt ^ 2 ≤
        ∫ η, quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) ∂γ := by
    by_cases hxr : ‖x - xStar‖ ≤ r
    · exact integral_quarticBump_pointwise_inside hr hB hlam hσ hΔt hΔt1 hm hxr
    · have h0 : quarticBump xStar r x = 0 :=
        quarticBump_eq_zero_of_le xStar hr (le_of_not_ge hxr)
      rw [h0, mul_zero, zero_sub]
      have hnn : 0 ≤ ∫ η, quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) ∂γ :=
        integral_nonneg fun η ↦ quarticBump_nonneg xStar r _
      have hrem_nn : 0 ≤ C_rem * Δt ^ 2 := by positivity
      linarith
  have hint_lhs : Integrable (fun x ↦ (1 - q * Δt) * quarticBump xStar r x - C_rem * Δt ^ 2) ρ :=
    ((hbump_int ρ).const_mul _).sub (integrable_const _)
  have hint_rhs :
      Integrable (fun x ↦ ∫ η, quarticBump xStar r (meanFieldStepMap Δt lam σ m (x, η)) ∂γ) ρ :=
    hprod_int.integral_prod_left
  have hfinal := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub ((hbump_int ρ).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hfinal
  exact hfinal

end PaperLib.ConsensusBased
