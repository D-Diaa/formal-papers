module

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidalOperator.Defs

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Tail-to-Core Ratio Decay for Sigmoidal Activation Kernels

Asymptotic ratio and tail-to-core supremum/infimum bounds for Costarelli–Spigler sigmoidal
activation kernels `φ_σ`, together with concrete exponential-decay verifications for the logistic
sigmoid `Real.sigmoid`, the normalized hyperbolic tangent `x ↦ (Real.tanh x + 1) / 2`, and the
unshifted hyperbolic tangent `Real.tanh`.

## Main results

* Asymptotic scalar and power kernel ratios:
  `PaperLib.NumericalAnalysis.sigmoidalKernel_sigmoid_ratio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_halfTanhAddOne_ratio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_tanh_ratio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_sigmoid_pow_ratio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_halfTanhAddOne_pow_ratio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_tanh_pow_ratio_tendsto_zero`.
* Univariate tail-to-core supremum/infimum bounds and exact evaluation:
  `PaperLib.NumericalAnalysis.sSup_sigmoidalKernel_ratio_le`,
  `PaperLib.NumericalAnalysis.sSup_sigmoidalKernel_ratio_left_le`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_ratio_nonneg`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_tailRatio_eq_of_le_half`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_sigmoid_tailRatio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_halfTanhAddOne_tailRatio_tendsto_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_tanh_tailRatio_tendsto_zero`.

## References

* D. Costarelli and R. Spigler, *Approximation results for neural network operators activated by
  sigmoidal functions*, Neural Networks **44** (2013), 101–106, DOI
  `10.1016/j.neunet.2013.03.015`.
* D. Costarelli and R. Spigler, *Multivariate neural network operators with sigmoidal activation
  functions*, Neural Networks **48** (2013), 72–77, DOI `10.1016/j.neunet.2013.07.009`.
* D. Costarelli and R. Spigler, *Convergence of a family of neural network operators of the
  Kantorovich type*, Journal of Approximation Theory **185** (2014), 80–90, DOI
  `10.1016/j.jat.2014.06.004`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PaperLib.NumericalAnalysis

section RatioDecay

private lemma sigmoidalKernel_sigmoid_eq (x : ℝ) :
    sigmoidalKernel Real.sigmoid x =
      (Real.exp 1 - Real.exp (-1)) * Real.exp (-x) /
        (2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1)))) := by
  rw [sigmoidalKernel_apply, Real.sigmoid_def, Real.sigmoid_def]
  have h1 : 0 < 1 + Real.exp (-(x + 1)) := by positivity
  have h2 : 0 < 1 + Real.exp (-(x - 1)) := by positivity
  have he1 : Real.exp (-(x - 1)) = Real.exp 1 * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(x + 1)) = Real.exp (-1) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp [h1.ne', h2.ne']
  rw [he1, he2]
  ring

private lemma sigmoidalKernel_sigmoid_ratio_eq (y z : ℝ) :
    sigmoidalKernel Real.sigmoid y / sigmoidalKernel Real.sigmoid z =
      Real.exp (z - y) *
        (((1 + Real.exp (-(z + 1))) * (1 + Real.exp (-(z - 1)))) /
          ((1 + Real.exp (-(y + 1))) * (1 + Real.exp (-(y - 1))))) := by
  rw [sigmoidalKernel_sigmoid_eq y, sigmoidalKernel_sigmoid_eq z]
  have hc : 0 < Real.exp 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hy1 : 0 < 1 + Real.exp (-(y + 1)) := by positivity
  have hy2 : 0 < 1 + Real.exp (-(y - 1)) := by positivity
  have hz1 : 0 < 1 + Real.exp (-(z + 1)) := by positivity
  have hz2 : 0 < 1 + Real.exp (-(z - 1)) := by positivity
  have hexp : Real.exp (-y) / Real.exp (-z) = Real.exp (z - y) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    ((Real.exp 1 - Real.exp (-1)) * Real.exp (-y) /
          (2 * (1 + Real.exp (-(y + 1))) * (1 + Real.exp (-(y - 1))))) /
        ((Real.exp 1 - Real.exp (-1)) * Real.exp (-z) /
          (2 * (1 + Real.exp (-(z + 1))) * (1 + Real.exp (-(z - 1)))))
        = (Real.exp (-y) / Real.exp (-z)) *
            (((1 + Real.exp (-(z + 1))) * (1 + Real.exp (-(z - 1)))) /
              ((1 + Real.exp (-(y + 1))) * (1 + Real.exp (-(y - 1))))) := by
          field_simp [hc.ne', hy1.ne', hy2.ne', hz1.ne', hz2.ne']
    _ = Real.exp (z - y) *
          (((1 + Real.exp (-(z + 1))) * (1 + Real.exp (-(z - 1)))) /
            ((1 + Real.exp (-(y + 1))) * (1 + Real.exp (-(y - 1))))) := by
          rw [hexp]

/-- Kernel ratio `φ_σ(c₁ * n) / φ_σ(c₂ * n) → 0` as `n → ∞` for `σ = Real.sigmoid` whenever
`0 < c₂ < c₁`. -/
theorem sigmoidalKernel_sigmoid_ratio_tendsto_zero {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (fun n : ℕ ↦ sigmoidalKernel Real.sigmoid ((n : ℝ) * c₁) /
        sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂))
      atTop (𝓝 0) := by
  have heq (n : ℕ) :
      sigmoidalKernel Real.sigmoid ((n : ℝ) * c₁) / sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂) =
        Real.exp ((n : ℝ) * (c₂ - c₁)) *
          (((1 + Real.exp (-((n : ℝ) * c₂ + 1))) * (1 + Real.exp (-((n : ℝ) * c₂ - 1)))) /
            ((1 + Real.exp (-((n : ℝ) * c₁ + 1))) * (1 + Real.exp (-((n : ℝ) * c₁ - 1))))) := by
    rw [sigmoidalKernel_sigmoid_ratio_eq]
    congr 2
    ring
  simp_rw [heq]
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hsub : c₂ - c₁ < 0 := sub_neg.mpr hc
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * (c₂ - c₁))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hsub)
  have hfac_lim (c : ℝ) (hc0 : 0 < c) :
      Tendsto (fun n : ℕ ↦
          (1 + Real.exp (-((n : ℝ) * c + 1))) * (1 + Real.exp (-((n : ℝ) * c - 1))))
        atTop (𝓝 1) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * c) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hc0
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * c + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_atTop_add_const_right _ 1 hmul))
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * c - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_atTop_add_const_right _ (-1) hmul))
    have hm := (tendsto_const_nhds (x := (1 : ℝ)).add h1).mul
      (tendsto_const_nhds (x := (1 : ℝ)).add h2)
    simpa only [add_zero, mul_one] using hm
  have hrat :
      Tendsto (fun n : ℕ ↦
          ((1 + Real.exp (-((n : ℝ) * c₂ + 1))) * (1 + Real.exp (-((n : ℝ) * c₂ - 1)))) /
            ((1 + Real.exp (-((n : ℝ) * c₁ + 1))) * (1 + Real.exp (-((n : ℝ) * c₁ - 1)))))
        atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using (hfac_lim c₂ hc₂).div (hfac_lim c₁ hc₁) one_ne_zero
  simpa only [zero_mul] using hexp_lim.mul hrat

private lemma sigmoidalKernel_halfTanhAddOne_eq (u : ℝ) :
    sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) u =
      ((Real.exp 2 - Real.exp (-2)) / 2) * Real.exp (-2 * u) /
        ((1 + Real.exp (-2 * (u + 1))) * (1 + Real.exp (-2 * (u - 1)))) := by
  rw [sigmoidalKernel_apply, halfTanhAddOne_eq_sigmoid, halfTanhAddOne_eq_sigmoid,
    Real.sigmoid_def, Real.sigmoid_def]
  have hneg1 : -(2 * (u + 1)) = -2 * (u + 1) := by ring
  have hneg2 : -(2 * (u - 1)) = -2 * (u - 1) := by ring
  rw [hneg1, hneg2]
  have h1 : 0 < 1 + Real.exp (-2 * (u + 1)) := by positivity
  have h2 : 0 < 1 + Real.exp (-2 * (u - 1)) := by positivity
  have he1 : Real.exp (-(2 * (u - 1))) = Real.exp 2 * Real.exp (-(2 * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(2 * (u + 1))) = Real.exp (-2) * Real.exp (-(2 * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp [h1.ne', h2.ne']
  rw [he1, he2]
  ring

/-- Multivariate power kernel ratio `φ_σ(c₁ * n) / φ_σ(c₂ * n) ^ d → 0` as `n → ∞` for
`σ = Real.sigmoid` whenever `0 < c₂` and `(d : ℝ) * c₂ < c₁`. -/
theorem sigmoidalKernel_sigmoid_pow_ratio_tendsto_zero {d : ℕ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc : (d : ℝ) * c₂ < c₁) :
    Tendsto (fun n : ℕ ↦ sigmoidalKernel Real.sigmoid ((n : ℝ) * c₁) /
        (sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂)) ^ d)
      atTop (𝓝 0) := by
  let κ : ℝ := Real.exp 1 - Real.exp (-1)
  have hκ : 0 < κ := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  let D : ℝ := 4 * (1 + Real.exp 1)
  have hupper (x : ℝ) : sigmoidalKernel Real.sigmoid x ≤ κ / 2 * Real.exp (-x) := by
    rw [sigmoidalKernel_sigmoid_eq x]
    have hd1 : 1 ≤ 1 + Real.exp (-(x + 1)) := by linarith [Real.exp_pos (-(x + 1))]
    have hd2 : 1 ≤ 1 + Real.exp (-(x - 1)) := by linarith [Real.exp_pos (-(x - 1))]
    have hden : 2 ≤ 2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1))) :=
      by linarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd2)]
    have hnum_pos : 0 ≤ κ * Real.exp (-x) := mul_nonneg hκ.le (Real.exp_pos (-x)).le
    calc
      κ * Real.exp (-x) / (2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1))))
          ≤ κ * Real.exp (-x) / 2 := div_le_div_of_nonneg_left hnum_pos zero_lt_two hden
      _ = κ / 2 * Real.exp (-x) := by ring
  have hlower {x : ℝ} (hx : 0 ≤ x) :
      κ / D * Real.exp (-x) ≤ sigmoidalKernel Real.sigmoid x := by
    rw [sigmoidalKernel_sigmoid_eq x]
    have h1 : 1 + Real.exp (-(x + 1)) ≤ 2 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -(x + 1) ≤ 0)]
    have h2 : 1 + Real.exp (-(x - 1)) ≤ 1 + Real.exp 1 := by
      linarith [Real.exp_le_exp.mpr (by linarith : -(x - 1) ≤ 1)]
    have hden_pos : 0 < 2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1))) := by positivity
    have hden_le : 2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1))) ≤ D := by
      calc
        2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1)))
            ≤ 2 * 2 * (1 + Real.exp (-(x - 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 4 * (1 + Real.exp 1) := by linarith
    have hnum_pos : 0 ≤ κ * Real.exp (-x) := mul_nonneg hκ.le (Real.exp_pos (-x)).le
    calc
      κ / D * Real.exp (-x) = κ * Real.exp (-x) / D := by ring
      _ ≤ κ * Real.exp (-x) / (2 * (1 + Real.exp (-(x + 1))) * (1 + Real.exp (-(x - 1)))) :=
        div_le_div_of_nonneg_left hnum_pos hden_pos hden_le
  let C : ℝ := (κ / 2) / (κ / D) ^ d
  have hbound (n : ℕ) :
      sigmoidalKernel Real.sigmoid ((n : ℝ) * c₁) /
          (sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂)) ^ d ≤
        C * Real.exp ((n : ℝ) * ((d : ℝ) * c₂ - c₁)) := by
    have hu := hupper ((n : ℝ) * c₁)
    have hl := hlower (mul_nonneg n.cast_nonneg hc₂.le)
    have hl_pos : 0 < κ / D * Real.exp (-((n : ℝ) * c₂)) := by positivity
    have hl_pow :
        (κ / D * Real.exp (-((n : ℝ) * c₂))) ^ d ≤
          (sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂)) ^ d :=
      pow_le_pow_left₀ hl_pos.le hl d
    have hpow_eq :
        (κ / D * Real.exp (-((n : ℝ) * c₂))) ^ d =
          (κ / D) ^ d * Real.exp (-((d : ℝ) * ((n : ℝ) * c₂))) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hexp_div :
        Real.exp (-((n : ℝ) * c₁)) / Real.exp (-((d : ℝ) * ((n : ℝ) * c₂))) =
          Real.exp ((n : ℝ) * ((d : ℝ) * c₂ - c₁)) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc
      sigmoidalKernel Real.sigmoid ((n : ℝ) * c₁) /
          (sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂)) ^ d
          ≤ (κ / 2 * Real.exp (-((n : ℝ) * c₁))) /
              (sigmoidalKernel Real.sigmoid ((n : ℝ) * c₂)) ^ d :=
            div_le_div_of_nonneg_right hu (pow_nonneg (sigmoidalKernel_nonneg _) d)
      _ ≤ (κ / 2 * Real.exp (-((n : ℝ) * c₁))) /
            (κ / D * Real.exp (-((n : ℝ) * c₂))) ^ d :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hl_pos d) hl_pow
      _ = C * (Real.exp (-((n : ℝ) * c₁)) / Real.exp (-((d : ℝ) * ((n : ℝ) * c₂)))) := by
            rw [hpow_eq]; dsimp [C]; ring
      _ = C * Real.exp ((n : ℝ) * ((d : ℝ) * c₂ - c₁)) := by rw [hexp_div]
  have hlim : Tendsto (fun n : ℕ ↦ C * Real.exp ((n : ℝ) * ((d : ℝ) * c₂ - c₁))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * ((d : ℝ) * c₂ - c₁))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hc))
    simpa only [mul_zero] using hexp.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ div_nonneg (sigmoidalKernel_nonneg _) (pow_nonneg (sigmoidalKernel_nonneg _) d))
    hbound

/-- Multivariate power kernel ratio `φ_σ(c₁ * n) / φ_σ(c₂ * n) ^ d → 0` as `n → ∞` for the
normalized hyperbolic tangent `σ x = (Real.tanh x + 1) / 2` whenever `0 < c₂` and
`(d : ℝ) * c₂ < c₁`. -/
theorem sigmoidalKernel_halfTanhAddOne_pow_ratio_tendsto_zero {d : ℕ} {c₁ c₂ : ℝ}
    (hc₂ : 0 < c₂) (hc : (d : ℝ) * c₂ < c₁) :
    Tendsto (fun n : ℕ ↦
        sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) ((n : ℝ) * c₁) /
          (sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) ((n : ℝ) * c₂)) ^ d)
      atTop (𝓝 0) := by
  let ψ : ℝ → ℝ := fun x ↦ (Real.tanh x + 1) / 2
  let κ : ℝ := (Real.exp 2 - Real.exp (-2)) / 2
  have hκ : 0 < κ := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) zero_lt_two
  let D : ℝ := 2 * (1 + Real.exp 2)
  have hupper (u : ℝ) : sigmoidalKernel ψ u ≤ κ * Real.exp (-2 * u) := by
    rw [sigmoidalKernel_halfTanhAddOne_eq u]
    have hd1 : 1 ≤ 1 + Real.exp (-2 * (u + 1)) := by linarith [Real.exp_pos (-2 * (u + 1))]
    have hd2 : 1 ≤ 1 + Real.exp (-2 * (u - 1)) := by linarith [Real.exp_pos (-2 * (u - 1))]
    have hden : 1 ≤ (1 + Real.exp (-2 * (u + 1))) * (1 + Real.exp (-2 * (u - 1))) :=
      by linarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd2)]
    have hnum_pos : 0 ≤ κ * Real.exp (-2 * u) := mul_nonneg hκ.le (Real.exp_pos (-2 * u)).le
    simpa only [div_one] using div_le_div_of_nonneg_left hnum_pos zero_lt_one hden
  have hlower {u : ℝ} (hu : 0 ≤ u) :
      κ / D * Real.exp (-2 * u) ≤ sigmoidalKernel ψ u := by
    rw [sigmoidalKernel_halfTanhAddOne_eq u]
    have h1 : 1 + Real.exp (-2 * (u + 1)) ≤ 2 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * (u + 1) ≤ 0)]
    have h2 : 1 + Real.exp (-2 * (u - 1)) ≤ 1 + Real.exp 2 := by
      linarith [Real.exp_le_exp.mpr (by linarith : -2 * (u - 1) ≤ 2)]
    have hden_pos : 0 < (1 + Real.exp (-2 * (u + 1))) * (1 + Real.exp (-2 * (u - 1))) := by
      positivity
    have hden_le : (1 + Real.exp (-2 * (u + 1))) * (1 + Real.exp (-2 * (u - 1))) ≤ D := by
      calc
        (1 + Real.exp (-2 * (u + 1))) * (1 + Real.exp (-2 * (u - 1)))
            ≤ 2 * (1 + Real.exp (-2 * (u - 1))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 2 * (1 + Real.exp 2) := by linarith
    have hnum_pos : 0 ≤ κ * Real.exp (-2 * u) := mul_nonneg hκ.le (Real.exp_pos (-2 * u)).le
    calc
      κ / D * Real.exp (-2 * u) = κ * Real.exp (-2 * u) / D := by ring
      _ ≤ κ * Real.exp (-2 * u) /
            ((1 + Real.exp (-2 * (u + 1))) * (1 + Real.exp (-2 * (u - 1)))) :=
        div_le_div_of_nonneg_left hnum_pos hden_pos hden_le
  let C : ℝ := κ / (κ / D) ^ d
  have hbound (n : ℕ) :
      sigmoidalKernel ψ ((n : ℝ) * c₁) / (sigmoidalKernel ψ ((n : ℝ) * c₂)) ^ d ≤
        C * Real.exp ((n : ℝ) * (2 * ((d : ℝ) * c₂ - c₁))) := by
    have hu := hupper ((n : ℝ) * c₁)
    have hl := hlower (mul_nonneg n.cast_nonneg hc₂.le)
    have hl_pos : 0 < κ / D * Real.exp (-2 * ((n : ℝ) * c₂)) := by positivity
    have hl_pow :
        (κ / D * Real.exp (-2 * ((n : ℝ) * c₂))) ^ d ≤
          (sigmoidalKernel ψ ((n : ℝ) * c₂)) ^ d :=
      pow_le_pow_left₀ hl_pos.le hl d
    have hpow_eq :
        (κ / D * Real.exp (-2 * ((n : ℝ) * c₂))) ^ d =
          (κ / D) ^ d * Real.exp (-((d : ℝ) * (2 * ((n : ℝ) * c₂)))) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hexp_div :
        Real.exp (-2 * ((n : ℝ) * c₁)) / Real.exp (-((d : ℝ) * (2 * ((n : ℝ) * c₂)))) =
          Real.exp ((n : ℝ) * (2 * ((d : ℝ) * c₂ - c₁))) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc
      sigmoidalKernel ψ ((n : ℝ) * c₁) / (sigmoidalKernel ψ ((n : ℝ) * c₂)) ^ d
          ≤ (κ * Real.exp (-2 * ((n : ℝ) * c₁))) / (sigmoidalKernel ψ ((n : ℝ) * c₂)) ^ d :=
            div_le_div_of_nonneg_right hu (pow_nonneg (sigmoidalKernel_nonneg _) d)
      _ ≤ (κ * Real.exp (-2 * ((n : ℝ) * c₁))) /
            (κ / D * Real.exp (-2 * ((n : ℝ) * c₂))) ^ d :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hl_pos d) hl_pow
      _ = C * (Real.exp (-2 * ((n : ℝ) * c₁)) /
            Real.exp (-((d : ℝ) * (2 * ((n : ℝ) * c₂))))) := by
            rw [hpow_eq]; dsimp [C]; ring
      _ = C * Real.exp ((n : ℝ) * (2 * ((d : ℝ) * c₂ - c₁))) := by rw [hexp_div]
  have hlim :
      Tendsto (fun n : ℕ ↦ C * Real.exp ((n : ℝ) * (2 * ((d : ℝ) * c₂ - c₁)))) atTop (𝓝 0) := by
    have hexp :
        Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * (2 * ((d : ℝ) * c₂ - c₁)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))
    simpa only [mul_zero] using hexp.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ div_nonneg (sigmoidalKernel_nonneg _) (pow_nonneg (sigmoidalKernel_nonneg _) d))
    hbound

/-- Kernel ratio `φ_σ(c₁ * n) / φ_σ(c₂ * n) → 0` as `n → ∞` for the normalized hyperbolic
tangent `σ x = (Real.tanh x + 1) / 2` whenever `0 < c₂ < c₁`. -/
theorem sigmoidalKernel_halfTanhAddOne_ratio_tendsto_zero {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc : c₂ < c₁) :
    Tendsto (fun n : ℕ ↦
        sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) ((n : ℝ) * c₁) /
          sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) ((n : ℝ) * c₂))
      atTop (𝓝 0) := by
  simpa only [pow_one] using
    sigmoidalKernel_halfTanhAddOne_pow_ratio_tendsto_zero (d := 1) hc₂ (by simpa using hc)

/-- For the unshifted hyperbolic tangent `Real.tanh`, `φ_{tanh}(x) = 2 * φ_{(tanh + 1)/2}(x)` so
the kernel ratio agrees identically and vanishes as `n → ∞` for `0 < c₂ < c₁`. -/
theorem sigmoidalKernel_tanh_ratio_tendsto_zero {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (fun n : ℕ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * c₁) /
        sigmoidalKernel Real.tanh ((n : ℝ) * c₂))
      atTop (𝓝 0) := by
  have heq (n : ℕ) :
      sigmoidalKernel Real.tanh ((n : ℝ) * c₁) / sigmoidalKernel Real.tanh ((n : ℝ) * c₂) =
        sigmoidalKernel (fun y ↦ (Real.tanh y + 1) / 2) ((n : ℝ) * c₁) /
          sigmoidalKernel (fun y ↦ (Real.tanh y + 1) / 2) ((n : ℝ) * c₂) := by
    have h1 (x : ℝ) :
        sigmoidalKernel Real.tanh x = 2 * sigmoidalKernel (fun y ↦ (Real.tanh y + 1) / 2) x := by
      rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
      ring
    rw [h1, h1, mul_div_mul_left _ _ two_ne_zero]
  simp_rw [heq]
  exact sigmoidalKernel_halfTanhAddOne_ratio_tendsto_zero hc₂ hc

/-- Multivariate power kernel ratio `φ_{tanh}(c₁ * n) / φ_{tanh}(c₂ * n) ^ d → 0` as `n → ∞` for
the unshifted hyperbolic tangent `Real.tanh` whenever `0 < c₂` and `(d : ℝ) * c₂ < c₁`. -/
theorem sigmoidalKernel_tanh_pow_ratio_tendsto_zero {d : ℕ} {c₁ c₂ : ℝ}
    (hc₂ : 0 < c₂) (hc : (d : ℝ) * c₂ < c₁) :
    Tendsto (fun n : ℕ ↦
        sigmoidalKernel Real.tanh ((n : ℝ) * c₁) /
          (sigmoidalKernel Real.tanh ((n : ℝ) * c₂)) ^ d)
      atTop (𝓝 0) := by
  let ψ : ℝ → ℝ := fun x ↦ (Real.tanh x + 1) / 2
  have heq (x : ℝ) : sigmoidalKernel Real.tanh x = 2 * sigmoidalKernel ψ x := by
    rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
    dsimp [ψ]
    ring
  have hfn (n : ℕ) :
      sigmoidalKernel Real.tanh ((n : ℝ) * c₁) /
          (sigmoidalKernel Real.tanh ((n : ℝ) * c₂)) ^ d =
        ((2 : ℝ) / (2 : ℝ) ^ d) *
          (sigmoidalKernel ψ ((n : ℝ) * c₁) / (sigmoidalKernel ψ ((n : ℝ) * c₂)) ^ d) := by
    rw [heq, heq, mul_pow]
    ring
  simp_rw [hfn]
  simpa only [mul_zero] using
    (sigmoidalKernel_halfTanhAddOne_pow_ratio_tendsto_zero hc₂ hc).const_mul
      ((2 : ℝ) / (2 : ℝ) ^ d)

private lemma interval_min_sigmoidalKernel_eq {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {n : ℕ} (hn : 0 < n) (k : ℤ) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ)
    (hab : (a = (k : ℝ) / n ∧ b = (k : ℝ) / n + r) ∨
      (a = (k : ℝ) / n - r ∧ b = (k : ℝ) / n)) :
    sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) '' Set.Icc a b) =
      sigmoidalKernel σ ((n : ℝ) * r) := by
  have hle : a ≤ b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hne : ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) '' Set.Icc a b).Nonempty :=
    ⟨_, ⟨a, ⟨le_rfl, hle⟩, rfl⟩⟩
  have hnpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sigmoidalKernel_nonneg _⟩ ?_
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(k : ℝ) / n + r, ⟨hle, le_rfl⟩, ?_⟩
      dsimp only
      congr 1; field_simp [hne0]; ring
    · refine ⟨(k : ℝ) / n - r, ⟨le_rfl, hle⟩, ?_⟩
      have heq : (n : ℝ) * ((k : ℝ) / n - r) - k = -((n : ℝ) * r) := by
        field_simp [hne0]; ring
      dsimp only
      rw [heq, sigmoidalKernel_even]
  · refine le_csInf hne ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 : 0 ≤ (n : ℝ) * t - k := by
        have : (k : ℝ) = (n : ℝ) * ((k : ℝ) / n) := by field_simp [hne0]
        nlinarith [ht.1]
      have h1 : (n : ℝ) * t - k ≤ (n : ℝ) * r := by
        have : (k : ℝ) = (n : ℝ) * ((k : ℝ) / n) := by field_simp [hne0]
        nlinarith [ht.2]
      exact sigmoidalKernel_antitoneOn_nonneg
        (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (mul_nonneg hnpos hr)) h1
    · have h0 : (n : ℝ) * t - k ≤ 0 := by
        have : (k : ℝ) = (n : ℝ) * ((k : ℝ) / n) := by field_simp [hne0]
        nlinarith [ht.2]
      have h1 : -((n : ℝ) * r) ≤ (n : ℝ) * t - k := by
        have : (k : ℝ) = (n : ℝ) * ((k : ℝ) / n) := by field_simp [hne0]
        nlinarith [ht.1]
      rw [← sigmoidalKernel_even ((n : ℝ) * r)]
      exact sigmoidalKernel_monotoneOn_nonpos
        (Set.mem_Iic.mpr (neg_nonpos.mpr (mul_nonneg hnpos hr))) (Set.mem_Iic.mpr h0) h1

/-- Pointwise upper bound on the Costarelli–Spigler tail-to-core kernel ratio:
whenever `0 < δ` and `0 < n`, for any `k : ℤ`, the tail supremum over
`[0, 1] \ (k / n - δ, k / n + δ)` divided by the core infimum over `[k / n, k / n + δ ^ 2]` is at
most `φ_σ (n * δ) / φ_σ (n * δ ^ 2)`. -/
theorem sSup_sigmoidalKernel_ratio_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {n : ℕ} (hn : 0 < n) (k : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    sSup ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) ≤
      sigmoidalKernel σ ((n : ℝ) * δ) / sigmoidalKernel σ ((n : ℝ) * δ ^ 2) := by
  have hmin :
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
          Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) =
        sigmoidalKernel σ ((n : ℝ) * δ ^ 2) :=
    interval_min_sigmoidalKernel_eq (σ := σ) hn k (sq_nonneg δ) _ _ (Or.inl ⟨rfl, rfl⟩)
  rw [hmin]
  refine div_le_div_of_nonneg_right ?_ (sigmoidalKernel_nonneg _)
  let S := (fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
    (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))
  rcases Set.eq_empty_or_nonempty S with hS | hS
  · rw [show ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) = ∅ from hS,
      Real.sSup_empty]
    exact sigmoidalKernel_nonneg _
  · refine csSup_le hS ?_
    rintro _ ⟨t, ht, rfl⟩
    have hne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdist : δ ≤ |t - (k : ℝ) / n| := by
      rw [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht.2 with hleft | hright
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    have hndist : (n : ℝ) * δ ≤ |(n : ℝ) * t - k| := by
      calc
        (n : ℝ) * δ ≤ (n : ℝ) * |t - (k : ℝ) / n| := mul_le_mul_of_nonneg_left hdist hnpos.le
        _ = |(n : ℝ)| * |t - (k : ℝ) / n| := by rw [abs_of_pos hnpos]
        _ = |(n : ℝ) * (t - (k : ℝ) / n)| := (abs_mul _ _).symm
        _ = |(n : ℝ) * t - k| := by congr 1; field_simp [hne0]
    have hev : sigmoidalKernel σ ((n : ℝ) * t - k) = sigmoidalKernel σ |(n : ℝ) * t - k| := by
      rcases le_total 0 ((n : ℝ) * t - k) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, sigmoidalKernel_even]
    dsimp only
    rw [hev]
    exact sigmoidalKernel_antitoneOn_nonneg
      (Set.mem_Ici.mpr (mul_nonneg hnpos.le hδ.le))
      (Set.mem_Ici.mpr ((mul_nonneg hnpos.le hδ.le).trans hndist)) hndist

/-- Symmetric-left-interval upper bound on the Costarelli–Spigler tail-to-core kernel ratio. -/
theorem sSup_sigmoidalKernel_ratio_left_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {n : ℕ} (hn : 0 < n) (k : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    sSup ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        Set.Icc ((k : ℝ) / n - δ ^ 2) ((k : ℝ) / n)) ≤
      sigmoidalKernel σ ((n : ℝ) * δ) / sigmoidalKernel σ ((n : ℝ) * δ ^ 2) := by
  have hmin1 :
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
          Set.Icc ((k : ℝ) / n - δ ^ 2) ((k : ℝ) / n)) =
        sigmoidalKernel σ ((n : ℝ) * δ ^ 2) :=
    interval_min_sigmoidalKernel_eq (σ := σ) hn k (sq_nonneg δ) _ _ (Or.inr ⟨rfl, rfl⟩)
  have hmin2 :
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
          Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) =
        sigmoidalKernel σ ((n : ℝ) * δ ^ 2) :=
    interval_min_sigmoidalKernel_eq (σ := σ) hn k (sq_nonneg δ) _ _ (Or.inl ⟨rfl, rfl⟩)
  have hbase := sSup_sigmoidalKernel_ratio_le (σ := σ) hn k hδ
  rw [hmin1]
  rw [hmin2] at hbase
  exact hbase

/-- Nonnegativity of the Costarelli–Spigler tail-to-core kernel ratio. -/
lemma sigmoidalKernel_ratio_nonneg {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    (n : ℕ) (k : ℤ) (δ : ℝ) :
    0 ≤ sSup ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) :=
  div_nonneg (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ sigmoidalKernel_nonneg _)
    (Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ sigmoidalKernel_nonneg _)

/-- Exact equality for the tail-to-core kernel ratio when `k / n ≤ 1 / 2` and `0 < δ ≤ 1 / 2`. -/
theorem sigmoidalKernel_tailRatio_eq_of_le_half {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : (k : ℝ) / n ≤ 1 / 2) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1 / 2) :
    sSup ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
        Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) =
      sigmoidalKernel σ ((n : ℝ) * δ) / sigmoidalKernel σ ((n : ℝ) * δ ^ 2) := by
  have hle := sSup_sigmoidalKernel_ratio_le (σ := σ) hn (k : ℤ) hδ₀
  refine le_antisymm hle ?_
  have hmin :
      sInf ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
          Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) =
        sigmoidalKernel σ ((n : ℝ) * δ ^ 2) :=
    interval_min_sigmoidalKernel_eq (σ := σ) hn (k : ℤ) (sq_nonneg δ) _ _ (Or.inl ⟨rfl, rfl⟩)
  rw [hmin]
  refine div_le_div_of_nonneg_right ?_ (sigmoidalKernel_nonneg _)
  have hne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmem : (k : ℝ) / n + δ ∈
      Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ) := by
    refine ⟨⟨by positivity, by linarith⟩, fun h ↦ ?_⟩
    linarith [h.2]
  have hbdd : BddAbove ((fun t : ℝ ↦ sigmoidalKernel σ ((n : ℝ) * t - k)) ''
      (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) :=
    ⟨sigmoidalKernel σ 0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sigmoidalKernel_le_zero _⟩
  have heval : sigmoidalKernel σ ((n : ℝ) * ((k : ℝ) / n + δ) - k) =
      sigmoidalKernel σ ((n : ℝ) * δ) := by
    congr 1; field_simp [hne0]; ring
  exact heval ▸ le_csSup hbdd ⟨(k : ℝ) / n + δ, hmem, rfl⟩

/-- Logistic sigmoid satisfies the Costarelli–Spigler tail-to-core ratio vanishing condition for
all `δ ∈ (0, 1)` and all `k : ℤ`. -/
theorem sigmoidalKernel_sigmoid_tailRatio_tendsto_zero (k : ℤ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    Tendsto (fun n : ℕ ↦
        sSup ((fun t : ℝ ↦ sigmoidalKernel Real.sigmoid ((n : ℝ) * t - k)) ''
            (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
          sInf ((fun t : ℝ ↦ sigmoidalKernel Real.sigmoid ((n : ℝ) * t - k)) ''
            Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sigmoidalKernel_sigmoid_ratio_tendsto_zero (sq_pos_of_pos hδ₀) (by nlinarith))
    (Filter.Eventually.of_forall fun n ↦ sigmoidalKernel_ratio_nonneg n k δ)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      sSup_sigmoidalKernel_ratio_le (σ := Real.sigmoid) hn k hδ₀⟩)

/-- Normalized hyperbolic tangent `x ↦ (Real.tanh x + 1) / 2` satisfies the Costarelli–Spigler
tail-to-core ratio vanishing condition for all `δ ∈ (0, 1)` and all `k : ℤ`. -/
theorem sigmoidalKernel_halfTanhAddOne_tailRatio_tendsto_zero (k : ℤ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    Tendsto (fun n : ℕ ↦
        sSup ((fun t : ℝ ↦
            sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) ((n : ℝ) * t - k)) ''
            (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
          sInf ((fun t : ℝ ↦
            sigmoidalKernel (fun x ↦ (Real.tanh x + 1) / 2) ((n : ℝ) * t - k)) ''
            Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sigmoidalKernel_halfTanhAddOne_ratio_tendsto_zero (sq_pos_of_pos hδ₀) (by nlinarith))
    (Filter.Eventually.of_forall fun n ↦ sigmoidalKernel_ratio_nonneg n k δ)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      sSup_sigmoidalKernel_ratio_le (σ := fun x ↦ (Real.tanh x + 1) / 2) hn k hδ₀⟩)

/-- Unshifted `Real.tanh` also satisfies the normalized tail-to-core ratio vanishing condition
for all `δ ∈ (0, 1)` and all `k : ℤ` (since `φ_{tanh} = 2 * φ_{(tanh + 1) / 2}`). -/
theorem sigmoidalKernel_tanh_tailRatio_tendsto_zero (k : ℤ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    Tendsto (fun n : ℕ ↦
        sSup ((fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
            (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
          sInf ((fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
            Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)))
      atTop (𝓝 0) := by
  let ψ : ℝ → ℝ := fun x ↦ (Real.tanh x + 1) / 2
  have heq (x : ℝ) : sigmoidalKernel Real.tanh x = 2 * sigmoidalKernel ψ x := by
    rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
    dsimp [ψ]
    ring
  have hmul_sSup {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
      sSup ((fun y ↦ 2 * y) '' S) = 2 * sSup S := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) zero_le_two
    · have hbdd2 : BddAbove ((fun y ↦ 2 * y) '' S) := by
        rcases hbdd with ⟨B, hB⟩
        exact ⟨2 * B, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ mul_le_mul_of_nonneg_left (hB hy) zero_le_two⟩
      have hle : sSup S ≤ sSup ((fun y ↦ 2 * y) '' S) / 2 :=
        csSup_le hne fun y hy ↦ (le_div_iff₀ zero_lt_two).mpr (by
          simpa only [mul_comm] using le_csSup hbdd2 ⟨y, hy, rfl⟩)
      linarith
  have hmul_sInf {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
      sInf ((fun y ↦ 2 * y) '' S) = 2 * sInf S := by
    refine le_antisymm ?_ ?_
    · have hbdd2 : BddBelow ((fun y ↦ 2 * y) '' S) := by
        rcases hbdd with ⟨B, hB⟩
        exact ⟨2 * B, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ mul_le_mul_of_nonneg_left (hB hy) zero_le_two⟩
      have hge : sInf ((fun y ↦ 2 * y) '' S) / 2 ≤ sInf S :=
        le_csInf hne fun y hy ↦ (div_le_iff₀ zero_lt_two).mpr (by
          simpa only [mul_comm] using csInf_le hbdd2 ⟨y, hy, rfl⟩)
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hy) zero_le_two
  have hrat (n : ℕ) :
      sSup ((fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
          (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
        sInf ((fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
          Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) =
        sSup ((fun t : ℝ ↦ sigmoidalKernel ψ ((n : ℝ) * t - k)) ''
            (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
          sInf ((fun t : ℝ ↦ sigmoidalKernel ψ ((n : ℝ) * t - k)) ''
            Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) := by
    let S₁ : Set ℝ := (fun t : ℝ ↦ sigmoidalKernel ψ ((n : ℝ) * t - k)) ''
      (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))
    let S₂ : Set ℝ := (fun t : ℝ ↦ sigmoidalKernel ψ ((n : ℝ) * t - k)) ''
      Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)
    change sSup ((fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
        (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ))) /
      sInf ((fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
        Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2)) = sSup S₁ / sInf S₂
    have himg1 :
        (fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
            (Set.Icc (0 : ℝ) 1 \ Set.Ioo ((k : ℝ) / n - δ) ((k : ℝ) / n + δ)) =
          (fun y ↦ 2 * y) '' S₁ := by
      ext y
      simp only [S₁, Set.mem_image, exists_exists_and_eq_and]
      constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by rw [heq]⟩
    have himg2 :
        (fun t : ℝ ↦ sigmoidalKernel Real.tanh ((n : ℝ) * t - k)) ''
            Set.Icc ((k : ℝ) / n) ((k : ℝ) / n + δ ^ 2) =
          (fun y ↦ 2 * y) '' S₂ := by
      ext y
      simp only [S₂, Set.mem_image, exists_exists_and_eq_and]
      constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by rw [heq]⟩
    have hbdd1 : BddAbove S₁ :=
      ⟨sigmoidalKernel ψ 0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sigmoidalKernel_le_zero _⟩
    have hne2 : S₂.Nonempty := ⟨_, ⟨(k : ℝ) / n, ⟨le_rfl, by linarith [sq_nonneg δ]⟩, rfl⟩⟩
    have hbdd2 : BddBelow S₂ := ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sigmoidalKernel_nonneg _⟩
    rw [himg1, himg2]
    rcases Set.eq_empty_or_nonempty S₁ with h1 | h1
    · rw [h1, Set.image_empty, Real.sSup_empty, zero_div, zero_div]
    · rw [hmul_sSup h1 hbdd1, hmul_sInf hne2 hbdd2, mul_div_mul_left _ _ two_ne_zero]
  simp_rw [hrat]
  exact sigmoidalKernel_halfTanhAddOne_tailRatio_tendsto_zero k hδ₀ hδ₁

end RatioDecay

end PaperLib.NumericalAnalysis
