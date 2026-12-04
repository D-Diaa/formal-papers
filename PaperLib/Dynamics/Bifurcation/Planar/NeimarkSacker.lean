/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Bifurcation.Planar.NormalFormConjugacy
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Dynamics.Bifurcation.Planar.GraphTransform
import PaperLib.Dynamics.Bifurcation.Planar.PolarRescaling
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Planar Neimark–Sacker Invariant Circle Bifurcation

Supercritical and subcritical planar Neimark–Sacker invariant circle bifurcation theorems with
explicit closed-form threshold bounds, homeomorphism to $S^1$, strict set invariance, and
quantitative local exponential attraction. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.neimarkSackerThreshold`: explicit closed-form supercritical bifurcation
  threshold $\delta_0$.
- `PaperLib.Dynamics.invNormalFormRadius`, `PaperLib.Dynamics.invNormalFormConst`: explicit
  closed-form local-inverse normal-form radius $r_2$ and remainder constant $C_{4,\mathrm{inv}}$.
- `PaperLib.Dynamics.neimarkSackerSubcriticalThreshold`: explicit closed-form subcritical
  bifurcation threshold $\delta_{0,\mathrm{sub}}$.

## Main results

- `PaperLib.Dynamics.neimarkSackerThreshold_def`,
  `PaperLib.Dynamics.neimarkSackerThreshold_nonneg`,
  `PaperLib.Dynamics.neimarkSackerThreshold_pos`: unfolding, non-negativity, and strict positivity
  of the supercritical threshold.
- `PaperLib.Dynamics.exists_neimarkSacker_invariantCircle_supercritical`: supercritical planar
  Neimark–Sacker invariant circle theorem with quantitative exponential attraction.
- `PaperLib.Dynamics.invNormalFormRadius_def`, `PaperLib.Dynamics.invNormalFormRadius_pos`,
  `PaperLib.Dynamics.invNormalFormConst_def`, `PaperLib.Dynamics.invNormalFormConst_nonneg`,
  `PaperLib.Dynamics.neimarkSackerSubcriticalThreshold_def`,
  `PaperLib.Dynamics.neimarkSackerSubcriticalThreshold_nonneg`,
  `PaperLib.Dynamics.neimarkSackerSubcriticalThreshold_pos`: unfolding, non-negativity, and strict
  positivity of the inverse normal-form bounds and subcritical threshold.
- `PaperLib.Dynamics.exists_neimarkSacker_invariantCircle_subcritical`: subcritical planar
  Neimark–Sacker invariant circle theorem with quantitative exponential attraction for $F^{-1}$.

## References

- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences, vol. 112, Springer, New York, 2004, `doi:10.1007/978-1-4757-3978-7`.
- M. Haragus and G. Iooss, *Local Bifurcations, Center Manifolds, and Normal Forms in
  Infinite-Dimensional Dynamical Systems*, Universitext, Springer, London, 2010,
  `doi:10.1007/978-0-85729-112-7`.
- R. J. Sacker, *A new approach to the perturbation theory of invariant surfaces*, Comm. Pure Appl.
  Math. 18 (1965), no. 4, 717–732, `doi:10.1002/cpa.3160180409`.
- D. Ruelle and F. Takens, *On the nature of turbulence*, Comm. Math. Phys. 20 (1971), no. 3,
  167–192, `doi:10.1007/bf01646553`.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences, vol. 42, Springer, New York, 1983,
  `doi:10.1007/978-1-4612-1140-2`.
-/

namespace PaperLib.Dynamics

open _root_.Dynamics Filter Function Metric Set
open scoped NNReal Topology

/-! ### Supercritical bifurcation threshold and theorem -/

section SupercriticalNeimarkSacker

private lemma nfConjugacyRadius_pos_aux
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {r₀ C_G : ℝ} (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) :
    0 < nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G := by
  rw [nfConjugacyRadius_def]
  have hB : 0 ≤ nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      (nfH20 lam g₂₀) (nfH11 lam g₁₁) (nfH02 lam g₀₂)
      (nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀) (nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂)
      (nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃) (nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁) :=
    nfResidualBound_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  positivity

private lemma nfConjugacyConst_nonneg_aux
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {C_G : ℝ} (hC_G : 0 ≤ C_G) :
    0 ≤ nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G := by
  rw [nfConjugacyConst_def]
  have hB : 0 ≤ nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      (nfH20 lam g₂₀) (nfH11 lam g₁₁) (nfH02 lam g₀₂)
      (nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀) (nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂)
      (nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃) (nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁) :=
    nfResidualBound_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  positivity

/-- Explicit supercritical bifurcation threshold $\delta_0 > 0$ for
`PaperLib.Dynamics.exists_neimarkSacker_invariantCircle_supercritical`. -/
@[expose] public noncomputable def neimarkSackerThreshold
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G L₀ : ℝ) : ℝ :=
  let r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
  let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  let K := 1 + r₁⁻¹ + C₄ + L₀⁻¹ + ‖c₂₁‖
  (1 / (1000 * K ^ 4)) ^ 4

/-- Definitional expansion of `PaperLib.Dynamics.neimarkSackerThreshold`. -/
public theorem neimarkSackerThreshold_def
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G L₀ : ℝ) :
    neimarkSackerThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ =
      let r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
      let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
      let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
      let K := 1 + r₁⁻¹ + C₄ + L₀⁻¹ + ‖c₂₁‖
      (1 / (1000 * K ^ 4)) ^ 4 := rfl

/-- Non-negativity of the supercritical bifurcation threshold. -/
@[simp] public theorem neimarkSackerThreshold_nonneg
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G L₀ : ℝ) :
    0 ≤ neimarkSackerThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ := by
  dsimp [neimarkSackerThreshold]; positivity

/-- Strict positivity of the supercritical bifurcation threshold for `r₀ > 0`, `C_G ≥ 0`,
and `L₀ > 0`. -/
public theorem neimarkSackerThreshold_pos
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {r₀ C_G L₀ : ℝ}
    (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) (hL₀ : 0 < L₀) :
    0 < neimarkSackerThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ := by
  dsimp [neimarkSackerThreshold]
  have hr₁ : 0 < nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G :=
    nfConjugacyRadius_pos_aux lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hr₀ hC_G
  have hC₄ : 0 ≤ nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G :=
    nfConjugacyConst_nonneg_aux lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hC_G
  positivity

private lemma exists_neimarkSacker_invariantCircle_supercritical_centered
    {G : ℂ → ℂ} {lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ} {r₀ C_G L₀ : ℝ}
    (hres : IsNonresonantNormalForm lam)
    (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) (hL₀ : 0 < L₀)
    (hlyap : L₀ ≤ -(nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ / lam).re)
    (hlam_lo : 1 < ‖lam‖)
    (hlam_hi : ‖lam‖ - 1 < neimarkSackerThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀)
    (hG_diff : ∀ z ∈ Metric.ball (0 : ℂ) r₀, DifferentiableAt ℝ G z)
    (hG_rem : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      let P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      ‖G z - P z‖ ≤ C_G * ‖z‖ ^ 4 ∧
        ‖fderiv ℝ G z - fderiv ℝ P z‖ ≤ C_G * ‖z‖ ^ 3) :
    ∃ C U : Set ℂ,
      C ⊆ Metric.ball (0 : ℂ) r₀ ∧ U ⊆ Metric.ball (0 : ℂ) r₀ ∧
      IsOpen U ∧ C ⊆ U ∧ (0 : ℂ) ∉ C ∧ IsCompact C ∧ Nonempty (Circle ≃ₜ C) ∧
      G '' C = C ∧
      (∀ z ∈ U, ∀ n : ℕ, G^[n] z ∈ U) ∧
      (∃ M > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ U, ∀ n : ℕ,
        Metric.infDist (G^[n] z) C ≤ M * q ^ n) ∧
      ∀ z ∈ U, Filter.Tendsto (fun n ↦ Metric.infDist (G^[n] z) C) Filter.atTop (𝓝 0) := by
  set h₂₀ := nfH20 lam g₂₀; set h₁₁ := nfH11 lam g₁₁; set h₀₂ := nfH02 lam g₀₂
  set h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; set h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  set h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; set c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  set Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
  set r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
  set C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  set K := 1 + r₁⁻¹ + C₄ + L₀⁻¹ + ‖c₂₁‖
  obtain ⟨Ψ, hr₁_pos, hC₄_nonneg, hΨΦ, hΦΨ, hGtilde_diff, hGtilde_rem⟩ :=
    exists_normalForm_conjugacy_estimates hres hr₀ hC_G hG_diff hG_rem
  set G_tilde : ℂ → ℂ := fun w ↦ Ψ (G (Φ w))
  set δ := ‖lam‖ - 1
  have hδ0 : 0 < δ := sub_pos.mpr hlam_lo
  obtain ⟨hs_pos, h2s_lt, hL_nonneg, hκ_nonneg, hc_rθ, hc_θr, hR_per, hΦ_per, hΦ_cont,
    hR_mem, hR_lip, hΦ_mono, hΦ_lip_r, hμ_pos, hL_inv, hq_lt, hF_polar⟩ :=
    nsPolar_graphTransform_hypotheses hr₁_pos hC₄_nonneg hL₀ le_rfl le_rfl hlyap
      hGtilde_diff hGtilde_rem hδ0 hlam_hi (by dsimp [δ]; ring)
  set s := nsRadialScale lam c₂₁
  set R' := nsPolarRadius G_tilde lam c₂₁ s
  set Φ' := nsPolarAngle G_tilde lam c₂₁ s
  set L := Real.sqrt (Real.sqrt δ); set κ := 1 - δ / 4
  set c_rθ := 10 * C₄ * s ^ 3; set c_θr := 9 * ‖c₂₁‖ * s ^ 2 + 12 * C₄ * s ^ 3
  set m_θ := 1 - 12 * C₄ * s ^ 3; set F_hat : ℂ → ℂ := nsRescaledMap G_tilde s
  obtain ⟨γ, hC_hat_homeo, hC_hat_comp, h0_not_hat, _, hC_hat_inv, hC_hat_attr⟩ :=
    exists_attracting_invariant_circle_of_polar (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4) hL_nonneg hκ_nonneg hc_rθ hc_θr
      hR_per hΦ_per hΦ_cont
      (fun r hr θ ↦ ⟨by linarith [(hR_mem r hr θ).1], by linarith [(hR_mem r hr θ).2]⟩)
      hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt hF_polar
  set C_hat := polarCurve γ; set U_hat : Set ℂ := {u : ℂ | 3 / 4 < ‖u‖ ∧ ‖u‖ < 5 / 4}
  have hU_hat_open : IsOpen U_hat :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hCU_hat : C_hat ⊆ U_hat := by
    intro y hy
    have hy' : y ∈ F_hat '' C_hat := hC_hat_inv.symm ▸ hy
    rcases hy' with ⟨u, hu, rfl⟩; rcases hu with ⟨θ, rfl⟩
    have hθ_mem := γ.mem_Icc θ; have heq := hF_polar (γ θ) hθ_mem θ
    have hR'_mem := hR_mem (γ θ) hθ_mem θ
    have hR'_pos : 0 < R' (γ θ) θ := by linarith [hR'_mem.1]
    have hnorm : ‖F_hat ((γ θ : ℂ) * Complex.exp (θ * Complex.I))‖ = R' (γ θ) θ := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, ?_⟩ <;> rw [hnorm] <;> linarith [hR'_mem.1, hR'_mem.2]
  have hU_hat_sub2 : U_hat ⊆ Metric.ball (0 : ℂ) 2 := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hu.2]
  have hC_hat_sub2 : C_hat ⊆ Metric.ball (0 : ℂ) 2 := hCU_hat.trans hU_hat_sub2
  have hU_hat_step : ∀ u ∈ U_hat, F_hat u ∈ U_hat := fun u hu ↦ by
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    have hu_polar : u = (‖u‖ : ℂ) * Complex.exp (Complex.arg u * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I u).symm
    have hmem : ‖u‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := ⟨hu.1.le, hu.2.le⟩
    have heq : F_hat u =
        (R' ‖u‖ (Complex.arg u) : ℂ) * Complex.exp (Φ' ‖u‖ (Complex.arg u) * Complex.I) := by
      conv_lhs => rw [hu_polar]
      exact hF_polar ‖u‖ hmem (Complex.arg u)
    have hR'_mem := hR_mem ‖u‖ hmem (Complex.arg u)
    have hR'_pos : 0 < R' ‖u‖ (Complex.arg u) := by linarith [hR'_mem.1]
    have hnorm : ‖F_hat u‖ = R' ‖u‖ (Complex.arg u) := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR'_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, ?_⟩ <;> rw [hnorm] <;> linarith [hR'_mem.1, hR'_mem.2]
  have hU_hat_inv : ∀ u ∈ U_hat, ∀ n : ℕ, F_hat^[n] u ∈ U_hat := fun u hu n ↦ by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply']; exact hU_hat_step _ ih
  set q_att : ℝ := κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))
  have hq_nonneg : 0 ≤ q_att := by positivity
  have hK_ge1 : 1 ≤ K := by
    have hr1_inv : 0 ≤ r₁⁻¹ := inv_nonneg.mpr hr₁_pos.le
    have hL0_inv : 0 ≤ L₀⁻¹ := inv_nonneg.mpr hL₀.le
    dsimp [K]
    linarith [norm_nonneg c₂₁]
  have hthresh_le : neimarkSackerThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ ≤ 1 := by
    dsimp [neimarkSackerThreshold]
    have h1 : (1 : ℝ) ≤ 1000 * K ^ 4 := by
      have : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ hK_ge1
      linarith
    have h2 : (0 : ℝ) ≤ 1 / (1000 * K ^ 4) := by positivity
    have h3 : 1 / (1000 * K ^ 4) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    exact pow_le_one₀ h2 h3
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hq_pos : 0 < q_att := by
    have hrest : 0 ≤ (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) := by positivity
    dsimp [q_att]; linarith
  have hU_hat_attr : ∀ u ∈ U_hat,
      Filter.Tendsto (fun n ↦ Metric.infDist (F_hat^[n] u) C_hat) Filter.atTop (𝓝 0) :=
    fun u hu ↦ (hC_hat_attr u ⟨hu.1.le, hu.2.le⟩).2.2
  have hq_hat_bound : ∀ u ∈ U_hat, ∀ n : ℕ, Metric.infDist (F_hat^[n] u) C_hat ≤ q_att ^ n :=
    fun u hu n ↦ by
      have h1 := (hC_hat_attr u ⟨hu.1.le, hu.2.le⟩).2.1 n
      exact h1.trans (mul_le_of_le_one_right (pow_nonneg hq_nonneg n) (by norm_num))
  -- Pushforward 1: radial rescaling H_s(u) = s * u on B(0, 2)
  set H_s : ℂ → ℂ := fun u ↦ (s : ℂ) * u
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hHs_bilip : ∀ u₁ ∈ Metric.ball (0 : ℂ) 2, ∀ u₂ ∈ Metric.ball (0 : ℂ) 2,
      s * ‖u₁ - u₂‖ ≤ ‖H_s u₁ - H_s u₂‖ ∧ ‖H_s u₁ - H_s u₂‖ ≤ s * ‖u₁ - u₂‖ :=
    fun u₁ _ u₂ _ ↦ by
      have hnorm : ‖H_s u₁ - H_s u₂‖ = s * ‖u₁ - u₂‖ := by
        dsimp [H_s]
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact ⟨hnorm.ge, hnorm.le⟩
  have hHs_open : ∀ V ⊆ Metric.ball (0 : ℂ) 2, IsOpen V → IsOpen (H_s '' V) := fun V _ hV ↦
    (Homeomorph.mulLeft₀ (s : ℂ) hs_ne).isOpenMap V hV
  have hHs_semi : ∀ u ∈ Metric.ball (0 : ℂ) 2, G_tilde (H_s u) = H_s (F_hat u) := fun u _ ↦ by
    dsimp [H_s, F_hat]; rw [nsRescaledMap_def]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  obtain ⟨hC_tilde_homeo, hU_tilde_open, hCU_tilde, hC_tilde_inv, hU_tilde_step, hU_tilde_attr⟩ :=
    pushforward_attracting_circle hs_pos le_rfl hHs_bilip hHs_open hHs_semi
      hC_hat_sub2 hU_hat_sub2 hU_hat_open hCU_hat hC_hat_homeo hC_hat_inv hU_hat_inv
      hU_hat_attr q_att hq_hat_bound
  set C_tilde := H_s '' C_hat; set U_tilde := H_s '' U_hat
  have hU_tilde_sub_r1 : U_tilde ⊆ Metric.ball (0 : ℂ) r₁ := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖H_s u‖ = s * ‖u‖ := by
      dsimp [H_s]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    rw [hnorm]; nlinarith [hu.2, h2s_lt]
  have hC_tilde_sub_r1 : C_tilde ⊆ Metric.ball (0 : ℂ) r₁ := hCU_tilde.trans hU_tilde_sub_r1
  have hC_tilde_comp : IsCompact C_tilde :=
    hC_hat_comp.image (continuous_const.mul continuous_id)
  have h0_not_tilde : (0 : ℂ) ∉ C_tilde := by
    rintro ⟨u, hu, heq⟩
    have hu0 : u = 0 := by
      have : (s : ℂ) * u = 0 := heq
      exact (mul_eq_zero.mp this).resolve_left hs_ne
    exact h0_not_hat (hu0 ▸ hu)
  -- Pushforward 2: normal-form conjugacy Φ on B(0, r₁)
  set H_nf := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
  have hHnf0 : 0 ≤ H_nf := by dsimp [H_nf]; positivity
  have hHnf_b : ‖h₂₀‖ ≤ H_nf ∧ ‖h₁₁‖ ≤ H_nf ∧ ‖h₀₂‖ ≤ H_nf ∧
      ‖h₃₀‖ ≤ H_nf ∧ ‖h₁₂‖ ≤ H_nf ∧ ‖h₀₃‖ ≤ H_nf := by
    dsimp [H_nf]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [norm_nonneg h₂₀, norm_nonneg h₁₁, norm_nonneg h₀₂,
        norm_nonneg h₃₀, norm_nonneg h₁₂, norm_nonneg h₀₃]
  obtain ⟨Ψ', hρ'_pos, _, hV_open, hΦ_inj, _, hΨ'Φ, hΦΨ', hΨ'_cont, hΦ_bilip, _, _, _⟩ :=
    nfConjugacy_localInverse_estimates h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ hHnf0
      hHnf_b.1 hHnf_b.2.1 hHnf_b.2.2.1 hHnf_b.2.2.2.1 hHnf_b.2.2.2.2.1 hHnf_b.2.2.2.2.2
  set ρ' := min (1 : ℝ) (1 / (48 * H_nf + 2))
  have hr₁_le_ρ' : r₁ ≤ ρ' := by have : r₁ ≤ ρ' / 2 := min_le_left _ _; linarith
  have hr₁_le_r0 : r₁ ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hball_sub_ρ' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) ρ' :=
    Metric.ball_subset_ball hr₁_le_ρ'
  have hΦ_open : ∀ V ⊆ Metric.ball (0 : ℂ) r₁, IsOpen V → IsOpen (Φ '' V) := fun V hV hV_op ↦ by
    have heq : Φ '' V = (Φ '' Metric.ball 0 ρ') ∩ Ψ' ⁻¹' V := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hball_sub_ρ' (hV hw), rfl⟩,
          by rw [Set.mem_preimage, hΨ'Φ w (hball_sub_ρ' (hV hw))]; exact hw⟩
      · rintro ⟨hzV, hzΨ⟩
        exact ⟨Ψ' z, hzΨ, hΦΨ' z hzV⟩
    rw [heq]; exact hΨ'_cont.isOpen_inter_preimage hV_open hV_op
  have hΦ_semi : ∀ w ∈ Metric.ball (0 : ℂ) r₁, G (Φ w) = Φ (G_tilde w) := fun w hw ↦
    (hΦΨ w hw).symm
  obtain ⟨hC_G_homeo, hU_G_open, hCU_G, hC_G_inv, hU_G_step, hU_G_attr⟩ :=
    pushforward_attracting_circle (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
      (fun w₁ hw₁ w₂ hw₂ ↦ hΦ_bilip w₁ (hball_sub_ρ' hw₁) w₂ (hball_sub_ρ' hw₂))
      hΦ_open hΦ_semi hC_tilde_sub_r1 hU_tilde_sub_r1 hU_tilde_open hCU_tilde
      hC_tilde_homeo hC_tilde_inv (fun w hw n ↦ (hU_tilde_step w hw n).1)
      hU_tilde_attr q_att (fun w hw n ↦ (hU_tilde_step w hw n).2.trans
        (mul_le_of_le_one_left (pow_nonneg hq_nonneg n) (by linarith)))
  set C_G_set := Φ '' C_tilde; set U_G_set := Φ '' U_tilde
  have hΦ0 : Φ 0 = 0 := by simp [Φ, nfConjugacy_def]
  have hU_G_sub_r0 : U_G_set ⊆ Metric.ball (0 : ℂ) r₀ := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_r1 := hU_tilde_sub_r1 hw
    have hw_r1' : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw_r1
    have hΦ_le : ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
      simpa [hΦ0] using (hΦ_bilip w (hball_sub_ρ' hw_r1) 0 (Metric.mem_ball_self hρ'_pos)).2
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hC_G_sub_r0 : C_G_set ⊆ Metric.ball (0 : ℂ) r₀ := hCU_G.trans hU_G_sub_r0
  have hC_G_comp : IsCompact C_G_set :=
    hC_tilde_comp.image (differentiable_nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃).continuous
  have h0_not_CG : (0 : ℂ) ∉ C_G_set := by
    rintro ⟨w, hw, heq⟩
    have hw0 : w = 0 := hΦ_inj (hball_sub_ρ' (hC_tilde_sub_r1 hw))
      (Metric.mem_ball_self hρ'_pos) (heq.trans hΦ0.symm)
    exact h0_not_tilde (hw0 ▸ hw)
  exact ⟨C_G_set, U_G_set, hC_G_sub_r0, hU_G_sub_r0, hU_G_open, hCU_G, h0_not_CG,
    hC_G_comp, hC_G_homeo, hC_G_inv, fun z hz n ↦ (hU_G_step z hz n).1,
    ⟨3 / 2, by norm_num, q_att, ⟨hq_pos, hq_lt⟩, fun z hz n ↦ (hU_G_step z hz n).2⟩,
    hU_G_attr⟩

/-- **Supercritical Planar Neimark–Sacker Invariant Circle Theorem**: given a real-linear
isomorphism $T : \mathbb{C} \simeq_L \mathbb{C}$, a map $F : \mathbb{C} \to \mathbb{C}$ fixing
$z_0$, and centered conjugated map $G(z) = T^{-1}(F(z_0 + T z) - z_0)$ approximated to cubic
order on $B(0, r_0)$ by `complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃` where $\lambda$ is
non-resonant (`IsNonresonantNormalForm lam`), $\mathrm{Re}(c_{21}/\lambda) \le -L_0 < 0$, and
$0 < \|\lambda\| - 1 < \delta_0$, there exist a compact embedded topological circle
$\mathcal{C} \subset (z_0 + T(B(0, r_0))) \setminus \{z_0\}$ and an open neighborhood
$\mathcal{U} \subseteq z_0 + T(B(0, r_0))$ containing $\mathcal{C}$ such that
$F(\mathcal{C}) = \mathcal{C}$, $F^n(\mathcal{U}) \subseteq \mathcal{U}$, and
$\mathrm{dist}(F^n(z), \mathcal{C}) \le M q^n \to 0$ exponentially as $n \to \infty$ for all
$z \in \mathcal{U}$. -/
public theorem exists_neimarkSacker_invariantCircle_supercritical
    (T : ℂ ≃L[ℝ] ℂ) {F : ℂ → ℂ} {z₀ lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ}
    {r₀ C_G L₀ : ℝ}
    (hres : IsNonresonantNormalForm lam)
    (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) (hL₀ : 0 < L₀)
    (hlyap : L₀ ≤ -(nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ / lam).re)
    (hlam_lo : 1 < ‖lam‖)
    (hlam_hi : ‖lam‖ - 1 < neimarkSackerThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀)
    (hG_diff : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      DifferentiableAt ℝ (fun u ↦ T.symm (F (z₀ + T u) - z₀)) z)
    (hG_rem : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      let G := fun u ↦ T.symm (F (z₀ + T u) - z₀)
      let P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      ‖G z - P z‖ ≤ C_G * ‖z‖ ^ 4 ∧
        ‖fderiv ℝ G z - fderiv ℝ P z‖ ≤ C_G * ‖z‖ ^ 3) :
    ∃ C U : Set ℂ,
      C ⊆ (fun z ↦ z₀ + T z) '' Metric.ball (0 : ℂ) r₀ ∧
      U ⊆ (fun z ↦ z₀ + T z) '' Metric.ball (0 : ℂ) r₀ ∧
      IsOpen U ∧ C ⊆ U ∧ z₀ ∉ C ∧ IsCompact C ∧ Nonempty (Circle ≃ₜ C) ∧
      F '' C = C ∧
      (∀ z ∈ U, ∀ n : ℕ, F^[n] z ∈ U) ∧
      (∃ M > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ U, ∀ n : ℕ,
        Metric.infDist (F^[n] z) C ≤ M * q ^ n) ∧
      ∀ z ∈ U, Filter.Tendsto (fun n ↦ Metric.infDist (F^[n] z) C) Filter.atTop (𝓝 0) := by
  set G : ℂ → ℂ := fun u ↦ T.symm (F (z₀ + T u) - z₀)
  obtain ⟨C_G, U_G, hC_sub, hU_sub, hU_open, hCU, h0_not,
      hC_comp, hC_homeo, hC_inv, hU_inv, ⟨M_G, hMG_pos, q, hq_mem, hq_bound⟩, hU_attr⟩ :=
    exists_neimarkSacker_invariantCircle_supercritical_centered
      hres hr₀ hC_G hL₀ hlyap hlam_lo hlam_hi hG_diff hG_rem
  let A : ℂ ≃ₜ ℂ := T.toHomeomorph.trans (Homeomorph.addLeft z₀)
  have hA_apply : ∀ u : ℂ, A u = z₀ + T u := fun _ ↦ rfl
  have hsemi : ∀ u : ℂ, F (A u) = A (G u) := fun u ↦ by
    dsimp [A, G]; simp
  have hsemi_iter : ∀ u : ℂ, ∀ n : ℕ, F^[n] (A u) = A (G^[n] u) := fun u n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hsemi]
  set C := A '' C_G; set U := A '' U_G
  obtain ⟨e⟩ := hC_homeo
  have hC_ne : C_G.Nonempty := ⟨(e 1).1, (e 1).2⟩
  set L_T : ℝ := ‖(T : ℂ →L[ℝ] ℂ)‖ + 1
  have hLT_pos : 0 < L_T := by dsimp [L_T]; positivity
  have hinf_le : ∀ u : ℂ, ∀ n : ℕ,
      Metric.infDist (A (G^[n] u)) C ≤ L_T * Metric.infDist (G^[n] u) C_G := fun u n ↦ by
    have hci : Metric.infDist (A (G^[n] u)) C / L_T ≤ Metric.infDist (G^[n] u) C_G :=
      (Metric.le_infDist hC_ne).mpr fun y hy ↦ (div_le_iff₀ hLT_pos).mpr <| by
        have hlip : dist (A (G^[n] u)) (A y) ≤ L_T * dist (G^[n] u) y := by
          rw [dist_eq_norm, dist_eq_norm, hA_apply, hA_apply, add_sub_add_left_eq_sub,
            ← map_sub]
          exact (ContinuousLinearMap.le_opNorm (T : ℂ →L[ℝ] ℂ) _).trans
            (mul_le_mul_of_nonneg_right (by dsimp [L_T]; linarith) (norm_nonneg _))
        exact ((Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem A hy)).trans hlip).trans_eq
          (mul_comm _ _)
    exact ((div_le_iff₀ hLT_pos).mp hci).trans_eq (mul_comm _ _)
  refine ⟨C, U, Set.image_mono hC_sub, Set.image_mono hU_sub,
    A.isOpenMap U_G hU_open, Set.image_mono hCU, ?_,
    hC_comp.image A.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, hu, heq⟩
    have hu0 : u = 0 := A.injective (heq.trans (by simp [A]))
    exact h0_not (hu0 ▸ hu)
  · exact ⟨e.trans (A.image C_G)⟩
  · rw [← Set.image_comp]
    have hcongr : (F ∘ A) '' C_G = (A ∘ G) '' C_G := Set.image_congr (fun u _ ↦ hsemi u)
    rw [hcongr, Set.image_comp, hC_inv]
  · rintro _ ⟨u, hu, rfl⟩ n
    exact ⟨G^[n] u, hU_inv u hu n, (hsemi_iter u n).symm⟩
  · refine ⟨L_T * M_G, mul_pos hLT_pos hMG_pos, q, hq_mem, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ n
    rw [hsemi_iter u n]
    exact (hinf_le u n).trans ((mul_le_mul_of_nonneg_left (hq_bound u hu n) hLT_pos.le).trans_eq
      (mul_assoc _ _ _).symm)
  · rintro _ ⟨u, hu, rfl⟩
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun n ↦ (hsemi_iter u n).symm ▸ hinf_le u n)
      (by simpa using (hU_attr u hu).const_mul L_T)

end SupercriticalNeimarkSacker

/-! ### Explicit local-inverse normal-form estimates and subcritical theorem -/

section SubcriticalNeimarkSacker

private noncomputable def conjCLM : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv

private lemma hasFDerivAt_star (u : ℂ) : HasFDerivAt (starRingEnd ℂ) conjCLM u :=
  conjCLM.hasFDerivAt

private lemma nfNormalForm_fderiv_eq (lam c₂₁ u : ℂ) :
    fderiv ℝ (nfNormalForm lam c₂₁) u =
      lam • ContinuousLinearMap.id ℝ ℂ +
        c₂₁ • (u ^ 2 • conjCLM + starRingEnd ℂ u • ((2 * u) • ContinuousLinearMap.id ℝ ℂ)) := by
  have hd1 : HasFDerivAt (fun x : ℂ ↦ lam * x) (lam • ContinuousLinearMap.id ℝ ℂ) u := by
    simpa using (hasFDerivAt_id u).const_mul lam
  have hd2 : HasFDerivAt (fun x : ℂ ↦ c₂₁ * x ^ 2 * starRingEnd ℂ x)
      (c₂₁ • (u ^ 2 • conjCLM +
        starRingEnd ℂ u • ((2 * u) • ContinuousLinearMap.id ℝ ℂ))) u := by
    have hpow := (hasDerivAt_pow 2 u).hasFDerivAt.restrictScalars ℝ
    have hmul := (hpow.fun_mul (hasFDerivAt_star u)).const_mul c₂₁
    have hfn2 : (fun x : ℂ ↦ c₂₁ * x ^ 2 * starRingEnd ℂ x) =
        fun x ↦ c₂₁ * (x ^ 2 * starRingEnd ℂ x) := by ext x; ring
    rw [hfn2]; convert hmul using 1
    ext y; simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hfn : nfNormalForm lam c₂₁ = fun x ↦ lam * x + c₂₁ * x ^ 2 * starRingEnd ℂ x :=
    funext (nfNormalForm_def lam c₂₁)
  rw [hfn, (hd1.fun_add hd2).fderiv]

private lemma norm_nfNormalForm_cubic_op (u : ℂ) :
    ‖u ^ 2 • conjCLM + starRingEnd ℂ u • ((2 * u) • ContinuousLinearMap.id ℝ ℂ)‖ ≤
      3 * ‖u‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  have hcv : ‖conjCLM v‖ = ‖v‖ := Complex.norm_conj v
  calc ‖u ^ 2 * conjCLM v + starRingEnd ℂ u * (2 * u * v)‖
      ≤ ‖u ^ 2 * conjCLM v‖ + ‖starRingEnd ℂ u * (2 * u * v)‖ := norm_add_le _ _
    _ = ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * (2 * ‖u‖ * ‖v‖) := by
        simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_ofNat, hcv]
    _ = 3 * ‖u‖ ^ 2 * ‖v‖ := by ring

private lemma monomial_pq_O4 {k : ℂ} {p q : ℕ} (hpq : 5 ≤ p + q) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖k * w ^ p * (starRingEnd ℂ w) ^ q‖ ≤ ‖k‖ * ‖w‖ ^ 4 ∧
      ‖fderiv ℝ (fun u ↦ k * u ^ p * (starRingEnd ℂ u) ^ q) w‖ ≤
        (p + q : ℝ) * ‖k‖ * ‖w‖ ^ 3 := by
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hpow_le : ∀ {a b : ℕ}, b ≤ a → ‖w‖ ^ a ≤ ‖w‖ ^ b := fun hba ↦
    pow_le_pow_of_le_one hw0 hw hba
  have hval : ‖k * w ^ p * (starRingEnd ℂ w) ^ q‖ ≤ ‖k‖ * ‖w‖ ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (norm_nonneg k)
  refine ⟨hval, ?_⟩
  have hd1 := (hasDerivAt_pow p w).hasFDerivAt.restrictScalars ℝ
  have hd2 : HasFDerivAt (fun u : ℂ ↦ (starRingEnd ℂ u) ^ q)
      (((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1)) • conjCLM) w := by
    have hpowq := (hasDerivAt_pow q (starRingEnd ℂ w)).hasFDerivAt.restrictScalars ℝ
    have hcomp := hpowq.comp w (hasFDerivAt_star w)
    convert hcomp using 1
    · rfl
    · ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]; ring
  have hprod : HasFDerivAt (fun u ↦ k * u ^ p * (starRingEnd ℂ u) ^ q)
      (k • (w ^ p • (((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1)) • conjCLM) +
        (starRingEnd ℂ w) ^ q • (((p : ℂ) * w ^ (p - 1)) • ContinuousLinearMap.id ℝ ℂ))) w := by
    have hmul := (hd1.const_mul k).fun_mul hd2
    have hfn3 : (fun u : ℂ ↦ k * u ^ p * (starRingEnd ℂ u) ^ q) =
        fun u ↦ (k * u ^ p) * (starRingEnd ℂ u) ^ q := by ext u; ring
    rw [hfn3]; convert hmul using 1
    ext v; simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  rw [hprod.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  have ht1 : ‖w ^ p * ((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1) * conjCLM v)‖ ≤
      (q : ℝ) * ‖w‖ ^ 3 * ‖v‖ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_conj, show conjCLM v = starRingEnd ℂ v from rfl, Complex.norm_conj]
      have hexp : p + (q - 1) = p + q - 1 := by omega
      calc ‖w‖ ^ p * ((q : ℝ) * ‖w‖ ^ (q - 1) * ‖v‖)
          = (q : ℝ) * ‖w‖ ^ (p + (q - 1)) * ‖v‖ := by rw [pow_add]; ring
        _ ≤ (q : ℝ) * ‖w‖ ^ 3 * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp ▸ hpow_le (by omega)) (Nat.cast_nonneg _))
              (norm_nonneg v)
  have ht2 : ‖(starRingEnd ℂ w) ^ q * ((p : ℂ) * w ^ (p - 1) * v)‖ ≤
      (p : ℝ) * ‖w‖ ^ 3 * ‖v‖ := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_conj]
      have hexp : q + (p - 1) = p + q - 1 := by omega
      calc ‖w‖ ^ q * ((p : ℝ) * ‖w‖ ^ (p - 1) * ‖v‖)
          = (p : ℝ) * ‖w‖ ^ (q + (p - 1)) * ‖v‖ := by rw [pow_add]; ring
        _ ≤ (p : ℝ) * ‖w‖ ^ 3 * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp ▸ hpow_le (by omega)) (Nat.cast_nonneg _))
              (norm_nonneg v)
  calc ‖k * (w ^ p * ((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1) * conjCLM v) +
        (starRingEnd ℂ w) ^ q * ((p : ℂ) * w ^ (p - 1) * v))‖
      = ‖k‖ * ‖w ^ p * ((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1) * conjCLM v) +
          (starRingEnd ℂ w) ^ q * ((p : ℂ) * w ^ (p - 1) * v)‖ := norm_mul _ _
    _ ≤ ‖k‖ * ((q : ℝ) * ‖w‖ ^ 3 * ‖v‖ + (p : ℝ) * ‖w‖ ^ 3 * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) (norm_nonneg k)
    _ = (p + q : ℝ) * ‖k‖ * ‖w‖ ^ 3 * ‖v‖ := by ring

private lemma invNormalForm_linear_bounds
    {G_tilde Ginv_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁' C₄ C_inv : ℝ}
    (hlam_pos : 0 < ‖lam‖) (hr₁' : 0 < r₁') (hC₄ : 0 ≤ C₄) (hC_inv : 0 ≤ C_inv)
    (hG_diff : ∀ u ∈ Metric.ball (0 : ℂ) r₁', DifferentiableAt ℝ G_tilde u)
    (hG_rem : ∀ u ∈ Metric.ball (0 : ℂ) r₁',
      ‖G_tilde u - nfNormalForm lam c₂₁ u‖ ≤ C₄ * ‖u‖ ^ 4 ∧
      ‖fderiv ℝ (fun x ↦ G_tilde x - nfNormalForm lam c₂₁ x) u‖ ≤ C₄ * ‖u‖ ^ 3)
    (hGinv_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁', DifferentiableAt ℝ Ginv_tilde w)
    (hGinv_bound : ∀ w ∈ Metric.ball (0 : ℂ) r₁', ‖Ginv_tilde w‖ ≤ 3 * C_inv * ‖w‖)
    (hGinv_left : ∀ w ∈ Metric.ball (0 : ℂ) r₁', G_tilde (Ginv_tilde w) = w) :
    let r_b := min (r₁' / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
    let r_a := min r₁' (r_b / (3 * C_inv + 1))
    0 < r_a ∧ r_a ≤ r₁' ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r_a,
        Ginv_tilde w ∈ Metric.ball (0 : ℂ) r₁' ∧
        ‖Ginv_tilde w‖ ≤ (2 * ‖lam⁻¹‖) * ‖w‖ ∧
        ‖fderiv ℝ Ginv_tilde w‖ ≤ 2 * ‖lam⁻¹‖ := by
  set N := nfNormalForm lam c₂₁
  set r_b := min (r₁' / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
  set r_a := min r₁' (r_b / (3 * C_inv + 1))
  have hrb_pos : 0 < r_b :=
    lt_min (by linarith) (lt_min zero_lt_one (div_pos hlam_pos (by positivity)))
  have hrb_r1 : r_b < r₁' := (min_le_left _ _).trans_lt (by linarith)
  have hrb_1 : r_b ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrb_lam : (3 * ‖c₂₁‖ + C₄) * r_b ≤ ‖lam‖ / 2 := by
    have h1 : r_b ≤ ‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (3 * ‖c₂₁‖ + C₄) * r_b ≤
          (3 * ‖c₂₁‖ + C₄ + 1) * (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))) :=
          mul_le_mul (by linarith) h1 hrb_pos.le (by positivity)
      _ = ‖lam‖ / 2 := by field_simp [show 3 * ‖c₂₁‖ + C₄ + 1 ≠ 0 by positivity]
  have hG_lower : ∀ u : ℂ, ‖u‖ ≤ r_b →
      (‖lam‖ / 2) * ‖u‖ ≤ ‖G_tilde u‖ ∧
        ∀ v : ℂ, (‖lam‖ / 2) * ‖v‖ ≤ ‖fderiv ℝ G_tilde u v‖ := fun u hu ↦ by
    have hu_r1 : u ∈ Metric.ball (0 : ℂ) r₁' :=
      Metric.mem_ball.mpr (by simpa [dist_zero_right] using hu.trans_lt hrb_r1)
    have hu1 : ‖u‖ ≤ 1 := hu.trans hrb_1
    have hcoeff : (3 * ‖c₂₁‖ + C₄) * ‖u‖ ^ 2 ≤ ‖lam‖ / 2 :=
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg u]) (by positivity)).trans hrb_lam
    refine ⟨?_, fun v ↦ ?_⟩
    · have heq : lam * u = G_tilde u - (c₂₁ * u ^ 2 * starRingEnd ℂ u + (G_tilde u - N u)) := by
        dsimp [N]; rw [nfNormalForm_def]; ring
      have htri : ‖lam * u‖ ≤ ‖G_tilde u‖ + (‖c₂₁‖ * ‖u‖ ^ 3 + C₄ * ‖u‖ ^ 4) := by
        rw [heq]; grw [norm_sub_le, norm_add_le]; gcongr
        · rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
          linarith [show ‖u‖ ^ 2 * ‖u‖ = ‖u‖ ^ 3 by ring]
        · exact (hG_rem u hu_r1).1
      rw [norm_mul] at htri
      have h1 : C₄ * ‖u‖ ^ 4 ≤ C₄ * ‖u‖ ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega)) hC₄
      have h2 : ‖c₂₁‖ * ‖u‖ ^ 3 ≤ 3 * ‖c₂₁‖ * ‖u‖ ^ 3 := by
        nlinarith [norm_nonneg c₂₁, pow_nonneg (norm_nonneg u) 3]
      have hcoeff3 : (3 * ‖c₂₁‖ + C₄) * ‖u‖ ^ 3 ≤ (‖lam‖ / 2) * ‖u‖ :=
        (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg u)).trans_eq' (by ring)
      linarith [htri, h1, h2, hcoeff3]
    · have hN_fd : fderiv ℝ N u v =
          lam * v + c₂₁ * (2 * u * starRingEnd ℂ u * v + u ^ 2 * starRingEnd ℂ v) := by
        dsimp [N]; rw [nfNormalForm_fderiv_eq]; simp [conjCLM, smul_eq_mul]; ring
      have hR_v : ‖fderiv ℝ G_tilde u v - fderiv ℝ N u v‖ ≤ C₄ * ‖u‖ ^ 3 * ‖v‖ := by
        have hsub : fderiv ℝ G_tilde u - fderiv ℝ N u = fderiv ℝ (fun x ↦ G_tilde x - N x) u :=
          (fderiv_fun_sub (hG_diff u hu_r1) (differentiable_nfNormalForm lam c₂₁ u)).symm
        rw [← sub_apply, hsub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hG_rem u hu_r1).2 (norm_nonneg v))
      have hN_v : ‖fderiv ℝ N u v - lam * v‖ ≤ 3 * ‖c₂₁‖ * ‖u‖ ^ 2 * ‖v‖ := by
        rw [hN_fd, add_sub_cancel_left, norm_mul]
        have hinner : ‖2 * u * starRingEnd ℂ u * v + u ^ 2 * starRingEnd ℂ v‖ ≤
            3 * ‖u‖ ^ 2 * ‖v‖ :=
          (norm_add_le _ _).trans_eq
            (by simp only [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_conj]; ring)
        exact (mul_le_mul_of_nonneg_left hinner (norm_nonneg c₂₁)).trans_eq (by ring)
      have hlamv : ‖lam * v‖ ≤ ‖fderiv ℝ G_tilde u v‖ +
          (‖fderiv ℝ G_tilde u v - fderiv ℝ N u v‖ + ‖fderiv ℝ N u v - lam * v‖) := by
        have heq : lam * v = fderiv ℝ G_tilde u v -
            ((fderiv ℝ G_tilde u v - fderiv ℝ N u v) + (fderiv ℝ N u v - lam * v)) := by ring
        conv_lhs => rw [heq]
        grw [norm_sub_le, norm_add_le]
      rw [norm_mul] at hlamv
      have h1 : C₄ * ‖u‖ ^ 3 * ‖v‖ ≤ C₄ * ‖u‖ ^ 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega)) hC₄) (norm_nonneg v)
      have hcoeffv : (3 * ‖c₂₁‖ + C₄) * ‖u‖ ^ 2 * ‖v‖ ≤ (‖lam‖ / 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)
      linarith [hlamv, hR_v, hN_v, h1, hcoeffv]
  have hra_pos : 0 < r_a := lt_min hr₁' (div_pos hrb_pos (by positivity))
  refine ⟨hra_pos, min_le_left _ _, fun w hw ↦ ?_⟩
  have hw_r1 : w ∈ Metric.ball (0 : ℂ) r₁' := Metric.ball_subset_ball (min_le_left _ _) hw
  have hw_lt : ‖w‖ < r_a := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw
  have hGb_lt : ‖Ginv_tilde w‖ < r_b := calc
    ‖Ginv_tilde w‖ ≤ 3 * C_inv * ‖w‖ := hGinv_bound w hw_r1
    _ ≤ (3 * C_inv + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
    _ < (3 * C_inv + 1) * (r_b / (3 * C_inv + 1)) :=
        mul_lt_mul_of_pos_left (hw_lt.trans_le (min_le_right _ _)) (by positivity)
    _ = r_b := mul_div_cancel₀ r_b (by positivity)
  have hGu_r1 : Ginv_tilde w ∈ Metric.ball (0 : ℂ) r₁' :=
    Metric.mem_ball.mpr (by simpa [dist_zero_right] using hGb_lt.trans hrb_r1)
  obtain ⟨hlow_v, hlow_d⟩ := hG_lower (Ginv_tilde w) hGb_lt.le
  rw [hGinv_left w hw_r1] at hlow_v
  have hval : ‖Ginv_tilde w‖ ≤ (2 * ‖lam⁻¹‖) * ‖w‖ := by
    rw [norm_inv]
    calc ‖Ginv_tilde w‖ = (2 / ‖lam‖) * ((‖lam‖ / 2) * ‖Ginv_tilde w‖) := by
          field_simp [hlam_pos.ne']
      _ ≤ (2 / ‖lam‖) * ‖w‖ := mul_le_mul_of_nonneg_left hlow_v (by positivity)
      _ = 2 * ‖lam‖⁻¹ * ‖w‖ := by ring
  refine ⟨hGu_r1, hval, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_⟩
  have hcomp_eq : (G_tilde ∘ Ginv_tilde) =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_ball.mem_nhds hw_r1] with x hx; exact hGinv_left x hx
  have hchain := ((hG_diff (Ginv_tilde w) hGu_r1).hasFDerivAt.comp w
    (hGinv_diff w hw_r1).hasFDerivAt).fderiv
  have hid_eq : fderiv ℝ G_tilde (Ginv_tilde w) (fderiv ℝ Ginv_tilde w e) = e := by
    have h1 : fderiv ℝ (G_tilde ∘ Ginv_tilde) w = ContinuousLinearMap.id ℝ ℂ := by
      rw [hcomp_eq.fderiv_eq, fderiv_id]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L e) (hchain.symm.trans h1)
  have hd := hlow_d (fderiv ℝ Ginv_tilde w e); rw [hid_eq] at hd
  rw [norm_inv]
  calc ‖fderiv ℝ Ginv_tilde w e‖ = (2 / ‖lam‖) * ((‖lam‖ / 2) * ‖fderiv ℝ Ginv_tilde w e‖) := by
        field_simp [hlam_pos.ne']
    _ ≤ (2 / ‖lam‖) * ‖e‖ := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * ‖lam‖⁻¹ * ‖e‖ := by ring

private noncomputable def invPolyValBound (lam c₂₁ : ℂ) : ℝ :=
  let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  let k₁ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ lam⁻¹)
  let k₂ := c₂₁ * (lam⁻¹ ^ 2 * starRingEnd ℂ c₂₁_inv)
  let k₃ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ lam⁻¹)
  let k₄ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ c₂₁_inv)
  let k₅ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ c₂₁_inv)
  ‖k₁‖ + ‖k₂‖ + ‖k₃‖ + ‖k₄‖ + ‖k₅‖

private noncomputable def invPolyDerBound (lam c₂₁ : ℂ) : ℝ :=
  let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  let k₁ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ lam⁻¹)
  let k₂ := c₂₁ * (lam⁻¹ ^ 2 * starRingEnd ℂ c₂₁_inv)
  let k₃ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ lam⁻¹)
  let k₄ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ c₂₁_inv)
  let k₅ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ c₂₁_inv)
  5 * ‖k₁‖ + 5 * ‖k₂‖ + 7 * ‖k₃‖ + 7 * ‖k₄‖ + 9 * ‖k₅‖

private lemma invPolyValBound_nonneg (lam c₂₁ : ℂ) : 0 ≤ invPolyValBound lam c₂₁ := by
  dsimp [invPolyValBound]; positivity

private lemma invPolyDerBound_nonneg (lam c₂₁ : ℂ) : 0 ≤ invPolyDerBound lam c₂₁ := by
  dsimp [invPolyDerBound]; positivity

private lemma norm_N_inv_residual_explicit {lam c₂₁ : ℂ} (hlam0 : lam ≠ 0) :
    let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
    ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖nfNormalForm lam c₂₁ (nfNormalForm lam⁻¹ c₂₁_inv w) - w‖ ≤
        invPolyValBound lam c₂₁ * ‖w‖ ^ 4 ∧
      ‖fderiv ℝ (fun x ↦ nfNormalForm lam c₂₁ (nfNormalForm lam⁻¹ c₂₁_inv x) - x) w‖ ≤
        invPolyDerBound lam c₂₁ * ‖w‖ ^ 3 := by
  dsimp only [invPolyValBound, invPolyDerBound]
  set c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  set k₁ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ lam⁻¹)
  set k₂ := c₂₁ * (lam⁻¹ ^ 2 * starRingEnd ℂ c₂₁_inv)
  set k₃ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ lam⁻¹)
  set k₄ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ c₂₁_inv)
  set k₅ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ c₂₁_inv)
  have hNNinv_eq : (fun w ↦ nfNormalForm lam c₂₁ (nfNormalForm lam⁻¹ c₂₁_inv w) - w) =
      fun w ↦ (k₁ * w ^ 3 * (starRingEnd ℂ w) ^ 2 + k₂ * w ^ 3 * (starRingEnd ℂ w) ^ 2) +
        (k₃ * w ^ 4 * (starRingEnd ℂ w) ^ 3 + k₄ * w ^ 4 * (starRingEnd ℂ w) ^ 3) +
        k₅ * w ^ 5 * (starRingEnd ℂ w) ^ 4 := by
    ext w; dsimp [k₁, k₂, k₃, k₄, k₅, c₂₁_inv]
    rw [nfNormalForm_def, nfNormalForm_def]
    simp only [map_add, map_mul, map_pow, map_neg, starRingEnd_self_apply]
    have hlam_inv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
    have hlam_cancel : lam * (lam⁻¹ * w) = w := by field_simp [hlam0]
    linear_combination hlam_cancel -
      (lam⁻¹ ^ 2 * w ^ 2 * c₂₁ * starRingEnd ℂ lam⁻¹ * starRingEnd ℂ w) * hlam_inv
  intro w hw
  have b1 := monomial_pq_O4 (k := k₁) (p := 3) (q := 2) (by omega) hw
  have b2 := monomial_pq_O4 (k := k₂) (p := 3) (q := 2) (by omega) hw
  have b3 := monomial_pq_O4 (k := k₃) (p := 4) (q := 3) (by omega) hw
  have b4 := monomial_pq_O4 (k := k₄) (p := 4) (q := 3) (by omega) hw
  have b5 := monomial_pq_O4 (k := k₅) (p := 5) (q := 4) (by omega) hw
  refine ⟨?_, ?_⟩
  · rw [congrFun hNNinv_eq w]
    calc ‖(k₁ * w ^ 3 * (starRingEnd ℂ w) ^ 2 + k₂ * w ^ 3 * (starRingEnd ℂ w) ^ 2) +
          (k₃ * w ^ 4 * (starRingEnd ℂ w) ^ 3 + k₄ * w ^ 4 * (starRingEnd ℂ w) ^ 3) +
          k₅ * w ^ 5 * (starRingEnd ℂ w) ^ 4‖
        ≤ (‖k₁ * w ^ 3 * (starRingEnd ℂ w) ^ 2‖ + ‖k₂ * w ^ 3 * (starRingEnd ℂ w) ^ 2‖) +
          (‖k₃ * w ^ 4 * (starRingEnd ℂ w) ^ 3‖ + ‖k₄ * w ^ 4 * (starRingEnd ℂ w) ^ 3‖) +
          ‖k₅ * w ^ 5 * (starRingEnd ℂ w) ^ 4‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ (‖k₁‖ + ‖k₂‖ + ‖k₃‖ + ‖k₄‖ + ‖k₅‖) * ‖w‖ ^ 4 := by
          linarith [b1.1, b2.1, b3.1, b4.1, b5.1]
  · have hconj_d : Differentiable ℝ (starRingEnd ℂ) := conjCLM.differentiable
    rw [congrArg (fun f ↦ fderiv ℝ f w) hNNinv_eq]
    repeat rw [fderiv_fun_add (by fun_prop) (by fun_prop)]
    calc ‖fderiv ℝ (fun u ↦ k₁ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w +
          fderiv ℝ (fun u ↦ k₂ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w +
          (fderiv ℝ (fun u ↦ k₃ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w +
            fderiv ℝ (fun u ↦ k₄ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w) +
          fderiv ℝ (fun u ↦ k₅ * u ^ 5 * (starRingEnd ℂ u) ^ 4) w‖
        ≤ (‖fderiv ℝ (fun u ↦ k₁ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w‖ +
            ‖fderiv ℝ (fun u ↦ k₂ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w‖) +
          (‖fderiv ℝ (fun u ↦ k₃ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w‖ +
            ‖fderiv ℝ (fun u ↦ k₄ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w‖) +
          ‖fderiv ℝ (fun u ↦ k₅ * u ^ 5 * (starRingEnd ℂ u) ^ 4) w‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ (5 * ‖k₁‖ + 5 * ‖k₂‖ + 7 * ‖k₃‖ + 7 * ‖k₄‖ + 9 * ‖k₅‖) * ‖w‖ ^ 3 := by
          norm_num at b1 b2 b3 b4 b5; linarith [b1.2, b2.2, b3.2, b4.2, b5.2]

private lemma invNormalForm_estimates_explicit
    {G_tilde Ginv_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁' C₄ C_inv : ℝ}
    (hlam_pos : 0 < ‖lam‖) (hr₁' : 0 < r₁') (hC₄ : 0 ≤ C₄) (hC_inv : 0 ≤ C_inv)
    (hG_diff : ∀ u ∈ Metric.ball (0 : ℂ) r₁', DifferentiableAt ℝ G_tilde u)
    (hG_rem : ∀ u ∈ Metric.ball (0 : ℂ) r₁',
      ‖G_tilde u - nfNormalForm lam c₂₁ u‖ ≤ C₄ * ‖u‖ ^ 4 ∧
      ‖fderiv ℝ (fun x ↦ G_tilde x - nfNormalForm lam c₂₁ x) u‖ ≤ C₄ * ‖u‖ ^ 3)
    (hGinv_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁', DifferentiableAt ℝ Ginv_tilde w)
    (hGinv_bound : ∀ w ∈ Metric.ball (0 : ℂ) r₁', ‖Ginv_tilde w‖ ≤ 3 * C_inv * ‖w‖)
    (hGinv_left : ∀ w ∈ Metric.ball (0 : ℂ) r₁', G_tilde (Ginv_tilde w) = w) :
    let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
    let M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖
    let r_b := min (r₁' / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
    let r_a := min r₁' (r_b / (3 * C_inv + 1))
    let r₂ := min r_a (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1))))
    let C_poly := invPolyValBound lam c₂₁
    let C_poly_d := invPolyDerBound lam c₂₁
    let C_val := (2 / ‖lam‖) * (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4)
    let C_der := (2 / ‖lam‖) * (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
      6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val)
    let C₄_inv := max C_val C_der
    0 < r₂ ∧ r₂ ≤ r₁' ∧ 0 ≤ C₄_inv ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r₂,
        ‖Ginv_tilde w - nfNormalForm lam⁻¹ c₂₁_inv w‖ ≤ C₄_inv * ‖w‖ ^ 4 ∧
        ‖fderiv ℝ (fun x ↦ Ginv_tilde x - nfNormalForm lam⁻¹ c₂₁_inv x) w‖ ≤ C₄_inv * ‖w‖ ^ 3 := by
  dsimp only
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  set c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  set N := nfNormalForm lam c₂₁; set N_inv := nfNormalForm lam⁻¹ c₂₁_inv
  set M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖
  set r_b := min (r₁' / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
  set r_a := min r₁' (r_b / (3 * C_inv + 1))
  set r₂ := min r_a (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1))))
  set C_poly := invPolyValBound lam c₂₁
  set C_poly_d := invPolyDerBound lam c₂₁
  set C_val := (2 / ‖lam‖) * (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4)
  set C_der := (2 / ‖lam‖) * (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
    6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val)
  obtain ⟨hra_pos, hra_r1, hGinv_lin⟩ := invNormalForm_linear_bounds
    hlam_pos hr₁' hC₄ hC_inv hG_diff hG_rem hGinv_diff hGinv_bound hGinv_left
  have hCp0 : 0 ≤ C_poly := invPolyValBound_nonneg lam c₂₁
  have hCpd0 : 0 ≤ C_poly_d := invPolyDerBound_nonneg lam c₂₁
  have hNNinv_b := norm_N_inv_residual_explicit (c₂₁ := c₂₁) hlam0
  have hr₂_pos : 0 < r₂ := lt_min hra_pos (lt_min zero_lt_one (div_pos hlam_pos (by positivity)))
  have hr₂_ra : r₂ ≤ r_a := min_le_left _ _
  have hr₂_r1 : r₂ ≤ r₁' := hr₂_ra.trans hra_r1
  have hr₂_1 : r₂ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂_lam : 3 * ‖c₂₁‖ * M_1 ^ 2 * r₂ ≤ ‖lam‖ / 2 := by
    have h1 : r₂ ≤ ‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc 3 * ‖c₂₁‖ * M_1 ^ 2 * r₂ ≤
          (3 * ‖c₂₁‖ * M_1 ^ 2 + 1) * (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1))) :=
          mul_le_mul (by linarith) h1 hr₂_pos.le (by positivity)
      _ = ‖lam‖ / 2 := by field_simp [show 3 * ‖c₂₁‖ * M_1 ^ 2 + 1 ≠ 0 by positivity]
  refine ⟨hr₂_pos, hr₂_r1, le_max_of_le_left (by positivity), fun w hw ↦ ?_⟩
  have hw_ra : w ∈ Metric.ball (0 : ℂ) r_a := Metric.ball_subset_ball hr₂_ra hw
  have hw_r1 : w ∈ Metric.ball (0 : ℂ) r₁' := Metric.ball_subset_ball hr₂_r1 hw
  have hw_lt_r2 : ‖w‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hw1 : ‖w‖ ≤ 1 := hw_lt_r2.le.trans hr₂_1
  obtain ⟨hGi_r1, hGi_v, hGi_d⟩ := hGinv_lin w hw_ra
  have hNi_v : ‖N_inv w‖ ≤ (‖lam⁻¹‖ + ‖c₂₁_inv‖) * ‖w‖ := by
    dsimp [N_inv]; rw [nfNormalForm_def]
    calc ‖lam⁻¹ * w + c₂₁_inv * w ^ 2 * starRingEnd ℂ w‖
        ≤ ‖lam⁻¹‖ * ‖w‖ + ‖c₂₁_inv‖ * ‖w‖ ^ 2 * ‖w‖ := (norm_add_le _ _).trans (by simp [norm_pow])
      _ ≤ ‖lam⁻¹‖ * ‖w‖ + ‖c₂₁_inv‖ * 1 * ‖w‖ := by gcongr; exact pow_le_one₀ (norm_nonneg w) hw1
      _ = (‖lam⁻¹‖ + ‖c₂₁_inv‖) * ‖w‖ := by ring
  have hGi_M1 : ‖Ginv_tilde w‖ ≤ M_1 * ‖w‖ := hGi_v.trans
    (mul_le_mul_of_nonneg_right (by dsimp [M_1]; linarith [norm_nonneg c₂₁_inv]) (norm_nonneg w))
  have hNi_M1 : ‖N_inv w‖ ≤ M_1 * ‖w‖ := hNi_v.trans
    (mul_le_mul_of_nonneg_right (by dsimp [M_1]; linarith [norm_nonneg lam⁻¹]) (norm_nonneg w))
  have hcubic_diff : ∀ u₁ u₂ : ℂ, ‖u₁‖ ≤ M_1 * ‖w‖ → ‖u₂‖ ≤ M_1 * ‖w‖ →
      ‖u₁ ^ 2 * starRingEnd ℂ u₁ - u₂ ^ 2 * starRingEnd ℂ u₂‖ ≤
        3 * M_1 ^ 2 * ‖w‖ ^ 2 * ‖u₁ - u₂‖ := fun u₁ u₂ hu₁ hu₂ ↦ by
    rw [show u₁ ^ 2 * starRingEnd ℂ u₁ - u₂ ^ 2 * starRingEnd ℂ u₂ =
        (u₁ - u₂) * (u₁ * starRingEnd ℂ u₁ + u₂ * starRingEnd ℂ u₁) +
          u₂ ^ 2 * starRingEnd ℂ (u₁ - u₂) by rw [map_sub]; ring]
    calc ‖(u₁ - u₂) * (u₁ * starRingEnd ℂ u₁ + u₂ * starRingEnd ℂ u₁) +
          u₂ ^ 2 * starRingEnd ℂ (u₁ - u₂)‖
        ≤ ‖u₁ - u₂‖ * (‖u₁‖ * ‖u₁‖ + ‖u₂‖ * ‖u₁‖) + ‖u₂‖ ^ 2 * ‖u₁ - u₂‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · have h1 := norm_add_le (u₁ * starRingEnd ℂ u₁) (u₂ * starRingEnd ℂ u₁)
            simp only [norm_mul, Complex.norm_conj] at h1 ⊢
            exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          · simp only [norm_mul, norm_pow, Complex.norm_conj]; rfl
      _ ≤ ‖u₁ - u₂‖ * ((M_1 * ‖w‖) * (M_1 * ‖w‖) + (M_1 * ‖w‖) * (M_1 * ‖w‖)) +
            (M_1 * ‖w‖) ^ 2 * ‖u₁ - u₂‖ := by gcongr
      _ = 3 * M_1 ^ 2 * ‖w‖ ^ 2 * ‖u₁ - u₂‖ := by ring
  have hw2_lam : 3 * ‖c₂₁‖ * M_1 ^ 2 * ‖w‖ ^ 2 ≤ ‖lam‖ / 2 := (mul_le_mul_of_nonneg_left
    (by nlinarith [norm_nonneg w, hw_lt_r2]) (by positivity)).trans hr₂_lam
  have hval_res : ‖Ginv_tilde w - N_inv w‖ ≤ C_val * ‖w‖ ^ 4 := by
    have heq : lam * (Ginv_tilde w - N_inv w) =
        -(N (N_inv w) - w) - (G_tilde (Ginv_tilde w) - N (Ginv_tilde w)) -
          c₂₁ * ((Ginv_tilde w) ^ 2 * starRingEnd ℂ (Ginv_tilde w) -
            (N_inv w) ^ 2 * starRingEnd ℂ (N_inv w)) := by
      have hg0 : G_tilde (Ginv_tilde w) = w := hGinv_left w hw_r1
      dsimp [N]; rw [nfNormalForm_def, nfNormalForm_def]; linear_combination hg0
    have htri : ‖lam‖ * ‖Ginv_tilde w - N_inv w‖ ≤
        ‖N (N_inv w) - w‖ + ‖G_tilde (Ginv_tilde w) - N (Ginv_tilde w)‖ +
          ‖c₂₁‖ * (3 * M_1 ^ 2 * ‖w‖ ^ 2 * ‖Ginv_tilde w - N_inv w‖) := by
      rw [← norm_mul, heq]; grw [norm_sub_le, norm_sub_le]
      rw [norm_neg, norm_mul]; gcongr; exact hcubic_diff _ _ hGi_M1 hNi_M1
    have hGR : ‖G_tilde (Ginv_tilde w) - N (Ginv_tilde w)‖ ≤ C₄ * (2 * ‖lam⁻¹‖) ^ 4 * ‖w‖ ^ 4 :=
      ((hG_rem (Ginv_tilde w) hGi_r1).1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGi_v 4) hC₄)).trans_eq
        (by ring)
    have hhalf : (‖lam‖ / 2) * ‖Ginv_tilde w - N_inv w‖ ≤
        (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4) * ‖w‖ ^ 4 := by
      have hp1 := (hNNinv_b w hw1).1; nlinarith [norm_nonneg (Ginv_tilde w - N_inv w)]
    calc ‖Ginv_tilde w - N_inv w‖
        = (2 / ‖lam‖) * ((‖lam‖ / 2) * ‖Ginv_tilde w - N_inv w‖) := by field_simp [hlam_pos.ne']
      _ ≤ (2 / ‖lam‖) * ((C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4) * ‖w‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = C_val * ‖w‖ ^ 4 := by dsimp [C_val]; ring
  refine ⟨hval_res.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg w) 4)), ?_⟩
  have hdiff_id :
      (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) =ᶠ[𝓝 w] fun x ↦ -(N (N_inv x) - x) := by
    filter_upwards [isOpen_ball.mem_nhds hw_r1] with x hx; rw [hGinv_left x hx]; ring
  have hN_diff := differentiable_nfNormalForm lam c₂₁
  have hNinv_diff := differentiable_nfNormalForm lam⁻¹ c₂₁_inv
  have hfd_lhs : fderiv ℝ (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) w =
      (fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp (fderiv ℝ Ginv_tilde w) +
        (fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w) +
        (fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w - fderiv ℝ N_inv w) := by
    have h1 := ((hG_diff (Ginv_tilde w) hGi_r1).hasFDerivAt.comp w
      (hGinv_diff w hw_r1).hasFDerivAt).fderiv
    have h2 := ((hN_diff (N_inv w)).hasFDerivAt.comp w (hNinv_diff w).hasFDerivAt).fderiv
    have h3 : fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w) =
        fderiv ℝ G_tilde (Ginv_tilde w) - fderiv ℝ N (Ginv_tilde w) :=
      fderiv_fun_sub (hG_diff (Ginv_tilde w) hGi_r1) (hN_diff (Ginv_tilde w))
    have hsub_fn : (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) =
        fun x ↦ (G_tilde ∘ Ginv_tilde) x - (N ∘ N_inv) x := rfl
    rw [hsub_fn, fderiv_fun_sub ((hG_diff (Ginv_tilde w) hGi_r1).comp w (hGinv_diff w hw_r1))
      ((hN_diff.comp hNinv_diff).differentiableAt (x := w))]
    dsimp [N, N_inv] at h2 ⊢; rw [h1, h2, h3]
    ext v; simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]; ring
  have hfd_rhs : fderiv ℝ (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) w =
      -fderiv ℝ (fun x ↦ N (N_inv x) - x) w := by rw [hdiff_id.fderiv_eq, fderiv_fun_neg]
  have hDN_lip : ‖fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)‖ ≤
      6 * ‖c₂₁‖ * M_1 * ‖w‖ * ‖Ginv_tilde w - N_inv w‖ := by
    dsimp [N]
    rw [nfNormalForm_fderiv_eq, nfNormalForm_fderiv_eq, add_sub_add_left_eq_sub, ← smul_sub]
    refine (norm_smul_le c₂₁ _).trans ?_
    have hdiff_op : ‖((Ginv_tilde w) ^ 2 • conjCLM +
          starRingEnd ℂ (Ginv_tilde w) • ((2 * Ginv_tilde w) • ContinuousLinearMap.id ℝ ℂ)) -
        ((N_inv w) ^ 2 • conjCLM +
          starRingEnd ℂ (N_inv w) • ((2 * N_inv w) • ContinuousLinearMap.id ℝ ℂ))‖ ≤
        6 * M_1 * ‖w‖ * ‖Ginv_tilde w - N_inv w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [show ((Ginv_tilde w) ^ 2 * conjCLM v +
            starRingEnd ℂ (Ginv_tilde w) * (2 * Ginv_tilde w * v)) -
          ((N_inv w) ^ 2 * conjCLM v + starRingEnd ℂ (N_inv w) * (2 * N_inv w * v)) =
          (Ginv_tilde w - N_inv w) * (Ginv_tilde w + N_inv w) * conjCLM v +
            2 * ((starRingEnd ℂ (Ginv_tilde w - N_inv w)) * Ginv_tilde w +
              starRingEnd ℂ (N_inv w) * (Ginv_tilde w - N_inv w)) * v by rw [map_sub]; ring]
      calc ‖(Ginv_tilde w - N_inv w) * (Ginv_tilde w + N_inv w) * conjCLM v +
            2 * ((starRingEnd ℂ (Ginv_tilde w - N_inv w)) * Ginv_tilde w +
              starRingEnd ℂ (N_inv w) * (Ginv_tilde w - N_inv w)) * v‖
          ≤ ‖Ginv_tilde w - N_inv w‖ * (‖Ginv_tilde w‖ + ‖N_inv w‖) * ‖v‖ +
              2 * (‖Ginv_tilde w - N_inv w‖ * ‖Ginv_tilde w‖ +
                ‖N_inv w‖ * ‖Ginv_tilde w - N_inv w‖) * ‖v‖ := by
              have hcv : ‖conjCLM v‖ = ‖v‖ := Complex.norm_conj v
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · simp only [norm_mul, hcv]; gcongr; exact norm_add_le _ _
              · have h1 := norm_add_le (starRingEnd ℂ (Ginv_tilde w - N_inv w) * Ginv_tilde w)
                  (starRingEnd ℂ (N_inv w) * (Ginv_tilde w - N_inv w))
                simp only [norm_mul, Complex.norm_ofNat, Complex.norm_conj] at h1 ⊢
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg v)
        _ ≤ ‖Ginv_tilde w - N_inv w‖ * (M_1 * ‖w‖ + M_1 * ‖w‖) * ‖v‖ +
              2 * (‖Ginv_tilde w - N_inv w‖ * (M_1 * ‖w‖) +
                (M_1 * ‖w‖) * ‖Ginv_tilde w - N_inv w‖) * ‖v‖ := by gcongr
        _ = 6 * M_1 * ‖w‖ * ‖Ginv_tilde w - N_inv w‖ * ‖v‖ := by ring
    exact (mul_le_mul_of_nonneg_left hdiff_op (norm_nonneg c₂₁)).trans_eq (by ring)
  have hDN_tail : ‖fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ‖ ≤
      3 * ‖c₂₁‖ * M_1 ^ 2 * ‖w‖ ^ 2 := by
    dsimp [N]; rw [nfNormalForm_fderiv_eq, add_sub_cancel_left]
    calc ‖c₂₁ • ((N_inv w) ^ 2 • conjCLM +
            starRingEnd ℂ (N_inv w) • ((2 * N_inv w) • ContinuousLinearMap.id ℝ ℂ))‖
        ≤ ‖c₂₁‖ * (3 * ‖N_inv w‖ ^ 2) := (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_nfNormalForm_cubic_op _) (norm_nonneg c₂₁))
      _ ≤ ‖c₂₁‖ * (3 * (M_1 * ‖w‖) ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNi_M1 2) (by norm_num))
          (norm_nonneg c₂₁)
      _ = 3 * ‖c₂₁‖ * M_1 ^ 2 * ‖w‖ ^ 2 := by ring
  set D_diff := fderiv ℝ Ginv_tilde w - fderiv ℝ N_inv w
  have hD_eq : lam • D_diff = -fderiv ℝ (fun x ↦ N (N_inv x) - x) w -
      (fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp (fderiv ℝ Ginv_tilde w) -
      (fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w) -
      (fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ).comp D_diff := by
    have h1 := hfd_rhs.symm.trans hfd_lhs
    ext v; have h1v := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) h1
    simp only [neg_apply, add_apply,
      sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1v ⊢
    linear_combination -h1v
  have hterm_R : ‖(fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp
      (fderiv ℝ Ginv_tilde w)‖ ≤ C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) * ‖w‖ ^ 3 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hG_rem (Ginv_tilde w) hGi_r1).2 hGi_d (norm_nonneg _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hGi_v 3) hC₄) (by positivity)).trans_eq (by ring)))
  have hterm_Nlip : ‖(fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp
      (fderiv ℝ Ginv_tilde w)‖ ≤
      6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val * ‖w‖ ^ 3 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hw53 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg w) hw1 (by omega)
    calc ‖fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)‖ * ‖fderiv ℝ Ginv_tilde w‖
        ≤ (6 * ‖c₂₁‖ * M_1 * ‖w‖ * (C_val * ‖w‖ ^ 4)) * (2 * ‖lam⁻¹‖) := mul_le_mul
          (hDN_lip.trans (mul_le_mul_of_nonneg_left hval_res (by positivity)))
          hGi_d (norm_nonneg _) (by positivity)
      _ = (6 * ‖c₂₁‖ * M_1 * C_val) * (2 * ‖lam⁻¹‖) * ‖w‖ ^ 5 := by ring
      _ ≤ (6 * ‖c₂₁‖ * M_1 * C_val) * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * ‖w‖ ^ 3 := mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg lam⁻¹, norm_nonneg c₂₁_inv])
            (by positivity)) hw53 (by positivity) (by positivity)
      _ = 6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val * ‖w‖ ^ 3 := by ring
  have hterm_tail : ‖(fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ).comp D_diff‖ ≤
      (‖lam‖ / 2) * ‖D_diff‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hDN_tail.trans hw2_lam) (norm_nonneg D_diff))
  have hhalf_d : (‖lam‖ / 2) * ‖D_diff‖ ≤ (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
      6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val) * ‖w‖ ^ 3 := by
    have htri : ‖lam‖ * ‖D_diff‖ ≤ ‖fderiv ℝ (fun x ↦ N (N_inv x) - x) w‖ +
        ‖(fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp (fderiv ℝ Ginv_tilde w)‖ +
        ‖(fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w)‖ +
        ‖(fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ).comp D_diff‖ := by
      rw [← norm_smul, hD_eq]; grw [norm_sub_le, norm_sub_le, norm_sub_le, norm_neg]
    linarith [(hNNinv_b w hw1).2, hterm_R, hterm_Nlip, hterm_tail]
  have hder_le : ‖D_diff‖ ≤ C_der * ‖w‖ ^ 3 :=
    ((mul_le_mul_of_nonneg_left hhalf_d (by positivity : 0 ≤ 2 / ‖lam‖)).trans_eq'
      (by field_simp [hlam_pos.ne'])).trans_eq (by dsimp [C_der]; ring)
  rw [fderiv_fun_sub (hGinv_diff w hw_r1) (hNinv_diff w)]
  exact hder_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg w) 3))

/-- Explicit closed-form local-inverse normal-form ball radius $r_2 > 0$ depending only on the
normal-form coefficients, domain radius $r_0$, remainder constant $C_G$, and local-inverse
growth constant $C_{\mathrm{inv}}$. -/
@[expose] public noncomputable def invNormalFormRadius
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G C_inv : ℝ) : ℝ :=
  let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
  let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  let r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
  let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  let H_nf := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
  let ρ' := min (1 : ℝ) (1 / (48 * H_nf + 2))
  let r₁' := min r₁ (min (r₀ / (3 * (C_inv + 1))) (ρ' / (12 * (C_inv + 1))))
  let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  let M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖
  let r_b := min (r₁' / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
  let r_a := min r₁' (r_b / (3 * C_inv + 1))
  min r_a (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1))))

/-- Definitional expansion of `PaperLib.Dynamics.invNormalFormRadius`. -/
public theorem invNormalFormRadius_def
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G C_inv : ℝ) :
    invNormalFormRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G C_inv =
      let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
      let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
      let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
      let r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
      let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
      let H_nf := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
      let ρ' := min (1 : ℝ) (1 / (48 * H_nf + 2))
      let r₁' := min r₁ (min (r₀ / (3 * (C_inv + 1))) (ρ' / (12 * (C_inv + 1))))
      let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
      let M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖
      let r_b := min (r₁' / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
      let r_a := min r₁' (r_b / (3 * C_inv + 1))
      min r_a (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1)))) := rfl

/-- Strict positivity of `PaperLib.Dynamics.invNormalFormRadius` for `0 < ‖lam‖`, `0 < r₀`,
`0 ≤ C_G`, and `0 ≤ C_inv`. -/
public theorem invNormalFormRadius_pos
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {r₀ C_G C_inv : ℝ}
    (hlam_pos : 0 < ‖lam‖) (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) (hC_inv : 0 ≤ C_inv) :
    0 < invNormalFormRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G C_inv := by
  dsimp [invNormalFormRadius]
  have hr₁ : 0 < nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G :=
    nfConjugacyRadius_pos_aux lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hr₀ hC_G
  have hC₄ : 0 ≤ nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G :=
    nfConjugacyConst_nonneg_aux lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hC_G
  positivity

/-- Explicit closed-form local-inverse normal-form quartic/cubic remainder constant
$C_{4,\mathrm{inv}} \ge 0$. -/
@[expose] public noncomputable def invNormalFormConst
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (C_G : ℝ) : ℝ :=
  let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  let k₁ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ lam⁻¹)
  let k₂ := c₂₁ * (lam⁻¹ ^ 2 * starRingEnd ℂ c₂₁_inv)
  let k₃ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ lam⁻¹)
  let k₄ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ c₂₁_inv)
  let k₅ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ c₂₁_inv)
  let C_poly := ‖k₁‖ + ‖k₂‖ + ‖k₃‖ + ‖k₄‖ + ‖k₅‖
  let C_poly_d := 5 * ‖k₁‖ + 5 * ‖k₂‖ + 7 * ‖k₃‖ + 7 * ‖k₄‖ + 9 * ‖k₅‖
  let M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖
  let C_val := (2 / ‖lam‖) * (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4)
  let C_der := (2 / ‖lam‖) * (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
    6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val)
  max C_val C_der

/-- Definitional expansion of `PaperLib.Dynamics.invNormalFormConst`. -/
public theorem invNormalFormConst_def
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (C_G : ℝ) :
    invNormalFormConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G =
      let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
      let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
      let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
      let k₁ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ lam⁻¹)
      let k₂ := c₂₁ * (lam⁻¹ ^ 2 * starRingEnd ℂ c₂₁_inv)
      let k₃ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ lam⁻¹)
      let k₄ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ c₂₁_inv)
      let k₅ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ c₂₁_inv)
      let C_poly := ‖k₁‖ + ‖k₂‖ + ‖k₃‖ + ‖k₄‖ + ‖k₅‖
      let C_poly_d := 5 * ‖k₁‖ + 5 * ‖k₂‖ + 7 * ‖k₃‖ + 7 * ‖k₄‖ + 9 * ‖k₅‖
      let M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖
      let C_val := (2 / ‖lam‖) * (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4)
      let C_der := (2 / ‖lam‖) * (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
        6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val)
      max C_val C_der := rfl

/-- Non-negativity of `PaperLib.Dynamics.invNormalFormConst` for `0 ≤ C_G`. -/
public theorem invNormalFormConst_nonneg
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {C_G : ℝ} (hC_G : 0 ≤ C_G) :
    0 ≤ invNormalFormConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G := by
  dsimp [invNormalFormConst]
  have hC₄ : 0 ≤ nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G :=
    nfConjugacyConst_nonneg_aux lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hC_G
  exact le_max_of_le_left (by positivity)

/-- Explicit subcritical bifurcation threshold $\delta_{0,\mathrm{sub}} > 0$ for
`PaperLib.Dynamics.exists_neimarkSacker_invariantCircle_subcritical`. -/
@[expose] public noncomputable def neimarkSackerSubcriticalThreshold
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G L₀ C_inv : ℝ) : ℝ :=
  let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  let r₂ := invNormalFormRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G C_inv
  let C₄_inv := invNormalFormConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  neimarkSackerThreshold lam⁻¹ 0 0 0 0 c₂₁_inv 0 0 r₂ C₄_inv L₀

/-- Definitional expansion of `PaperLib.Dynamics.neimarkSackerSubcriticalThreshold`. -/
public theorem neimarkSackerSubcriticalThreshold_def
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G L₀ C_inv : ℝ) :
    neimarkSackerSubcriticalThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ C_inv =
      let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
      let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
      let r₂ := invNormalFormRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G C_inv
      let C₄_inv := invNormalFormConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
      neimarkSackerThreshold lam⁻¹ 0 0 0 0 c₂₁_inv 0 0 r₂ C₄_inv L₀ := rfl

/-- Non-negativity of the subcritical bifurcation threshold. -/
@[simp] public theorem neimarkSackerSubcriticalThreshold_nonneg
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G L₀ C_inv : ℝ) :
    0 ≤ neimarkSackerSubcriticalThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ C_inv := by
  dsimp [neimarkSackerSubcriticalThreshold]
  exact neimarkSackerThreshold_nonneg _ _ _ _ _ _ _ _ _ _ _

/-- Strict positivity of the subcritical bifurcation threshold for `0 < ‖lam‖`, `0 < r₀`,
`0 ≤ C_G`, `0 < L₀`, and `0 ≤ C_inv`. -/
public theorem neimarkSackerSubcriticalThreshold_pos
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {r₀ C_G L₀ C_inv : ℝ}
    (hlam_pos : 0 < ‖lam‖) (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) (hL₀ : 0 < L₀)
    (hC_inv : 0 ≤ C_inv) :
    0 < neimarkSackerSubcriticalThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ C_inv := by
  dsimp [neimarkSackerSubcriticalThreshold]
  exact neimarkSackerThreshold_pos _ _ _ _ _ _ _ _
    (invNormalFormRadius_pos lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hlam_pos hr₀ hC_G hC_inv)
    (invNormalFormConst_nonneg lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ hC_G) hL₀

/-- **Subcritical Planar Neimark–Sacker Invariant Circle Theorem**: if $\lambda$ is non-resonant,
$\mathrm{Re}(c_{21}/\lambda) \ge L_0 > 0$, $0 < \|\lambda\| < 1$ satisfies
$\|\lambda^{-1}\| - 1 < \delta_{0,\mathrm{sub}}$, and $F_{\mathrm{inv}} : \mathbb{C} \to
\mathbb{C}$ is a differentiable right inverse of $F$ near $z_0$ ($F(F_{\mathrm{inv}}(z)) = z$
and $\|T^{-1}(F_{\mathrm{inv}}(z_0 + T z) - z_0)\| \le C_{\mathrm{inv}}\|z\|$ for
$z \in B(0, r_0)$), then $F$ admits a compact strictly $F$-invariant embedded topological circle
$\mathcal{C} \subset (z_0 + T(B(0, r_0))) \setminus \{z_0\}$ ($F(\mathcal{C}) = \mathcal{C}$)
and an open neighborhood $\mathcal{U} \subseteq z_0 + T(B(0, r_0))$ containing $\mathcal{C}$
that is positively invariant and locally exponentially attracting for $F_{\mathrm{inv}}$
($\mathrm{dist}(F_{\mathrm{inv}}^n(z), \mathcal{C}) \le M q^n \to 0$). -/
public theorem exists_neimarkSacker_invariantCircle_subcritical
    (T : ℂ ≃L[ℝ] ℂ) {F Finv : ℂ → ℂ} {z₀ lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ}
    {r₀ C_G L₀ C_inv : ℝ}
    (hres : IsNonresonantNormalForm lam)
    (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G) (hL₀ : 0 < L₀) (hC_inv : 0 ≤ C_inv)
    (hlyap : L₀ ≤ (nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ / lam).re)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt1 : ‖lam‖ < 1)
    (hlam_hi : ‖lam⁻¹‖ - 1 <
      neimarkSackerSubcriticalThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
        r₀ C_G L₀ C_inv)
    (hG_diff : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      DifferentiableAt ℝ (fun u ↦ T.symm (F (z₀ + T u) - z₀)) z)
    (hG_rem : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      let G := fun u ↦ T.symm (F (z₀ + T u) - z₀)
      let P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      ‖G z - P z‖ ≤ C_G * ‖z‖ ^ 4 ∧
        ‖fderiv ℝ G z - fderiv ℝ P z‖ ≤ C_G * ‖z‖ ^ 3)
    (hGinv_diff : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      DifferentiableAt ℝ (fun u ↦ T.symm (Finv (z₀ + T u) - z₀)) z)
    (hGinv_lip : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖T.symm (Finv (z₀ + T z) - z₀)‖ ≤ C_inv * ‖z‖)
    (hFinv_right : ∀ z ∈ Metric.ball (0 : ℂ) r₀, F (Finv (z₀ + T z)) = z₀ + T z) :
    ∃ C U : Set ℂ,
      C ⊆ (fun z ↦ z₀ + T z) '' Metric.ball (0 : ℂ) r₀ ∧
      U ⊆ (fun z ↦ z₀ + T z) '' Metric.ball (0 : ℂ) r₀ ∧
      IsOpen U ∧ C ⊆ U ∧ z₀ ∉ C ∧ IsCompact C ∧ Nonempty (Circle ≃ₜ C) ∧
      F '' C = C ∧
      (∀ z ∈ U, ∀ n : ℕ, Finv^[n] z ∈ U) ∧
      (∃ M > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ U, ∀ n : ℕ,
        Metric.infDist (Finv^[n] z) C ≤ M * q ^ n) ∧
      ∀ z ∈ U, Filter.Tendsto (fun n ↦ Metric.infDist (Finv^[n] z) C) Filter.atTop (𝓝 0) := by
  set G : ℂ → ℂ := fun u ↦ T.symm (F (z₀ + T u) - z₀)
  set Ginv : ℂ → ℂ := fun u ↦ T.symm (Finv (z₀ + T u) - z₀)
  set h₂₀ := nfH20 lam g₂₀; set h₁₁ := nfH11 lam g₁₁; set h₀₂ := nfH02 lam g₀₂
  set h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; set h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  set h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; set c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  set Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
  set r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
  set C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  obtain ⟨Ψ, hr₁_pos, hC₄_nonneg, hΨΦ, hΦΨ, hGtilde_diff, hGtilde_rem⟩ :=
    exists_normalForm_conjugacy_estimates hres hr₀ hC_G hG_diff hG_rem
  set H_nf := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
  have hHnf0 : 0 ≤ H_nf := by dsimp [H_nf]; positivity
  have hHnf_b : ‖h₂₀‖ ≤ H_nf ∧ ‖h₁₁‖ ≤ H_nf ∧ ‖h₀₂‖ ≤ H_nf ∧
      ‖h₃₀‖ ≤ H_nf ∧ ‖h₁₂‖ ≤ H_nf ∧ ‖h₀₃‖ ≤ H_nf := by
    dsimp [H_nf]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [norm_nonneg h₂₀, norm_nonneg h₁₁, norm_nonneg h₀₂,
        norm_nonneg h₃₀, norm_nonneg h₁₂, norm_nonneg h₀₃]
  obtain ⟨Ψ', hρ'_pos, _, hV_open, hΦ_inj, hcb_sub, hΨ'Φ, hΦΨ', hΨ'_cont, hΦ_bilip,
    hΨ'_lip, hΨ'_diff, _⟩ :=
    nfConjugacy_localInverse_estimates h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ hHnf0
      hHnf_b.1 hHnf_b.2.1 hHnf_b.2.2.1 hHnf_b.2.2.2.1 hHnf_b.2.2.2.2.1 hHnf_b.2.2.2.2.2
  set ρ' := min (1 : ℝ) (1 / (48 * H_nf + 2))
  have hr₁_le_ρ' : r₁ ≤ ρ' := by have : r₁ ≤ ρ' / 2 := min_le_left _ _; linarith
  have hΦ0 : Φ 0 = 0 := by simp [Φ, nfConjugacy_def]
  set r₁' := min r₁ (min (r₀ / (3 * (C_inv + 1))) (ρ' / (12 * (C_inv + 1))))
  have hr₁'_pos : 0 < r₁' :=
    lt_min hr₁_pos (lt_min (div_pos hr₀ (by positivity)) (div_pos hρ'_pos (by positivity)))
  have hr₁'_le_r1 : r₁' ≤ r₁ := min_le_left _ _
  have hr₁'_le_ρ' : r₁' ≤ ρ' := hr₁'_le_r1.trans hr₁_le_ρ'
  have hΦ_norm : ∀ w ∈ Metric.ball (0 : ℂ) r₁', ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := fun w hw ↦ by
    have hw_ρ' : w ∈ Metric.ball (0 : ℂ) ρ' := Metric.ball_subset_ball hr₁'_le_ρ' hw
    simpa [hΦ0] using (hΦ_bilip w hw_ρ' 0 (Metric.mem_ball_self hρ'_pos)).2
  have hΦ_in_r0 : ∀ w ∈ Metric.ball (0 : ℂ) r₁', Φ w ∈ Metric.ball (0 : ℂ) r₀ := fun w hw ↦ by
    have hw_lt : ‖w‖ < r₁' := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hr1'_r0 : r₁' ≤ r₀ / (3 * (C_inv + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := hΦ_norm w hw
      _ < (3 / 2 : ℝ) * (r₀ / (3 * (C_inv + 1))) := by gcongr; exact hw_lt.trans_le hr1'_r0
      _ ≤ r₀ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hr₀, hC_inv]
  have hGinv_Φ_cb : ∀ w ∈ Metric.ball (0 : ℂ) r₁',
      Ginv (Φ w) ∈ Metric.closedBall (0 : ℂ) (ρ' / 4) := fun w hw ↦ by
    have hw_lt : ‖w‖ < r₁' := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hr1'_ρ : r₁' ≤ ρ' / (12 * (C_inv + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Ginv (Φ w)‖ ≤ C_inv * ‖Φ w‖ := hGinv_lip (Φ w) (hΦ_in_r0 w hw)
      _ ≤ C_inv * ((3 / 2 : ℝ) * ‖w‖) := mul_le_mul_of_nonneg_left (hΦ_norm w hw) hC_inv
      _ ≤ (C_inv + 1) * ((3 / 2 : ℝ) * (ρ' / (12 * (C_inv + 1)))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hw_lt.le.trans hr1'_ρ) (by norm_num))
            (by positivity) (by positivity)
      _ = ρ' / 8 := by field_simp [show C_inv + 1 ≠ 0 by positivity]; ring
      _ ≤ ρ' / 4 := by linarith
  set G_tilde : ℂ → ℂ := fun w ↦ Ψ (G (Φ w))
  set Ginv_tilde : ℂ → ℂ := fun w ↦ Ψ' (Ginv (Φ w))
  have hΨ'0 : Ψ' 0 = 0 := by
    calc Ψ' 0 = Ψ' (Φ 0) := by rw [hΦ0]
      _ = 0 := hΨ'Φ 0 (Metric.mem_ball_self hρ'_pos)
  have h0_img : (0 : ℂ) ∈ Φ '' Metric.ball (0 : ℂ) ρ' := ⟨0, Metric.mem_ball_self hρ'_pos, hΦ0⟩
  have hGinv_tilde_bound : ∀ w ∈ Metric.ball (0 : ℂ) r₁',
      ‖Ginv_tilde w‖ ≤ 3 * C_inv * ‖w‖ := fun w hw ↦ by
    have hmem : Ginv (Φ w) ∈ Φ '' Metric.ball (0 : ℂ) ρ' := hcb_sub (hGinv_Φ_cb w hw)
    calc ‖Ginv_tilde w‖ = ‖Ψ' (Ginv (Φ w)) - Ψ' 0‖ := by rw [hΨ'0, sub_zero]
      _ ≤ 2 * ‖Ginv (Φ w) - 0‖ := hΨ'_lip _ hmem 0 h0_img
      _ = 2 * ‖Ginv (Φ w)‖ := by rw [sub_zero]
      _ ≤ 2 * (C_inv * ‖Φ w‖) :=
          mul_le_mul_of_nonneg_left (hGinv_lip _ (hΦ_in_r0 w hw)) (by norm_num)
      _ ≤ 2 * (C_inv * ((3 / 2 : ℝ) * ‖w‖)) := by
          gcongr; exact hΦ_norm w hw
      _ = 3 * C_inv * ‖w‖ := by ring
  have hΦ_Ginv_tilde : ∀ w ∈ Metric.ball (0 : ℂ) r₁', Φ (Ginv_tilde w) = Ginv (Φ w) :=
    fun w hw ↦ hΦΨ' _ (hcb_sub (hGinv_Φ_cb w hw))
  have hGinv_tilde_left : ∀ w ∈ Metric.ball (0 : ℂ) r₁', G_tilde (Ginv_tilde w) = w := fun w hw ↦ by
    have hGG : G (Ginv (Φ w)) = Φ w := by
      have h1 := hFinv_right (Φ w) (hΦ_in_r0 w hw)
      dsimp [G, Ginv]; rw [show z₀ + T (T.symm (Finv (z₀ + T (Φ w)) - z₀)) =
        Finv (z₀ + T (Φ w)) by simp, h1]; simp
    dsimp [G_tilde]; rw [hΦ_Ginv_tilde w hw, hGG, hΨΦ w (Metric.ball_subset_ball hr₁'_le_r1 hw)]
  have hGinv_tilde_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁', DifferentiableAt ℝ Ginv_tilde w :=
    fun w hw ↦
      (hΨ'_diff (Ginv (Φ w)) (hcb_sub (hGinv_Φ_cb w hw))).1.comp w
        ((hGinv_diff (Φ w) (hΦ_in_r0 w hw)).comp w
          ((differentiable_nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) w))
  set r₂ := invNormalFormRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G C_inv
  set C₄_inv := invNormalFormConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  obtain ⟨hr₂_pos, hr₂_le_r1', hC₄_inv_nonneg, hGinv_rem⟩ :=
    invNormalForm_estimates_explicit hlam_pos hr₁'_pos hC₄_nonneg hC_inv
      (fun u hu ↦ hGtilde_diff u (Metric.ball_subset_ball hr₁'_le_r1 hu))
      (fun u hu ↦ hGtilde_rem u (Metric.ball_subset_ball hr₁'_le_r1 hu))
      hGinv_tilde_diff hGinv_tilde_bound hGinv_tilde_left
  set c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  have hGinv_cubic_rem : ∀ w ∈ Metric.ball (0 : ℂ) r₂,
      let P := complexCubicPoly lam⁻¹ 0 0 0 0 c₂₁_inv 0 0
      ‖Ginv_tilde w - P w‖ ≤ C₄_inv * ‖w‖ ^ 4 ∧
        ‖fderiv ℝ Ginv_tilde w - fderiv ℝ P w‖ ≤ C₄_inv * ‖w‖ ^ 3 := fun w hw ↦ by
    dsimp only
    have hP_eq : complexCubicPoly lam⁻¹ 0 0 0 0 c₂₁_inv 0 0 = nfNormalForm lam⁻¹ c₂₁_inv := by
      ext u; simp [complexCubicPoly_def, nfNormalForm_def]
    rw [hP_eq]
    have h1 := hGinv_rem w hw
    have hfd : fderiv ℝ (fun x ↦ Ginv_tilde x - nfNormalForm lam⁻¹ c₂₁_inv x) w =
        fderiv ℝ Ginv_tilde w - fderiv ℝ (nfNormalForm lam⁻¹ c₂₁_inv) w :=
      fderiv_fun_sub (hGinv_tilde_diff w (Metric.ball_subset_ball hr₂_le_r1' hw))
        (differentiable_nfNormalForm lam⁻¹ c₂₁_inv w)
    rw [hfd] at h1; exact h1
  -- Verify supercritical hypotheses for (Ginv_tilde, lam⁻¹, c₂₁_inv)
  have hres_inv : IsNonresonantNormalForm lam⁻¹ := isNonresonantNormalForm_inv hres
  have hlam_inv_gt1 : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ hlam_pos).mpr hlam_lt1
  have hlyap_inv : L₀ ≤ -(nfC21 lam⁻¹ 0 0 0 c₂₁_inv / lam⁻¹).re := by
    have hc_eq : nfC21 lam⁻¹ 0 0 0 c₂₁_inv = c₂₁_inv := by simp [nfC21_def]
    rw [hc_eq]
    have hdiv_eq : c₂₁_inv / lam⁻¹ = -((c₂₁ / lam) * ((‖lam⁻¹‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp [c₂₁_inv]
      have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlam_pos
      have hns : ((‖lam⁻¹‖ ^ 2 : ℝ) : ℂ) = lam⁻¹ * starRingEnd ℂ (lam⁻¹) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [hns]; field_simp [hlam0]
    rw [hdiv_eq, Complex.neg_re, neg_neg, mul_comm, Complex.re_ofReal_mul]
    have hnorm_ge1 : 1 ≤ ‖lam⁻¹‖ ^ 2 := one_le_pow₀ hlam_inv_gt1.le
    calc L₀ = 1 * L₀ := (one_mul _).symm
      _ ≤ ‖lam⁻¹‖ ^ 2 * (c₂₁ / lam).re :=
          mul_le_mul hnorm_ge1 hlyap hL₀.le (sq_nonneg _)
  have hthresh_eq : neimarkSackerThreshold lam⁻¹ 0 0 0 0 c₂₁_inv 0 0 r₂ C₄_inv L₀ =
      neimarkSackerSubcriticalThreshold lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G L₀ C_inv := rfl
  rw [← hthresh_eq] at hlam_hi
  obtain ⟨C_tilde, U_tilde, hC_sub_r2, hU_sub_r2, hU_open, hCU, h0_not, hC_comp, hC_homeo,
    hC_inv_tilde, hU_inv_tilde, ⟨M_tilde, hMtilde_pos, q, hq_mem, hq_bound_tilde⟩,
    hU_attr_tilde⟩ :=
    exists_neimarkSacker_invariantCircle_supercritical_centered
      hres_inv hr₂_pos hC₄_inv_nonneg hL₀ hlyap_inv hlam_inv_gt1 hlam_hi
      (fun w hw ↦ hGinv_tilde_diff w (Metric.ball_subset_ball hr₂_le_r1' hw))
      hGinv_cubic_rem
  -- Push (C_tilde, U_tilde) forward by Φ on Metric.ball 0 r₂
  have hr₂_le_ρ' : r₂ ≤ ρ' := hr₂_le_r1'.trans hr₁'_le_ρ'
  have hball_sub_ρ' : Metric.ball (0 : ℂ) r₂ ⊆ Metric.ball (0 : ℂ) ρ' :=
    Metric.ball_subset_ball hr₂_le_ρ'
  have hΦ_open : ∀ V ⊆ Metric.ball (0 : ℂ) r₂, IsOpen V → IsOpen (Φ '' V) := fun V hV hV_op ↦ by
    have heq : Φ '' V = (Φ '' Metric.ball 0 ρ') ∩ Ψ' ⁻¹' V := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hball_sub_ρ' (hV hw), rfl⟩,
          by rw [Set.mem_preimage, hΨ'Φ w (hball_sub_ρ' (hV hw))]; exact hw⟩
      · rintro ⟨hzV, hzΨ⟩
        exact ⟨Ψ' z, hzΨ, hΦΨ' z hzV⟩
    rw [heq]; exact hΨ'_cont.isOpen_inter_preimage hV_open hV_op
  have hΦ_semi : ∀ w ∈ Metric.ball (0 : ℂ) r₂, Ginv (Φ w) = Φ (Ginv_tilde w) := fun w hw ↦
    (hΦ_Ginv_tilde w (Metric.ball_subset_ball hr₂_le_r1' hw)).symm
  have hΦ_inj_r2 : Set.InjOn Φ (Metric.ball (0 : ℂ) r₂) := hΦ_inj.mono hball_sub_ρ'
  have hΦ_cont : Continuous Φ := (differentiable_nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃).continuous
  set C_G_set := Φ '' C_tilde; set U_G_set := Φ '' U_tilde
  have hU_G_sub_r0 : U_G_set ⊆ Metric.ball (0 : ℂ) r₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hΦ_in_r0 w (Metric.ball_subset_ball hr₂_le_r1' (hU_sub_r2 hw))
  have hC_G_sub_r0 : C_G_set ⊆ Metric.ball (0 : ℂ) r₀ := (Set.image_mono hCU).trans hU_G_sub_r0
  have hGinv_semi_iter : ∀ w ∈ U_tilde, ∀ n : ℕ, Ginv^[n] (Φ w) = Φ (Ginv_tilde^[n] w) :=
    fun w hw n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          hΦ_semi (Ginv_tilde^[n] w) (hU_sub_r2 (hU_inv_tilde w hw n))]
  have hC_G_homeo : Nonempty (Circle ≃ₜ C_G_set) := by
    obtain ⟨e⟩ := hC_homeo
    let φ : Circle → C_G_set := fun s ↦ ⟨Φ (e s).1, (e s).1, (e s).2, rfl⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk
      (hΦ_cont.comp (continuous_subtype_val.comp e.continuous)) _
    have hφ_bij : Function.Bijective φ := ⟨fun s₁ s₂ h ↦ e.injective (Subtype.ext
      (hΦ_inj_r2 (hC_sub_r2 (e s₁).2) (hC_sub_r2 (e s₂).2) (congrArg Subtype.val h))),
      fun ⟨_, w, hw, h⟩ ↦ ⟨e.symm ⟨w, hw⟩, Subtype.ext (by simp [φ, h])⟩⟩
    exact ⟨hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij)⟩
  have hC_G_inv : Ginv '' C_G_set = C_G_set := by
    dsimp [C_G_set]
    rw [← Set.image_comp]
    have hcongr : (Ginv ∘ Φ) '' C_tilde = (Φ ∘ Ginv_tilde) '' C_tilde :=
      Set.image_congr (fun w hw ↦ hΦ_semi w (hC_sub_r2 hw))
    rw [hcongr, Set.image_comp, hC_inv_tilde]
  have h0_not_CG : (0 : ℂ) ∉ C_G_set := by
    rintro ⟨w, hw, heq⟩
    have hw0 : w = 0 := hΦ_inj (hball_sub_ρ' (hC_sub_r2 hw))
      (Metric.mem_ball_self hρ'_pos) (heq.trans hΦ0.symm)
    exact h0_not (hw0 ▸ hw)
  -- Push (C_G_set, U_G_set) forward by A(z) = z₀ + T z
  let A : ℂ ≃ₜ ℂ := T.toHomeomorph.trans (Homeomorph.addLeft z₀)
  have hA_apply : ∀ u : ℂ, A u = z₀ + T u := fun _ ↦ rfl
  have hA_semi_inv : ∀ u : ℂ, Finv (A u) = A (Ginv u) := fun u ↦ by dsimp [A, Ginv]; simp
  have hA_semi_inv_iter : ∀ u : ℂ, ∀ n : ℕ, Finv^[n] (A u) = A (Ginv^[n] u) := fun u n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hA_semi_inv]
  set C := A '' C_G_set; set U := A '' U_G_set
  have hFinv_C : Finv '' C = C := by
    dsimp [C]; rw [← Set.image_comp]
    have hcongr : (Finv ∘ A) '' C_G_set = (A ∘ Ginv) '' C_G_set :=
      Set.image_congr (fun u _ ↦ hA_semi_inv u)
    rw [hcongr, Set.image_comp, hC_G_inv]
  have hF_C : F '' C = C := by
    have hFF : ∀ y ∈ C, F (Finv y) = y := by
      rintro _ ⟨u, hu, rfl⟩
      exact hFinv_right u (hC_G_sub_r0 hu)
    calc F '' C = F '' (Finv '' C) := by rw [hFinv_C]
      _ = (F ∘ Finv) '' C := (Set.image_comp F Finv C).symm
      _ = id '' C := Set.image_congr hFF
      _ = C := Set.image_id C
  obtain ⟨e⟩ := hC_homeo
  have hC_ne : C_tilde.Nonempty := ⟨(e 1).1, (e 1).2⟩
  set L_tot : ℝ := (‖(T : ℂ →L[ℝ] ℂ)‖ + 1) * (3 / 2 : ℝ)
  have hLtot_pos : 0 < L_tot := by dsimp [L_tot]; positivity
  have hinf_le : ∀ w ∈ U_tilde, ∀ n : ℕ,
      Metric.infDist (A (Ginv^[n] (Φ w))) C ≤ L_tot * Metric.infDist (Ginv_tilde^[n] w) C_tilde :=
    fun w hw n ↦ by
      rw [hGinv_semi_iter w hw n]
      have hci : Metric.infDist (A (Φ (Ginv_tilde^[n] w))) C / L_tot ≤
          Metric.infDist (Ginv_tilde^[n] w) C_tilde :=
        (Metric.le_infDist hC_ne).mpr fun y hy ↦ (div_le_iff₀ hLtot_pos).mpr <| by
          have hyC : A (Φ y) ∈ C := ⟨Φ y, ⟨y, hy, rfl⟩, rfl⟩
          have hΦ_lip1 :
              ‖Φ (Ginv_tilde^[n] w) - Φ y‖ ≤ (3 / 2 : ℝ) * ‖Ginv_tilde^[n] w - y‖ :=
            (hΦ_bilip _ (hball_sub_ρ' (hU_sub_r2 (hU_inv_tilde w hw n))) _
              (hball_sub_ρ' (hC_sub_r2 hy))).2
          have hA_lip1 : dist (A (Φ (Ginv_tilde^[n] w))) (A (Φ y)) ≤
              (‖(T : ℂ →L[ℝ] ℂ)‖ + 1) * ‖Φ (Ginv_tilde^[n] w) - Φ y‖ := by
            rw [dist_eq_norm, hA_apply, hA_apply, add_sub_add_left_eq_sub, ← map_sub]
            exact (ContinuousLinearMap.le_opNorm (T : ℂ →L[ℝ] ℂ) _).trans
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          have hcomb : dist (A (Φ (Ginv_tilde^[n] w))) (A (Φ y)) ≤
              L_tot * dist (Ginv_tilde^[n] w) y := by
            rw [dist_eq_norm (Ginv_tilde^[n] w) y]
            calc dist (A (Φ (Ginv_tilde^[n] w))) (A (Φ y))
                ≤ (‖(T : ℂ →L[ℝ] ℂ)‖ + 1) * ‖Φ (Ginv_tilde^[n] w) - Φ y‖ := hA_lip1
              _ ≤ (‖(T : ℂ →L[ℝ] ℂ)‖ + 1) * ((3 / 2 : ℝ) * ‖Ginv_tilde^[n] w - y‖) := by gcongr
              _ = L_tot * ‖Ginv_tilde^[n] w - y‖ := by dsimp [L_tot]; ring
          exact ((Metric.infDist_le_dist_of_mem hyC).trans hcomb).trans_eq (mul_comm _ _)
      exact ((div_le_iff₀ hLtot_pos).mp hci).trans_eq (mul_comm _ _)
  refine ⟨C, U, Set.image_mono hC_G_sub_r0, Set.image_mono hU_G_sub_r0,
    A.isOpenMap U_G_set (hΦ_open U_tilde hU_sub_r2 hU_open),
    Set.image_mono (Set.image_mono hCU), ?_, (hC_comp.image hΦ_cont).image A.continuous,
    ?_, hF_C, ?_, ?_, ?_⟩
  · rintro ⟨u, hu, heq⟩
    have hu0 : u = 0 := A.injective (heq.trans (by simp [A]))
    exact h0_not_CG (hu0 ▸ hu)
  · obtain ⟨e_G⟩ := hC_G_homeo
    exact ⟨e_G.trans (A.image C_G_set)⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ n
    exact ⟨Ginv^[n] (Φ w), ⟨Ginv_tilde^[n] w, hU_inv_tilde w hw n, (hGinv_semi_iter w hw n).symm⟩,
      (hA_semi_inv_iter (Φ w) n).symm⟩
  · refine ⟨L_tot * M_tilde, mul_pos hLtot_pos hMtilde_pos, q, hq_mem, ?_⟩
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ n
    rw [hA_semi_inv_iter (Φ w) n]
    exact (hinf_le w hw n).trans
      ((mul_le_mul_of_nonneg_left (hq_bound_tilde w hw n) hLtot_pos.le).trans_eq
        (mul_assoc _ _ _).symm)
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun n ↦ (hA_semi_inv_iter (Φ w) n).symm ▸ hinf_le w hw n)
      (by simpa using (hU_attr_tilde w hw).const_mul L_tot)

end SubcriticalNeimarkSacker

end PaperLib.Dynamics
