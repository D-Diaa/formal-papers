/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AnisotropicProximal.Envelope

import PaperLib.Optimization.FirstOrder.AnisotropicProximal.PowerSubgradient
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Inexact Envelope Convergence, Local Superlinear Rates, and Adaptive Penalties

This module develops envelope-based convergence under $\varepsilon$-proximal point tolerances,
the anisotropic set distance `PaperLib.Optimization.infPowerDist`, local higher-order convergence
under polynomial growth, and the implicit variable-metric / adaptive-penalty interpretation on
`EuclideanSpace ℝ (Fin m)`.

## Main declarations

- **Envelope convergence**: `PaperLib.Optimization.inexact_power_ppm_prox_one_step_decrease`,
  `PaperLib.Optimization.ereal_inexact_power_ppm_prox_one_step_decrease`,
  `PaperLib.Optimization.summable_epiScale_anisotropicProx_sub`,
  `PaperLib.Optimization.tendsto_powerNorm_sub_zero_of_prox_tol`,
  `PaperLib.Optimization.tendsto_norm_sub_zero_of_prox_tol`,
  `PaperLib.Optimization.anisotropicEnv_le_add_of_prox_tol`,
  `PaperLib.Optimization.powerNorm_sub_le_sSup_of_prox_tol`,
  `PaperLib.Optimization.isBounded_range_of_prox_tol`,
  `PaperLib.Optimization.mem_argmin_of_mapClusterPt_prox_tol`,
  `PaperLib.Optimization.tendsto_infDist_argmin_of_prox_tol`,
  `PaperLib.Optimization.inexact_power_ppm_prox_rate`.
- **Anisotropic distance & superlinear rate**: `PaperLib.Optimization.infPowerDist`,
  `PaperLib.Optimization.infPowerDist_def`, `PaperLib.Optimization.infPowerDist_euclidean`,
  `PaperLib.Optimization.infPowerDist_nonneg`, `PaperLib.Optimization.infPowerDist_le`,
  `PaperLib.Optimization.infPowerDist_zero_of_mem`,
  `PaperLib.Optimization.exists_mem_eq_infPowerDist`,
  `PaperLib.Optimization.infPowerDist_eq_zero_iff`,
  `PaperLib.Optimization.tendsto_infPowerDist_zero_iff_tendsto_infDist_zero`,
  `PaperLib.Optimization.tendsto_infPowerDist_argmin_of_prox_tol`,
  `PaperLib.Optimization.power_ppm_local_superlinear`,
  `PaperLib.Optimization.power_ppm_local_superlinear_sub`,
  `PaperLib.Optimization.power_ppm_local_superlinear_ratio`.
- **Adaptive penalties & variable metric**:
  `PaperLib.Optimization.anisotropicProx_eq_self_mem_subdifferential_and_isMinOn`,
  `PaperLib.Optimization.anisotropicProx_euclidean_eq_prox_one_of_ne`,
  `PaperLib.Optimization.tendsto_adaptiveScalarPenalty_atTop`,
  `PaperLib.Optimization.adaptiveMetricDiag`, `PaperLib.Optimization.adaptiveMetricDiag_def`,
  `PaperLib.Optimization.adaptiveMetricDiag_apply`,
  `PaperLib.Optimization.posSemidef_adaptiveMetricDiag`,
  `PaperLib.Optimization.posDef_adaptiveMetricDiag`,
  `PaperLib.Optimization.neg_adaptiveMetricDiag_mul_sub_mem_subdifferential`,
  `PaperLib.Optimization.isMinOn_add_half_inner_adaptiveMetricDiag`,
  `PaperLib.Optimization.adaptivePenaltyDiag`, `PaperLib.Optimization.adaptivePenaltyDiag_def`,
  `PaperLib.Optimization.adaptivePenaltyDiag_apply`,
  `PaperLib.Optimization.posDef_adaptivePenaltyDiag`,
  `PaperLib.Optimization.adaptiveMetricDiag_mul_adaptivePenaltyDiag`,
  `PaperLib.Optimization.adaptivePenaltyDiag_mul_adaptiveMetricDiag`,
  `PaperLib.Optimization.adaptiveMetricDiag_inv_eq_adaptivePenaltyDiag`,
  `PaperLib.Optimization.adaptivePenaltyDiag_inv_eq_adaptiveMetricDiag`,
  `PaperLib.Optimization.neg_adaptivePenaltyDiag_inv_mul_sub_mem_subdifferential`.

## References

- R. T. Rockafellar, *Monotone Operators and the Proximal Point Algorithm*, SIAM J. Control Optim.
  14 (1976), 877–898, doi:10.1137/0314056.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- H. H. Bauschke, J. Bolte, and M. Teboulle, *A Descent Lemma Beyond Lipschitz Gradient
  Continuity: First-Order Methods Revisited and Applications*, Math. Oper. Res. (2017),
  doi:10.1287/moor.2016.0817.
- Yu. E. Nesterov, *Lectures on Convex Optimization*, Springer, 2018,
  doi:10.1007/978-3-319-91578-4.
-/

public section

open Bornology Filter Set Topology
open VariationalAnalysis (InGamma0 halfNormSq halfNormSq_apply inGamma0_halfNormSq
  subdifferential_halfNormSq)
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Helper lemmas -/

private lemma isMinOn_ne_top {E : Type*} {ψ : E → EReal} (hdom : ∃ z₀, ψ z₀ ≠ ⊤)
    {yStar : E} (hmin : IsMinOn ψ Set.univ yStar) : ψ yStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hdom
  exact ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.1 hmin z₀)

private lemma inv_rpow_eq_rpow_neg {lam p : ℝ} (hlam : 0 ≤ lam) : (lam⁻¹) ^ p = lam ^ (-p) := by
  rw [Real.inv_rpow hlam, Real.rpow_neg hlam]

private lemma powerKernelGrad_inv_smul {m : ℕ} (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (z : EuclideanSpace ℝ (Fin m)) :
    powerKernelGrad kind p (lam⁻¹ • z) = lam ^ (-p) • powerKernelGrad kind p z := by
  rw [powerKernelGrad_smul_of_nonneg kind hp (inv_pos.2 hlam).le, inv_rpow_eq_rpow_neg hlam.le]

private lemma tendsto_powerNorm_zero_of_tendsto_powerKernel {m : ℕ} (kind : PowerNormKind)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hu : Tendsto (fun k ↦ lam ^ (-p) * powerKernel kind p (u k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ powerNorm kind p (u k)) atTop (𝓝 0) := by
  have hp1 : 0 < p + 1 := by linarith
  have hc : 0 < lam ^ (-p) * (p + 1)⁻¹ := mul_pos (Real.rpow_pos_of_pos hlam _) (inv_pos.2 hp1)
  have hpow : Tendsto (fun k ↦ powerNorm kind p (u k) ^ (p + 1)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ (lam ^ (-p) * (p + 1)⁻¹)⁻¹ *
        (lam ^ (-p) * powerKernel kind p (u k))) atTop (𝓝 0) := by
      simpa using hu.const_mul (lam ^ (-p) * (p + 1)⁻¹)⁻¹
    refine hmul.congr fun k ↦ ?_
    rw [powerKernel_def]; field_simp [hc.ne']
  have hcomp := ((Real.continuous_rpow_const (inv_pos.2 hp1).le).tendsto 0).comp hpow
  rw [Real.zero_rpow (inv_pos.2 hp1).ne'] at hcomp
  exact hcomp.congr fun k ↦ Real.rpow_rpow_inv (powerNorm_nonneg kind p (u k)) hp1.ne'

private lemma tendsto_norm_zero_of_tendsto_powerNorm {m : ℕ} (kind : PowerNormKind) {p : ℝ}
    (hp : 1 ≤ p) {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hu : Tendsto (fun k ↦ powerNorm kind p (u k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := exists_equiv_norm_powerNorm (m := m) kind hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hu.const_mul c₁⁻¹) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  exact (le_inv_mul_iff₀ hc₁).2 (by linarith [(hbd (u k)).1])

private lemma epiScale_powerKernel_le_real_iff {m : ℕ} (kind : PowerNormKind) {p lam : ℝ}
    (hp : 0 < p + 1) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam x ≤ (r : EReal) ↔
      lam ^ (-p) * powerKernel kind p x ≤ r := by
  rw [epiScale_powerKernel kind hp hlam x, EReal.coe_le_coe_iff]

private lemma norm_le_sqrt_card_mul_powerNorm_lp {m : ℕ} {p : ℝ} (hp : 0 < p + 1)
    (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ ≤ √(m : ℝ) * powerNorm .lp p x := by
  set N : ℝ := powerNorm .lp p x
  have hN_nn : 0 ≤ N := powerNorm_nonneg .lp p x
  have hsum : ∑ i : Fin m, |x i| ^ (p + 1) = N ^ (p + 1) := by
    dsimp only [N]; rw [powerNorm_lp, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) hp.ne']
  have hcoord (i : Fin m) : |x i| ≤ N := by
    have hle : |x i| ^ (p + 1) ≤ N ^ (p + 1) := by
      rw [← hsum]; exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.mem_univ i)
    exact (Real.rpow_le_rpow_iff (abs_nonneg (x i)) hN_nn hp).1 hle
  have hnorm_sq : ‖x‖ ^ 2 ≤ (√(m : ℝ) * N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖x i‖ ^ 2 = ∑ i : Fin m, |x i| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, N ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [abs_nonneg (x i), hcoord i]) (hcoord i)
      _ = (m : ℝ) * N ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg m) hN_nn]

private lemma summable_const_div_nat_add_one_rpow {c r : ℝ} (hr : 1 < r) :
    Summable (fun k : ℕ ↦ c / ((k : ℝ) + 1) ^ r) := by
  have hs := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hr)
  exact (hs.mul_left c).congr fun k ↦ by rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]

/-! ### Section 1: Envelope convergence under $\varepsilon$-proximal point tolerances -/

section ProxTolConvergence

variable {m : ℕ}

/-- **One-step envelope decrease** under an $\varepsilon$-proximal point tolerance:
`(anisotropicEnv ψ kind p lam (y (k + 1))).toReal - (anisotropicEnv ψ kind p lam (y k)).toReal ≤`
`-(lam ^ (-p) * powerKernel kind p (y k - anisotropicProx ψ kind p lam (y k))) + eps k`. -/
theorem inexact_power_ppm_prox_one_step_decrease {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ} (k : ℕ)
    (htol : epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    (anisotropicEnv ψ kind p lam (y (k + 1))).toReal -
        (anisotropicEnv ψ kind p lam (y k)).toReal ≤
      -(lam ^ (-p) * powerKernel kind p (y k - anisotropicProx ψ kind p lam (y k))) + eps k := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have hdesc := ((hasAnisotropicDescent_iff_real (m := m) hp1).1
    (hasAnisotropicDescent_toReal_anisotropicEnv hψ kind hp0 hlam)).2.2 (y (k + 1)) (y k)
  have hgrad : (lam⁻¹)⁻¹ • powerConjKernelGrad kind p
        (gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) (y k)) =
      y k - anisotropicProx ψ kind p lam (y k) := by
    rw [gradient_toReal_anisotropicEnv hψ kind hp0 hlam (y k),
      powerConjKernelGrad_comp_powerKernelGrad kind hp0, inv_inv, smul_inv_smul₀ hlam.ne']
  rw [hgrad, show y (k + 1) - y k + (y k - anisotropicProx ψ kind p lam (y k)) =
      y (k + 1) - anisotropicProx ψ kind p lam (y k) by abel,
    inv_rpow_eq_rpow_neg hlam.le] at hdesc
  linarith [(epiScale_powerKernel_le_real_iff kind hp1 hlam _ _).1 htol]

/-- Extended-real form of `PaperLib.Optimization.inexact_power_ppm_prox_one_step_decrease`. -/
theorem ereal_inexact_power_ppm_prox_one_step_decrease {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ} (k : ℕ)
    (htol : epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    anisotropicEnv ψ kind p lam (y (k + 1)) - anisotropicEnv ψ kind p lam (y k) ≤
      -epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
        (y k - anisotropicProx ψ kind p lam (y k)) + (eps k : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hstep := inexact_power_ppm_prox_one_step_decrease hψ kind hp hlam k htol
  rw [← EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam (y (k + 1)))
      (anisotropicEnv_ne_bot hψ kind hp0 hlam (y (k + 1))),
    ← EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam (y k))
      (anisotropicEnv_ne_bot hψ kind hp0 hlam (y k)),
    epiScale_powerKernel kind (by linarith) hlam, ← EReal.coe_sub, ← EReal.coe_neg,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hstep

private lemma sum_range_epiScale_anisotropicProx_sub_le {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) (N : ℕ) :
    (anisotropicEnv ψ kind p lam (y N)).toReal - (anisotropicEnv ψ kind p lam (y 0)).toReal ≤
      -(∑ k ∈ Finset.range N,
          lam ^ (-p) * powerKernel kind p (y k - anisotropicProx ψ kind p lam (y k))) +
        ∑ k ∈ Finset.range N, eps k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [inexact_power_ppm_prox_one_step_decrease hψ kind hp hlam N (htol N), ih]

/-- **Summability of proximal increments**: under summable nonnegative tolerances `eps` and
nonempty minimizer set of `ψ`, the epi-scaled proximal increments
`lam ^ (-p) * powerKernel kind p (y k - anisotropicProx ψ kind p lam (y k))` are summable. -/
theorem summable_epiScale_anisotropicProx_sub {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    Summable (fun k ↦
      lam ^ (-p) * powerKernel kind p (y k - anisotropicProx ψ kind p lam (y k))) := by
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨yStar, hyStar⟩ := hne
  refine summable_of_sum_range_le
    (c := (anisotropicEnv ψ kind p lam (y 0)).toReal - (ψ yStar).toReal + ∑' k, eps k)
    (fun k ↦ mul_nonneg (Real.rpow_nonneg hlam.le _) (powerKernel_nonneg kind hp1 _)) fun N ↦ ?_
  have htel := sum_range_epiScale_anisotropicProx_sub_le hψ kind hp hlam htol N
  have henv_ge := EReal.toReal_le_toReal (anisotropicEnv_ge_of_isMinOn hp1 hyStar (y N))
    (hψ.ne_bot yStar) (anisotropicEnv_ne_top hψ kind p hlam (y N))
  linarith [heps_sum.sum_le_tsum (Finset.range N) fun k _ ↦ heps_nonneg k]

private lemma tendsto_powerNorm_prox_sub_zero_of_prox_tol
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) (kind : PowerNormKind)
    {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) (hne : {z | IsMinOn ψ univ z}.Nonempty)
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    Tendsto (fun k ↦ powerNorm kind p (y k - anisotropicProx ψ kind p lam (y k))) atTop (𝓝 0) :=
  tendsto_powerNorm_zero_of_tendsto_powerKernel kind (zero_lt_one.trans_le hp) hlam
    (summable_epiScale_anisotropicProx_sub hψ kind hp hlam hne heps_nonneg heps_sum
      htol).tendsto_atTop_zero

/-- **Vanishing step increments in `powerNorm`**: under summable nonnegative tolerances `eps` and
nonempty minimizer set of `ψ`, `powerNorm kind p (y (k + 1) - y k) → 0`. -/
theorem tendsto_powerNorm_sub_zero_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    Tendsto (fun k ↦ powerNorm kind p (y (k + 1) - y k)) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have h1 :=
    tendsto_powerNorm_prox_sub_zero_of_prox_tol hψ kind hp hlam hne heps_nonneg heps_sum htol
  have hker :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heps_sum.tendsto_atTop_zero
    (fun k ↦ mul_nonneg (Real.rpow_nonneg hlam.le _) (powerKernel_nonneg kind hp1 _))
    fun k ↦ (epiScale_powerKernel_le_real_iff kind hp1 hlam _ _).1 (htol k)
  have h2 := tendsto_powerNorm_zero_of_tendsto_powerKernel kind hp0 hlam hker
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h2.add h1) (fun k ↦ powerNorm_nonneg kind p _) fun k ↦ ?_
  rw [show y (k + 1) - y k = (y (k + 1) - anisotropicProx ψ kind p lam (y k)) +
      -(y k - anisotropicProx ψ kind p lam (y k)) by abel]
  exact (powerNorm_add_le kind hp0.le _ _).trans_eq (by rw [powerNorm_neg])

/-- **Vanishing step increments in Euclidean norm**: under summable nonnegative tolerances `eps` and
nonempty minimizer set of `ψ`, `‖y (k + 1) - y k‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_tendsto_powerNorm kind hp
    (tendsto_powerNorm_sub_zero_of_prox_tol hψ kind hp hlam hne heps_nonneg heps_sum htol)

/-- **Enlarged initial envelope sublevel containment** for $\varepsilon$-proximal point iterates. -/
theorem anisotropicEnv_le_add_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    {alpha : ℝ} (halpha : ∑' k, eps k ≤ alpha)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) (k : ℕ) :
    anisotropicEnv ψ kind p lam (y k) ≤ anisotropicEnv ψ kind p lam (y 0) + (alpha : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have htel := sum_range_epiScale_anisotropicProx_sub_le hψ kind hp hlam htol k
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
      lam ^ (-p) * powerKernel kind p (y j - anisotropicProx ψ kind p lam (y j)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg hlam.le _)
      (powerKernel_nonneg kind hp1 _)
  have heps_le := (heps_sum.sum_le_tsum (Finset.range k) fun j _ ↦ heps_nonneg j).trans halpha
  rw [← EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam (y k))
      (anisotropicEnv_ne_bot hψ kind hp0 hlam (y k)),
    ← EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam (y 0))
      (anisotropicEnv_ne_bot hψ kind hp0 hlam (y 0)), ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private lemma isBounded_sublevel_anisotropicEnv_add {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hbdd : IsBounded {z | IsMinOn ψ univ z})
    (y₀ : EuclideanSpace ℝ (Fin m)) (alpha : ℝ) :
    IsBounded {z | anisotropicEnv ψ kind p lam z ≤
      anisotropicEnv ψ kind p lam y₀ + (alpha : EReal)} := by
  let γ : ℝ := (anisotropicEnv ψ kind p lam y₀).toReal + alpha
  have hS_eq :
      {z | anisotropicEnv ψ kind p lam z ≤ anisotropicEnv ψ kind p lam y₀ + (alpha : EReal)} =
      {z | anisotropicEnv ψ kind p lam z ≤ (γ : EReal)} := by
    ext z; simp only [Set.mem_ofPred_eq, γ, EReal.coe_add,
      EReal.coe_toReal (anisotropicEnv_ne_top hψ kind p hlam y₀)
        (anisotropicEnv_ne_bot hψ kind hp hlam y₀)]
  exact hS_eq ▸ isBounded_sublevel_anisotropicEnv_of_isBounded_argmin hψ kind hp hlam hne hbdd γ

/-- **Envelope sublevel distance bound** in `powerNorm` for $\varepsilon$-proximal point iterates.
-/
theorem powerNorm_sub_le_sSup_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hbdd : IsBounded {z | IsMinOn ψ univ z}) {yStar : EuclideanSpace ℝ (Fin m)}
    (hyStar : IsMinOn ψ univ yStar) {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    {alpha : ℝ} (halpha : ∑' k, eps k ≤ alpha)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) (k : ℕ) :
    powerNorm kind p (y k - yStar) ≤
      sSup ((fun z ↦ powerNorm kind p (z - yStar)) ''
        {z | anisotropicEnv ψ kind p lam z ≤
          anisotropicEnv ψ kind p lam (y 0) + (alpha : EReal)}) := by
  have hS_bdd := isBounded_sublevel_anisotropicEnv_add hψ kind (zero_lt_one.trans_le hp) hlam
    ⟨yStar, hyStar⟩ hbdd (y 0) alpha
  have hbdd_img : BddAbove ((fun z ↦ powerNorm kind p (z - yStar)) ''
      {z | anisotropicEnv ψ kind p lam z ≤
        anisotropicEnv ψ kind p lam (y 0) + (alpha : EReal)}) := by
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    refine ⟨R + ‖yStar‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    exact (powerNorm_le_norm kind hp (z - yStar)).trans ((norm_sub_le z yStar).trans (by linarith))
  exact le_csSup hbdd_img (Set.mem_image_of_mem _
    (anisotropicEnv_le_add_of_prox_tol hψ kind hp hlam heps_nonneg heps_sum halpha htol k))

/-- **Boundedness of iterates** under summable $\varepsilon$-proximal point tolerances when
`argmin ψ` is nonempty and bounded. -/
theorem isBounded_range_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hbdd : IsBounded {z | IsMinOn ψ univ z})
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    IsBounded (Set.range y) := by
  refine (isBounded_sublevel_anisotropicEnv_add hψ kind (zero_lt_one.trans_le hp) hlam hne hbdd
    (y 0) (∑' k, eps k)).subset ?_
  rintro _ ⟨k, rfl⟩
  exact anisotropicEnv_le_add_of_prox_tol hψ kind hp hlam heps_nonneg heps_sum le_rfl htol k

/-- **Cluster points minimize `ψ`**: every cluster point of an $\varepsilon$-proximal point
sequence with summable nonnegative tolerances belongs to `argmin ψ` whenever `argmin ψ` is
nonempty. -/
theorem mem_argmin_of_mapClusterPt_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal))
    {yTil : EuclideanSpace ℝ (Fin m)} (hclust : MapClusterPt yTil atTop y) :
    IsMinOn ψ univ yTil := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnorm_tend := tendsto_norm_zero_of_tendsto_powerNorm kind hp
    (tendsto_powerNorm_prox_sub_zero_of_prox_tol hψ kind hp hlam hne heps_nonneg heps_sum htol)
  have hscaled_tend :
      Tendsto (fun k ↦ lam⁻¹ • (y k - anisotropicProx ψ kind p lam (y k))) atTop (𝓝 0) := by
    simpa only [smul_zero] using (tendsto_zero_iff_norm_tendsto_zero.2 hnorm_tend).const_smul lam⁻¹
  have hgrad_tend :
      Tendsto (fun k ↦ gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) (y k))
        atTop (𝓝 0) := by
    have hcomp := ((continuous_powerKernelGrad (m := m) kind hp0).tendsto 0).comp hscaled_tend
    rw [powerKernelGrad_zero] at hcomp
    exact hcomp.congr fun k ↦ (gradient_toReal_anisotropicEnv hψ kind hp0 hlam (y k)).symm
  have hgrad_eq : gradient (fun z ↦ (anisotropicEnv ψ kind p lam z).toReal) yTil = 0 :=
    eq_of_nhds_neBot (hclust.map
      (continuous_gradient_toReal_anisotropicEnv hψ kind hp0 hlam).continuousAt hgrad_tend).neBot
  exact (gradient_toReal_anisotropicEnv_eq_zero_iff_isMinOn hψ kind hp0 hlam).1 hgrad_eq

/-- **Distance convergence to `argmin ψ`**: under summable nonnegative tolerances and nonempty
bounded minimizer set `YStar`, `Metric.infDist (y k) YStar → 0`. -/
theorem tendsto_infDist_argmin_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hbdd : IsBounded {z | IsMinOn ψ univ z})
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    Tendsto (fun k ↦ Metric.infDist (y k) {z | IsMinOn ψ univ z}) atTop (𝓝 0) := by
  let YStar : Set (EuclideanSpace ℝ (Fin m)) := {z | IsMinOn ψ univ z}
  have hcpt : IsCompact (closure (Set.range y)) := Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_closure,
      (isBounded_range_of_prox_tol hψ kind hp hlam hne hbdd heps_nonneg heps_sum htol).closure⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ Metric.infDist (y k) YStar := hnot.mono fun k hk ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk; exact not_lt.1 hk
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨yTil, _, ψ', hψ'_mono, hlim⟩ := hcpt.tendsto_subseq
    (fun j ↦ subset_closure (Set.mem_range_self (φ j)))
  have hclust : MapClusterPt yTil atTop y := by
    rw [mapClusterPt_iff_frequently]; intro s hs; rw [Filter.frequently_atTop]; intro N
    obtain ⟨j, hj, hmem⟩ := (Filter.frequently_atTop.1 (hlim.eventually hs).frequently) N
    exact ⟨φ (ψ' j), hj.trans ((hφ_mono.comp hψ'_mono).id_le j), hmem⟩
  have hyTil_mem : yTil ∈ YStar := mem_argmin_of_mapClusterPt_prox_tol hψ kind hp hlam hne
    heps_nonneg heps_sum htol hclust
  have hdist_lim : Tendsto (fun j ↦ Metric.infDist (y (φ (ψ' j))) YStar) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Metric.infDist_zero_of_mem hyTil_mem] using
      ((Metric.continuous_infDist_pt YStar).tendsto yTil).comp hlim
  obtain ⟨j, hj⟩ := (hdist_lim.eventually (gt_mem_nhds hε)).exists
  linarith [hφ_ge (ψ' j)]

private lemma toReal_anisotropicEnv_le_add_powerKernel {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ} (k : ℕ)
    (htol : epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal))
    (z : EuclideanSpace ℝ (Fin m)) :
    (anisotropicEnv ψ kind p lam (y (k + 1))).toReal ≤
      (anisotropicEnv ψ kind p lam z).toReal +
        p ^ p * (lam ^ (-p) * powerKernel kind p (z - y k)) + eps k := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have hq1 : 0 < p⁻¹ + 1 := by linarith [inv_pos.2 hp0]
  let e : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ (anisotropicEnv ψ kind p lam w).toReal
  have he_tan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun w _ ↦ hasGradientAt_toReal_anisotropicEnv hψ kind hp0 hlam w)).1
    (convexOn_toReal_anisotropicEnv hψ kind hp0 hlam) (y k) (mem_univ _) z (mem_univ _)
  set yBar := anisotropicProx ψ kind p lam (y k)
  have hinner_eq : ⟪gradient e (y k), y k - z⟫_ℝ =
      lam ^ (-p) * ⟪y k - z, powerKernelGrad kind p (y k - yBar)⟫_ℝ := by
    rw [gradient_toReal_anisotropicEnv hψ kind hp0 hlam (y k),
      powerKernelGrad_inv_smul kind hp0 hlam, real_inner_smul_left, real_inner_comm]
  have hhold : ⟪y k - z, powerKernelGrad kind p (y k - yBar)⟫_ℝ ≤
      powerNorm kind p (z - y k) * powerNorm kind p (y k - yBar) ^ p :=
    (inner_le_powerNorm_mul_powerDualNorm kind hp0 _ _).trans_eq (by
      rw [powerDualNorm_powerKernelGrad kind hp0, show y k - z = -(z - y k) by abel, powerNorm_neg])
  set σ : ℝ := p ^ (p⁻¹ + 1)⁻¹
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hp0 _
  have hyoung := Real.young_inequality_of_nonneg
    (mul_nonneg hσ_pos.le (powerNorm_nonneg kind p (z - y k)))
    (mul_nonneg (inv_pos.2 hσ_pos).le (Real.rpow_nonneg (powerNorm_nonneg kind p (y k - yBar)) p))
    (holderConjugate_add_one hp0)
  have hab_eq : (σ * powerNorm kind p (z - y k)) * (σ⁻¹ * powerNorm kind p (y k - yBar) ^ p) =
      powerNorm kind p (z - y k) * powerNorm kind p (y k - yBar) ^ p := by
    rw [mul_assoc, mul_left_comm (powerNorm kind p (z - y k)), ← mul_assoc σ σ⁻¹,
      mul_inv_cancel₀ hσ_pos.ne', one_mul]
  have hterm1 : (σ * powerNorm kind p (z - y k)) ^ (p + 1) / (p + 1) =
      p ^ p * powerKernel kind p (z - y k) := by
    have hσ_pow : σ ^ (p + 1) = p ^ p := by
      dsimp only [σ]; rw [← Real.rpow_mul hp0.le]; congr 1; field_simp [hp0.ne', hq1.ne']; ring
    rw [Real.mul_rpow hσ_pos.le (powerNorm_nonneg kind p _), hσ_pow, powerKernel_def,
      div_eq_inv_mul]
    ring
  have hterm2 : (σ⁻¹ * powerNorm kind p (y k - yBar) ^ p) ^ (powerDualParam p + 1) /
      (powerDualParam p + 1) = powerKernel kind p (y k - yBar) := by
    have hσ_inv_pow : (σ⁻¹) ^ (p⁻¹ + 1) = p⁻¹ := by
      dsimp only [σ]; rw [← Real.rpow_neg hp0.le, ← Real.rpow_mul hp0.le, neg_mul,
        inv_mul_cancel₀ hq1.ne', Real.rpow_neg_one]
    have hnorm_pow : (powerNorm kind p (y k - yBar) ^ p) ^ (p⁻¹ + 1) =
        powerNorm kind p (y k - yBar) ^ (p + 1) := by
      rw [← Real.rpow_mul (powerNorm_nonneg kind p _)]; congr 1; field_simp [hp0.ne']; ring
    rw [powerDualParam_def, Real.mul_rpow (inv_pos.2 hσ_pos).le
        (Real.rpow_nonneg (powerNorm_nonneg kind p _) p), hσ_inv_pow, hnorm_pow, powerKernel_def,
      div_eq_inv_mul, ← mul_assoc,
      show (p⁻¹ + 1)⁻¹ * p⁻¹ = (p + 1)⁻¹ by field_simp [hp0.ne', hp1.ne', hq1.ne']; ring]
  rw [hab_eq, hterm1, hterm2] at hyoung
  have he_k_le : e (y k) ≤ e z + lam ^ (-p) * powerKernel kind p (y k - yBar) +
      p ^ p * (lam ^ (-p) * powerKernel kind p (z - y k)) := by
    have hsub_eq : -⟪gradient e (y k), z - y k⟫_ℝ = ⟪gradient e (y k), y k - z⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hmul_le := mul_le_mul_of_nonneg_left (hhold.trans hyoung) (Real.rpow_nonneg hlam.le (-p))
    rw [← gradient_toReal_anisotropicEnv hψ kind hp0 hlam (y k)] at he_tan
    change e (y k) + ⟪gradient e (y k), z - y k⟫_ℝ ≤ e z at he_tan
    linarith
  have hdec := inexact_power_ppm_prox_one_step_decrease hψ kind hp hlam k htol
  change e (y (k + 1)) - e (y k) ≤ -(lam ^ (-p) * powerKernel kind p (y k - yBar)) + eps k at hdec
  linarith

/-- **Global $\mathcal{O}(K^{-p})$ envelope suboptimality rate** under $\varepsilon$-proximal point
tolerances `eps k ≤ c / (k + 1) ^ (p + 1)` when `argmin ψ` is nonempty and bounded. -/
theorem inexact_power_ppm_prox_rate {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam c : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hc : 0 ≤ c) (hbdd : IsBounded {z | IsMinOn ψ univ z}) {yStar : EuclideanSpace ℝ (Fin m)}
    (hyStar : IsMinOn ψ univ yStar) {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps : ∀ k, 0 ≤ eps k ∧ eps k ≤ c / ((k : ℝ) + 1) ^ (p + 1))
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal))
    {K : ℕ} (hK : 1 ≤ K) :
    let alpha : ℝ := ∑' k : ℕ, eps k
    let D_alpha : ℝ := sSup ((fun z ↦ powerNorm kind p (z - yStar)) ''
      {z | anisotropicEnv ψ kind p lam z ≤ anisotropicEnv ψ kind p lam (y 0) + (alpha : EReal)})
    (anisotropicEnv ψ kind p lam (y K)).toReal - (anisotropicEnv ψ kind p lam yStar).toReal ≤
      (lam ^ (-p) * D_alpha ^ (p + 1) * (p ^ 2 + p) ^ p + c) / (K : ℝ) ^ p := by
  intro alpha D_alpha
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have heps_sum : Summable eps := Summable.of_nonneg_of_le (fun k ↦ (heps k).1)
    (fun k ↦ (heps k).2) (summable_const_div_nat_add_one_rpow (by linarith : 1 < p + 1))
  have hD_bound (k : ℕ) : powerNorm kind p (yStar - y k) ≤ D_alpha := by
    rw [show yStar - y k = -(y k - yStar) by abel, powerNorm_neg]
    exact powerNorm_sub_le_sSup_of_prox_tol hψ kind hp hlam hbdd hyStar
      (fun k ↦ (heps k).1) heps_sum le_rfl htol k
  have hD_nn : 0 ≤ D_alpha := (powerNorm_nonneg kind p _).trans (hD_bound 0)
  let e : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (anisotropicEnv ψ kind p lam z).toReal
  have he_conv : ConvexOn ℝ Set.univ e := convexOn_toReal_anisotropicEnv hψ kind hp0 hlam
  let A : ℕ → ℝ := doikovWeightA p
  let a : ℕ → ℝ := doikovWeightStep p
  have hstep (k : ℕ) : A (k + 1) * (e (y (k + 1)) - e yStar) ≤ A k * (e (y k) - e yStar) +
      (a (k + 1) ^ (p + 1) / A (k + 1) ^ p) *
        (p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1)))) + c := by
    have hA_pos : 0 < A (k + 1) := doikovWeightA_pos hp1 (Nat.succ_pos k)
    have ha_pos : 0 < a (k + 1) := doikovWeightStep_pos hp0.le (Nat.succ_le_succ (Nat.zero_le k))
    have hθ_nn : 0 ≤ a (k + 1) / A (k + 1) := div_nonneg ha_pos.le hA_pos.le
    have hsum_one : a (k + 1) / A (k + 1) + A k / A (k + 1) = 1 := by
      rw [← add_div]
      change (doikovWeightStep p (k + 1) + doikovWeightA p k) / doikovWeightA p (k + 1) = 1
      rw [doikovWeightStep_succ, sub_add_cancel, div_self hA_pos.ne']
    let z : EuclideanSpace ℝ (Fin m) := (a (k + 1) / A (k + 1)) • yStar + (A k / A (k + 1)) • y k
    have hz_conv : e z ≤ (a (k + 1) / A (k + 1)) * e yStar + (A k / A (k + 1)) * e (y k) := by
      simpa only [smul_eq_mul] using he_conv.2 (mem_univ yStar) (mem_univ (y k)) hθ_nn
        (div_nonneg (doikovWeightA_nonneg p k) hA_pos.le) hsum_one
    have hz_diff : z - y k = (a (k + 1) / A (k + 1)) • (yStar - y k) := by
      dsimp only [z]
      calc (a (k + 1) / A (k + 1)) • yStar + (A k / A (k + 1)) • y k - y k
          = (a (k + 1) / A (k + 1)) • yStar + (A k / A (k + 1)) • y k -
              (a (k + 1) / A (k + 1) + A k / A (k + 1)) • y k := by rw [hsum_one, one_smul]
        _ = (a (k + 1) / A (k + 1)) • (yStar - y k) := by module
    have hker_z : p ^ p * (lam ^ (-p) * powerKernel kind p (z - y k)) ≤
        (a (k + 1) / A (k + 1)) ^ (p + 1) *
          (p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1)))) := by
      rw [hz_diff, powerKernel_smul kind hp1, abs_of_nonneg hθ_nn]
      have hkern : powerKernel kind p (yStar - y k) ≤ (p + 1)⁻¹ * D_alpha ^ (p + 1) := by
        rw [powerKernel_def]; exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (powerNorm_nonneg kind p _) (hD_bound k) hp1.le) (inv_pos.2 hp1).le
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkern
        (Real.rpow_nonneg hlam.le (-p))) (Real.rpow_nonneg hp0.le p)
      nlinarith [mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hθ_nn (p + 1))]
    have hbase := toReal_anisotropicEnv_le_add_powerKernel hψ kind hp hlam k (htol k) z
    have hcomb : e (y (k + 1)) ≤ (a (k + 1) / A (k + 1)) * e yStar + (A k / A (k + 1)) * e (y k) +
        (a (k + 1) / A (k + 1)) ^ (p + 1) *
          (p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1)))) + eps k := by
      change e (y (k + 1)) ≤
        e z + p ^ p * (lam ^ (-p) * powerKernel kind p (z - y k)) + eps k at hbase
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hA_pos.le
    have hA_eq : A (k + 1) = a (k + 1) + A k := by
      change doikovWeightA p (k + 1) = doikovWeightStep p (k + 1) + doikovWeightA p k
      rw [doikovWeightStep_succ]; ring
    have hcoeff_eq : A (k + 1) * (a (k + 1) / A (k + 1)) ^ (p + 1) =
        a (k + 1) ^ (p + 1) / A (k + 1) ^ p := by
      rw [Real.div_rpow ha_pos.le hA_pos.le, show A (k + 1) ^ (p + 1) = A (k + 1) * A (k + 1) ^ p by
        rw [Real.rpow_add hA_pos, Real.rpow_one]; ring]
      field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hA_pos p).ne']
    have heps_c : A (k + 1) * eps k ≤ c := by
      have h1 := mul_le_mul_of_nonneg_left (heps k).2 hA_pos.le
      have h2 : A (k + 1) * (c / ((k : ℝ) + 1) ^ (p + 1)) = c := by
        change doikovWeightA p (k + 1) * (c / ((k : ℝ) + 1) ^ (p + 1)) = c
        rw [doikovWeightA_def, Nat.cast_add, Nat.cast_one]
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) _).ne']
      linarith
    rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ _ hA_pos.ne', mul_div_cancel₀ _ hA_pos.ne', hcoeff_eq] at hmul
    linarith [show A (k + 1) * e yStar = a (k + 1) * e yStar + A k * e yStar by rw [hA_eq, add_mul]]
  have htel (N : ℕ) : A N * (e (y N) - e yStar) ≤
      (∑ k ∈ Finset.Icc 1 N, a k ^ (p + 1) / A k ^ p) *
        (p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1)))) + (N : ℝ) * c := by
    induction N with
    | zero => simp [A, doikovWeightA_zero hp1]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), add_mul, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith [hstep N, ih]
  have hconst_nn : 0 ≤ p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1))) :=
    mul_nonneg (Real.rpow_nonneg hp0.le _) (mul_nonneg (Real.rpow_nonneg hlam.le _)
      (mul_nonneg (inv_pos.2 hp1).le (Real.rpow_nonneg hD_nn _)))
  have hsum_le := mul_le_mul_of_nonneg_right (sum_doikovWeightStep_rpow_div_le hp0.le K) hconst_nn
  have hp_pow_eq : (p + 1) ^ (p + 1) * (p + 1)⁻¹ = (p + 1) ^ p := by
    rw [show (p + 1) ^ (p + 1) = (p + 1) ^ p * (p + 1) by rw [← Real.rpow_add_one hp1.ne'],
      mul_assoc, mul_inv_cancel₀ hp1.ne', mul_one]
  have hp2_eq : (p + 1) ^ p * p ^ p = (p ^ 2 + p) ^ p := by
    rw [← Real.mul_rpow hp1.le hp0.le]; congr 1; ring
  have hbound_K : A K * (e (y K) - e yStar) ≤
      (K : ℝ) * (lam ^ (-p) * D_alpha ^ (p + 1) * (p ^ 2 + p) ^ p + max c 0) := by
    rw [max_eq_left hc]
    calc A K * (e (y K) - e yStar)
        ≤ (∑ k ∈ Finset.Icc 1 K, a k ^ (p + 1) / A k ^ p) *
            (p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1)))) + (K : ℝ) * c := htel K
      _ ≤ (p + 1) ^ (p + 1) * (K : ℝ) *
            (p ^ p * (lam ^ (-p) * ((p + 1)⁻¹ * D_alpha ^ (p + 1)))) + (K : ℝ) * c := by linarith
      _ = (K : ℝ) * (lam ^ (-p) * D_alpha ^ (p + 1) * ((p + 1) ^ (p + 1) * (p + 1)⁻¹ * p ^ p) +
            c) := by ring
      _ = (K : ℝ) * (lam ^ (-p) * D_alpha ^ (p + 1) * (p ^ 2 + p) ^ p + c) := by
            rw [hp_pow_eq, hp2_eq]
  rw [max_eq_left hc] at hbound_K
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hK)
  have hAK_eq : A K = (K : ℝ) * (K : ℝ) ^ p := by
    change doikovWeightA p K = (K : ℝ) * (K : ℝ) ^ p
    rw [doikovWeightA_def, ← Real.rpow_one_add' hK_pos.le (by linarith : 1 + p ≠ 0), add_comm]
  rw [hAK_eq, mul_assoc] at hbound_K
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hK_pos p)).2 (by
    linarith [le_of_mul_le_mul_left hbound_K hK_pos])

end ProxTolConvergence

/-! ### Section 2: Anisotropic set distance and local higher-order convergence -/

section AnisotropicSetDistance

variable {m : ℕ}

/-- The anisotropic power-norm distance from `y : EuclideanSpace ℝ (Fin m)` to a set `S`:
`sInf ((fun η ↦ powerNorm kind p (y - η)) '' S)`. -/
noncomputable def infPowerDist (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  sInf ((fun η ↦ powerNorm kind p (y - η)) '' S)

/-- Definitional unfolding of `PaperLib.Optimization.infPowerDist`. -/
theorem infPowerDist_def (kind : PowerNormKind) (p : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin m))) :
    infPowerDist kind p y S = sInf ((fun η ↦ powerNorm kind p (y - η)) '' S) := by rfl

@[simp, grind =]
theorem infPowerDist_euclidean (p : ℝ) (y : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) :
    infPowerDist .euclidean p y S = Metric.infDist y S := by
  by_cases hS : S.Nonempty
  · rw [infPowerDist_def, Metric.infDist_eq_iInf]
    simp only [powerNorm_euclidean, ← dist_eq_norm, Set.image_eq_range]; rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, infPowerDist_def, Set.image_empty, Real.sInf_empty, Metric.infDist_empty]

/-- Nonnegativity of `infPowerDist` on nonempty sets. -/
theorem infPowerDist_nonneg {kind : PowerNormKind} {p : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty) : 0 ≤ infPowerDist kind p y S :=
  le_csInf (hS.image _) fun _ ⟨_, _, hη⟩ ↦ hη ▸ powerNorm_nonneg kind p _

/-- Pointwise upper bound `infPowerDist kind p y S ≤ powerNorm kind p (y - η)` for `η ∈ S`. -/
theorem infPowerDist_le {kind : PowerNormKind} {p : ℝ} {y η : EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hη : η ∈ S) :
    infPowerDist kind p y S ≤ powerNorm kind p (y - η) :=
  csInf_le ⟨0, fun _ ⟨_, _, hξ⟩ ↦ hξ ▸ powerNorm_nonneg kind p _⟩ (Set.mem_image_of_mem _ hη)

/-- When `η ∈ S` and `0 < p + 1`, `infPowerDist kind p η S = 0`. -/
theorem infPowerDist_zero_of_mem {kind : PowerNormKind} {p : ℝ} (hp : 0 < p + 1)
    {η : EuclideanSpace ℝ (Fin m)} {S : Set (EuclideanSpace ℝ (Fin m))} (hη : η ∈ S) :
    infPowerDist kind p η S = 0 :=
  le_antisymm ((infPowerDist_le hη).trans_eq (by rw [sub_self, powerNorm_zero kind hp]))
    (infPowerDist_nonneg ⟨η, hη⟩)

/-- Attainment of `infPowerDist kind p y S` on nonempty compact sets for `0 ≤ p`. -/
theorem exists_mem_eq_infPowerDist {kind : PowerNormKind} {p : ℝ} (hp : 0 ≤ p)
    {y : EuclideanSpace ℝ (Fin m)} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : S.Nonempty) (hSc : IsCompact S) :
    ∃ yStar ∈ S, powerNorm kind p (y - yStar) = infPowerDist kind p y S := by
  have hcont : Continuous (fun η : EuclideanSpace ℝ (Fin m) ↦ powerNorm kind p (y - η)) :=
    (continuous_powerNorm kind (by linarith)).comp (continuous_const.sub continuous_id)
  obtain ⟨yStar, hyStar, hmin⟩ := hSc.exists_isMinOn hS hcont.continuousOn
  exact ⟨yStar, hyStar, le_antisymm (le_csInf (hS.image _) fun _ ⟨η, hη, h⟩ ↦ h ▸ hmin hη)
    (infPowerDist_le hyStar)⟩

/-- Zero-distance membership characterization for `infPowerDist` on nonempty closed sets when
`0 < p + 1`. -/
theorem infPowerDist_eq_zero_iff {kind : PowerNormKind} {p : ℝ} (hp : 0 < p + 1)
    {y : EuclideanSpace ℝ (Fin m)} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : S.Nonempty) (hSc : IsClosed S) : infPowerDist kind p y S = 0 ↔ y ∈ S := by
  refine ⟨fun h0 ↦ ?_, fun hy ↦ infPowerDist_zero_of_mem hp hy⟩
  have hstep : ∀ n : ℕ, ∃ η ∈ S, powerNorm kind p (y - η) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hlt : infPowerDist kind p y S < ((n : ℝ) + 1)⁻¹ := by rw [h0]; positivity
    have himg : ((fun η ↦ powerNorm kind p (y - η)) '' S).Nonempty := hS.image _
    have hbdd : BddBelow ((fun η ↦ powerNorm kind p (y - η)) '' S) :=
      ⟨0, fun _ ⟨_, _, hξ⟩ ↦ hξ ▸ powerNorm_nonneg kind p _⟩
    obtain ⟨_, ⟨η, hη, rfl⟩, hlt'⟩ := (csInf_lt_iff hbdd himg).1 hlt
    exact ⟨η, hη, hlt'⟩
  choose η hηS hη_lt using hstep
  have hc : ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ C * powerNorm kind p x := by
    cases kind
    · exact ⟨1, zero_lt_one, fun x ↦ by simp⟩
    · exact ⟨max (√(m : ℝ)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦
        (norm_le_sqrt_card_mul_powerNorm_lp hp x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (powerNorm_nonneg .lp p x))⟩
  obtain ⟨C, hC, hC_le⟩ := hc
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖η n - y‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [one_div, mul_zero] using h1.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_sub_rev]
    exact (hC_le (y - η n)).trans (mul_le_mul_of_nonneg_left (hη_lt n).le hC.le)
  exact hSc.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 hnorm_tend)
    (Eventually.of_forall hηS)

private lemma mul_infDist_le_infPowerDist {kind : PowerNormKind} {p : ℝ} (hp : 1 ≤ p)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m),
      c₁ * Metric.infDist y S ≤ infPowerDist kind p y S ∧
        infPowerDist kind p y S ≤ c₂ * Metric.infDist y S := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := exists_equiv_norm_powerNorm (m := m) kind hp
  refine ⟨c₁, hc₁, c₂, hc₂, fun y ↦ ⟨?_, ?_⟩⟩
  · refine le_csInf (hS.image _) fun _ ⟨η, hη, heq⟩ ↦ ?_
    rw [← heq]
    have h1 := (hbd (y - η)).1; rw [← dist_eq_norm] at h1
    exact (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hη) hc₁.le).trans h1
  · have hle : infPowerDist kind p y S / c₂ ≤ Metric.infDist y S :=
      (Metric.le_infDist hS).2 fun η hη ↦ (div_le_iff₀ hc₂).2 <| by
        have h2 := (hbd (y - η)).2; rw [← dist_eq_norm, mul_comm] at h2
        exact (infPowerDist_le hη).trans h2
    rw [mul_comm]; exact (div_le_iff₀ hc₂).1 hle

/-- Equivalence between vanishing `infPowerDist` and vanishing `Metric.infDist` for `1 ≤ p` on
nonempty target sets. -/
theorem tendsto_infPowerDist_zero_iff_tendsto_infDist_zero {ι : Type*} (kind : PowerNormKind)
    {p : ℝ} (hp : 1 ≤ p) {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty)
    {l : Filter ι} {f : ι → EuclideanSpace ℝ (Fin m)} :
    Tendsto (fun k ↦ infPowerDist kind p (f k) S) l (𝓝 0) ↔
      Tendsto (fun k ↦ Metric.infDist (f k) S) l (𝓝 0) := by
  obtain ⟨c₁, hc₁, c₂, _, hbd⟩ := mul_infDist_le_infPowerDist (m := m) (kind := kind) hp hS
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul c₁⁻¹) (fun _ ↦ Metric.infDist_nonneg) fun k ↦
      (le_inv_mul_iff₀ hc₁).2 (by linarith [(hbd (f k)).1]),
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul c₂) (fun _ ↦ infPowerDist_nonneg hS) fun k ↦ (hbd (f k)).2⟩

/-- Convergence of `infPowerDist kind p (y k) YStar → 0` under summable $\varepsilon$-proximal
point tolerances when `YStar` is nonempty and bounded. -/
theorem tendsto_infPowerDist_argmin_of_prox_tol {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hbdd : IsBounded {z | IsMinOn ψ univ z})
    {y : ℕ → EuclideanSpace ℝ (Fin m)} {eps : ℕ → ℝ}
    (heps_nonneg : ∀ k, 0 ≤ eps k) (heps_sum : Summable eps)
    (htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ (eps k : EReal)) :
    Tendsto (fun k ↦ infPowerDist kind p (y k) {z | IsMinOn ψ univ z}) atTop (𝓝 0) :=
  (tendsto_infPowerDist_zero_iff_tendsto_infDist_zero kind hp hne).2
    (tendsto_infDist_argmin_of_prox_tol hψ kind hp hlam hne hbdd heps_nonneg heps_sum htol)

/-- **Local higher-order convergence under polynomial growth**: if `ψ ∈ Γ₀` has nonempty compact
minimizer set `YStar`, `p ≥ 1`, `nu > 1` with `nu - 1 < p`, and
`ψ z ≥ ψ yStar + mu * d(z, YStar)^nu` on a `delta`-neighborhood of `YStar`, then exact proximal
iterates satisfy `1 < p / (nu - 1)` and `∃ K, ∀ k ≥ K, d(y (k + 1), YStar) ≤
(lam * mu ^ powerDualParam p) ^ (-(p / (nu - 1))) * d(y k, YStar) ^ (p / (nu - 1))`. -/
theorem power_ppm_local_superlinear {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hcpt : IsCompact {z | IsMinOn ψ univ z})
    {yStar : EuclideanSpace ℝ (Fin m)} (hyStar : IsMinOn ψ univ yStar)
    {delta mu nu : ℝ} (hdelta : 0 < delta) (hmu : 0 < mu) (hnu : 1 < nu) (hnu_lt : nu - 1 < p)
    (hgrowth : ∀ z : EuclideanSpace ℝ (Fin m),
      infPowerDist kind p z {z | IsMinOn ψ univ z} < delta →
        (((ψ yStar).toReal + mu * infPowerDist kind p z {z | IsMinOn ψ univ z} ^ nu : ℝ) : EReal) ≤
          ψ z)
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ k, y (k + 1) = anisotropicProx ψ kind p lam (y k)) :
    1 < p / (nu - 1) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        infPowerDist kind p (y (k + 1)) {z | IsMinOn ψ univ z} ≤
          (lam * mu ^ powerDualParam p) ^ (-(p / (nu - 1))) *
            infPowerDist kind p (y k) {z | IsMinOn ψ univ z} ^ (p / (nu - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have hnu1 : 0 < nu - 1 := sub_pos.2 hnu
  refine ⟨(one_lt_div hnu1).2 hnu_lt, ?_⟩
  let YStar : Set (EuclideanSpace ℝ (Fin m)) := {z | IsMinOn ψ univ z}
  have htol : ∀ k, epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ kind p lam (y k)) ≤ ((0 : ℝ) : EReal) := fun k ↦ by
    rw [hy k, sub_self, epiScale_of_pos _ hlam, smul_zero, powerKernel_zero kind hp1,
      EReal.coe_zero, mul_zero]
  have hd_tend := tendsto_infPowerDist_argmin_of_prox_tol hψ kind hp hlam hne hcpt.isBounded
    (fun _ ↦ le_rfl) summable_zero htol
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hd_tend.eventually (gt_mem_nhds hdelta))
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨yStar_k, hyStar_k, hproj_k⟩ :=
    exists_mem_eq_infPowerDist (kind := kind) hp0.le hne hcpt (y := y k)
  obtain ⟨yStar_next, hyStar_next, hproj_next⟩ :=
    exists_mem_eq_infPowerDist (kind := kind) hp0.le hne hcpt (y := y (k + 1))
  have hyStar_k_top := isMinOn_ne_top hψ.exists_ne_top hyStar_k
  have hyStar_next_top := isMinOn_ne_top hψ.exists_ne_top hyStar_next
  have hy_next_top : ψ (y (k + 1)) ≠ ⊤ := by
    rw [hy k]; exact apply_anisotropicProx_ne_top hψ kind hp0 hlam (y k)
  have heq_min_next : (ψ yStar_next).toReal = (ψ yStar).toReal :=
    congrArg EReal.toReal
      (le_antisymm (hyStar_next (mem_univ yStar)) (hyStar (mem_univ yStar_next)))
  have hstep_le : powerNorm kind p (y k - y (k + 1)) ≤ infPowerDist kind p (y k) YStar := by
    have hmin_obj : anisotropicProxObj ψ kind p lam (y k) (anisotropicProx ψ kind p lam (y k)) ≤
        anisotropicProxObj ψ kind p lam (y k) yStar_k :=
      isMinOn_anisotropicProxObj hψ kind hp0 hlam (y k) (mem_univ yStar_k)
    rw [← hy k, anisotropicProxObj_apply, anisotropicProxObj_apply,
      epiScale_powerKernel kind hp1 hlam, epiScale_powerKernel kind hp1 hlam,
      ← EReal.coe_toReal hy_next_top (hψ.ne_bot _), ← EReal.coe_toReal hyStar_k_top (hψ.ne_bot _),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_obj
    have hψ_le := EReal.toReal_le_toReal (hyStar_k (mem_univ _)) (hψ.ne_bot _) hy_next_top
    have hker_le : powerKernel kind p (y k - y (k + 1)) ≤ powerKernel kind p (y k - yStar_k) :=
      le_of_mul_le_mul_left (by linarith) (Real.rpow_pos_of_pos hlam _)
    rw [powerKernel_def, powerKernel_def] at hker_le
    have hpow_le := le_of_mul_le_mul_left hker_le (inv_pos.2 hp1)
    exact ((Real.rpow_le_rpow_iff (powerNorm_nonneg kind p _) (powerNorm_nonneg kind p _) hp1).1
      hpow_le).trans_eq hproj_k
  have hsub : powerKernelGrad kind p (lam⁻¹ • (y k - y (k + 1))) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) ψ (y (k + 1)) := by
    rw [hy k]; exact powerKernelGrad_anisotropicProx_mem_subdifferential hψ kind hp0 hlam (y k)
  have hsub_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub hyStar_next_top
  rw [innerₗ_apply_apply, powerKernelGrad_inv_smul kind hp0 hlam, real_inner_smul_right,
    heq_min_next] at hsub_ineq
  have hinner_le : -⟪yStar_next - y (k + 1), powerKernelGrad kind p (y k - y (k + 1))⟫_ℝ ≤
      infPowerDist kind p (y (k + 1)) YStar * powerNorm kind p (y k - y (k + 1)) ^ p := by
    calc -⟪yStar_next - y (k + 1), powerKernelGrad kind p (y k - y (k + 1))⟫_ℝ
        = ⟪y (k + 1) - yStar_next, powerKernelGrad kind p (y k - y (k + 1))⟫_ℝ := by
          rw [show y (k + 1) - yStar_next = -(yStar_next - y (k + 1)) by abel, inner_neg_left]
      _ ≤ powerNorm kind p (y (k + 1) - yStar_next) *
            powerDualNorm kind p (powerKernelGrad kind p (y k - y (k + 1))) :=
          inner_le_powerNorm_mul_powerDualNorm kind hp0 _ _
      _ = infPowerDist kind p (y (k + 1)) YStar * powerNorm kind p (y k - y (k + 1)) ^ p := by
          rw [powerDualNorm_powerKernelGrad kind hp0, hproj_next]
  have hgrowth_next := hgrowth (y (k + 1)) (hK (k + 1) (by omega))
  rw [← EReal.coe_toReal hy_next_top (hψ.ne_bot _), EReal.coe_le_coe_iff] at hgrowth_next
  set dk : ℝ := infPowerDist kind p (y k) YStar
  set dnext : ℝ := infPowerDist kind p (y (k + 1)) YStar
  have hdk_nn : 0 ≤ dk := infPowerDist_nonneg hne
  have hdnext_nn : 0 ≤ dnext := infPowerDist_nonneg hne
  have hmain : mu * dnext ^ nu ≤ lam ^ (-p) * dk ^ p * dnext := by
    have hmul_step := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (powerNorm_nonneg kind p _) hstep_le hp0.le) hdnext_nn
    have h1 := mul_le_mul_of_nonneg_left (hinner_le.trans hmul_step) (Real.rpow_nonneg hlam.le (-p))
    linarith
  have hconst_eq : (lam ^ (-p) * mu⁻¹) ^ (nu - 1)⁻¹ =
      (lam * mu ^ powerDualParam p) ^ (-(p / (nu - 1))) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hlam.le (-p)) (inv_pos.2 hmu).le,
      Real.mul_rpow hlam.le (Real.rpow_nonneg hmu.le (powerDualParam p)),
      ← Real.rpow_mul hlam.le, Real.inv_rpow hmu.le, ← Real.rpow_neg hmu.le,
      ← Real.rpow_mul hmu.le, powerDualParam_def]
    congr 2 <;> [ring; field_simp [hp0.ne']]
  rcases eq_or_lt_of_le hdnext_nn with hdnext0 | hdnext_pos
  · rw [← hdnext0]
    exact mul_nonneg (Real.rpow_nonneg (mul_pos hlam (Real.rpow_pos_of_pos hmu _)).le _)
      (Real.rpow_nonneg hdk_nn _)
  · rw [show dnext ^ nu = dnext ^ (nu - 1) * dnext by
      rw [← Real.rpow_add_one hdnext_pos.ne', sub_add_cancel]] at hmain
    have hdiv : mu * dnext ^ (nu - 1) ≤ lam ^ (-p) * dk ^ p := le_of_mul_le_mul_right
      (by linarith : mu * dnext ^ (nu - 1) * dnext ≤ lam ^ (-p) * dk ^ p * dnext) hdnext_pos
    have hnu_le : dnext ^ (nu - 1) ≤ (lam ^ (-p) * mu⁻¹) * dk ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hdiv (inv_pos.2 hmu).le
      rw [← mul_assoc, inv_mul_cancel₀ hmu.ne', one_mul] at hmul; exact hmul.trans_eq (by ring)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hdnext_nn _) hnu_le (inv_pos.2 hnu1).le
    rwa [Real.rpow_rpow_inv hdnext_nn hnu1.ne', Real.mul_rpow (mul_nonneg
        (Real.rpow_nonneg hlam.le _) (inv_pos.2 hmu).le) (Real.rpow_nonneg hdk_nn _),
      ← Real.rpow_mul hdk_nn, ← div_eq_mul_inv p (nu - 1), hconst_eq] at hrpow

/-- Subtraction-form variant of `PaperLib.Optimization.power_ppm_local_superlinear` taking the
growth bound `((mu * infPowerDist kind p z YStar ^ nu : ℝ) : EReal) ≤ ψ z - ψ yStar`. -/
theorem power_ppm_local_superlinear_sub {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hcpt : IsCompact {z | IsMinOn ψ univ z})
    {yStar : EuclideanSpace ℝ (Fin m)} (hyStar : IsMinOn ψ univ yStar)
    {delta mu nu : ℝ} (hdelta : 0 < delta) (hmu : 0 < mu) (hnu : 1 < nu) (hnu_lt : nu - 1 < p)
    (hgrowth : ∀ z : EuclideanSpace ℝ (Fin m),
      infPowerDist kind p z {z | IsMinOn ψ univ z} < delta →
        ((mu * infPowerDist kind p z {z | IsMinOn ψ univ z} ^ nu : ℝ) : EReal) ≤ ψ z - ψ yStar)
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ k, y (k + 1) = anisotropicProx ψ kind p lam (y k)) :
    1 < p / (nu - 1) ∧
      ∃ K : ℕ, ∀ k ≥ K,
        infPowerDist kind p (y (k + 1)) {z | IsMinOn ψ univ z} ≤
          (lam * mu ^ powerDualParam p) ^ (-(p / (nu - 1))) *
            infPowerDist kind p (y k) {z | IsMinOn ψ univ z} ^ (p / (nu - 1)) := by
  refine power_ppm_local_superlinear hψ kind hp hlam hne hcpt hyStar hdelta hmu hnu hnu_lt
    (fun z hz ↦ ?_) hy
  have hg := hgrowth z hz
  have hyStar_top := isMinOn_ne_top hψ.exists_ne_top hyStar
  rcases eq_or_ne (ψ z) ⊤ with hz_top | hz_top
  · rw [hz_top]; exact le_top
  · rw [← EReal.coe_toReal hz_top (hψ.ne_bot z), ← EReal.coe_toReal hyStar_top (hψ.ne_bot yStar),
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hg
    rw [← EReal.coe_toReal hz_top (hψ.ne_bot z), EReal.coe_le_coe_iff]; linarith

/-- Guarded ratio corollary of `PaperLib.Optimization.power_ppm_local_superlinear` when
`0 < infPowerDist kind p (y k) YStar`. -/
theorem power_ppm_local_superlinear_ratio {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) (kind : PowerNormKind) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) (hcpt : IsCompact {z | IsMinOn ψ univ z})
    {yStar : EuclideanSpace ℝ (Fin m)} (hyStar : IsMinOn ψ univ yStar)
    {delta mu nu : ℝ} (hdelta : 0 < delta) (hmu : 0 < mu) (hnu : 1 < nu) (hnu_lt : nu - 1 < p)
    (hgrowth : ∀ z : EuclideanSpace ℝ (Fin m),
      infPowerDist kind p z {z | IsMinOn ψ univ z} < delta →
        (((ψ yStar).toReal + mu * infPowerDist kind p z {z | IsMinOn ψ univ z} ^ nu : ℝ) : EReal) ≤
          ψ z)
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ k, y (k + 1) = anisotropicProx ψ kind p lam (y k)) :
    1 < p / (nu - 1) ∧
      ∃ K : ℕ, ∀ k ≥ K, 0 < infPowerDist kind p (y k) {z | IsMinOn ψ univ z} →
        infPowerDist kind p (y (k + 1)) {z | IsMinOn ψ univ z} /
            infPowerDist kind p (y k) {z | IsMinOn ψ univ z} ^ (p / (nu - 1)) ≤
          (lam * mu ^ powerDualParam p) ^ (-(p / (nu - 1))) := by
  obtain ⟨hω, K, hK⟩ := power_ppm_local_superlinear hψ kind hp hlam hne hcpt hyStar hdelta hmu hnu
    hnu_lt hgrowth hy
  exact ⟨hω, K, fun k hk hpos ↦ (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).2 (hK k hk)⟩

end AnisotropicSetDistance

/-! ### Section 3: Implicit variable-metric and adaptive penalty interpretation -/

section ImplicitAdaptivePenalty

variable {m : ℕ}

/-- Fixed-point subdifferential and optimality characterization when `anisotropicProx` fixes `y`.
-/
theorem anisotropicProx_eq_self_mem_subdifferential_and_isMinOn
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) (kind : PowerNormKind)
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {y : EuclideanSpace ℝ (Fin m)}
    (hfix : anisotropicProx ψ kind p lam y = y) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ TauCeti.subdifferential (innerₗ _) ψ y ∧ IsMinOn ψ univ y :=
  have hmin := (anisotropicProx_eq_self_iff_isMinOn hψ kind hp hlam).1 hfix
  ⟨(VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ _)
    hψ.isProperPotential).2 hmin, hmin⟩

/-- **Euclidean adaptive step-size equivalence**: for `yPlus = anisotropicProx ψ .euclidean p lam y`
with `yPlus ≠ y` (`0 < p`, `0 < lam`), `lam_k := lam ^ p * ‖yPlus - y‖ ^ (1 - p)` satisfies
`0 < lam_k`, `-(lam_k⁻¹ • (yPlus - y)) ∈ ∂ψ(yPlus)`,
`yPlus = anisotropicProx ψ .euclidean 1 lam_k y`, and
`yPlus` minimizes `η ↦ ψ η + (2 * lam_k)⁻¹ * ‖η - y‖ ^ 2`. -/
theorem anisotropicProx_euclidean_eq_prox_one_of_ne {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hyPlus : yPlus = anisotropicProx ψ .euclidean p lam y)
    (hne : yPlus ≠ y) :
    let lam_k : ℝ := lam ^ p * ‖yPlus - y‖ ^ (1 - p)
    0 < lam_k ∧ -(lam_k⁻¹ • (yPlus - y)) ∈ TauCeti.subdifferential (innerₗ _) ψ yPlus ∧
      yPlus = anisotropicProx ψ .euclidean 1 lam_k y ∧
      IsMinOn (fun η ↦ ψ η + (((2 * lam_k)⁻¹ * ‖η - y‖ ^ 2 : ℝ) : EReal)) univ yPlus := by
  intro lam_k
  have hnorm_pos : 0 < ‖yPlus - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hlam_k_pos : 0 < lam_k :=
    mul_pos (Real.rpow_pos_of_pos hlam p) (Real.rpow_pos_of_pos hnorm_pos (1 - p))
  have hmem := (mem_subdifferential_anisotropicProx_iff hψ .euclidean hp hlam).1 hyPlus
  have hgrad_eq :
      powerKernelGrad .euclidean p (lam⁻¹ • (y - yPlus)) = -(lam_k⁻¹ • (yPlus - y)) := by
    rw [powerKernelGrad_inv_smul .euclidean hp hlam, powerKernelGrad_euclidean, smul_smul,
      norm_sub_rev y yPlus, show y - yPlus = -(yPlus - y) by abel, smul_neg]
    congr 2; dsimp only [lam_k]
    rw [mul_inv, ← Real.rpow_neg hlam.le, ← Real.rpow_neg hnorm_pos.le, neg_sub]
  rw [hgrad_eq] at hmem
  have hmem1 : powerKernelGrad .euclidean 1 (lam_k⁻¹ • (y - yPlus)) ∈
      TauCeti.subdifferential (innerₗ _) ψ yPlus := by
    rwa [powerKernelGrad_euclidean, sub_self, Real.rpow_zero, one_smul,
      show y - yPlus = -(yPlus - y) by abel, smul_neg]
  have hprox1 : yPlus = anisotropicProx ψ .euclidean 1 lam_k y :=
    (mem_subdifferential_anisotropicProx_iff hψ .euclidean one_pos hlam_k_pos).2 hmem1
  have hmin1 := isMinOn_anisotropicProxObj hψ .euclidean one_pos hlam_k_pos y
  rw [← hprox1] at hmin1
  have hobj_eq : anisotropicProxObj ψ .euclidean 1 lam_k y =
      fun η ↦ ψ η + (((2 * lam_k)⁻¹ * ‖η - y‖ ^ 2 : ℝ) : EReal) := by
    ext η; rw [anisotropicProxObj_apply, epiScale_powerKernel .euclidean (by norm_num) hlam_k_pos,
      powerKernel_euclidean, norm_sub_rev y η, Real.rpow_neg_one,
      show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 2; field_simp [hlam_k_pos.ne']; ring
  rw [hobj_eq] at hmin1
  exact ⟨hlam_k_pos, hmem, hprox1, hmin1⟩

/-- **Divergence of the implicit Euclidean adaptive step size**: if `1 < p`, `argmin ψ` is nonempty,
and exact Euclidean proximal updates satisfy `y (k + 1) ≠ y k` for all `k`, then
`lam ^ p * ‖y (k + 1) - y k‖ ^ (1 - p) → +∞`. -/
theorem tendsto_adaptiveScalarPenalty_atTop {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hne : {z | IsMinOn ψ univ z}.Nonempty) {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ k, y (k + 1) = anisotropicProx ψ .euclidean p lam (y k))
    (hne_step : ∀ k, y (k + 1) ≠ y k) :
    Tendsto (fun k ↦ lam ^ p * ‖y (k + 1) - y k‖ ^ (1 - p)) atTop atTop := by
  have htol : ∀ k, epiScale (fun z ↦ (powerKernel .euclidean p z : EReal)) lam
      (y (k + 1) - anisotropicProx ψ .euclidean p lam (y k)) ≤ ((0 : ℝ) : EReal) := fun k ↦ by
    rw [hy k, sub_self, epiScale_of_pos _ hlam, smul_zero,
      powerKernel_zero .euclidean (by linarith), EReal.coe_zero, mul_zero]
  have hnorm_tend := tendsto_norm_sub_zero_of_prox_tol hψ .euclidean hp.le hlam hne
    (fun _ ↦ le_rfl) summable_zero htol
  have hr_pos : 0 < p - 1 := sub_pos.2 hp
  have hrpow_tend : Tendsto (fun k ↦ ‖y (k + 1) - y k‖ ^ (p - 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦
      Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne_step k))) _⟩
    simpa only [Function.comp_def, Real.zero_rpow hr_pos.ne'] using
      ((Real.continuous_rpow_const hr_pos.le).tendsto 0).comp hnorm_tend
  have hinv_tend : Tendsto (fun k ↦ ‖y (k + 1) - y k‖ ^ (1 - p)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hrpow_tend).congr fun k ↦ by
      rw [Function.comp_apply, ← Real.rpow_neg (norm_nonneg _), neg_sub]
  exact hinv_tend.const_mul_atTop (Real.rpow_pos_of_pos hlam p)

/-- The implicit diagonal variable-metric matrix `M_k` for the `.lp` power proximal update:
`Matrix.diagonal (fun j ↦ lam ^ (-p) * |yPlus j - y j| ^ (p - 1))`. -/
noncomputable def adaptiveMetricDiag (p lam : ℝ)
    (y yPlus : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ lam ^ (-p) * |yPlus j - y j| ^ (p - 1)

/-- Definitional unfolding of `PaperLib.Optimization.adaptiveMetricDiag`. -/
theorem adaptiveMetricDiag_def (p lam : ℝ) (y yPlus : EuclideanSpace ℝ (Fin m)) :
    adaptiveMetricDiag p lam y yPlus =
      Matrix.diagonal fun j ↦ lam ^ (-p) * |yPlus j - y j| ^ (p - 1) := by rfl

@[simp, grind =]
theorem adaptiveMetricDiag_apply (p lam : ℝ) (y yPlus : EuclideanSpace ℝ (Fin m))
    (i j : Fin m) : adaptiveMetricDiag p lam y yPlus i j =
      if i = j then lam ^ (-p) * |yPlus i - y i| ^ (p - 1) else 0 := by
  rw [adaptiveMetricDiag_def, Matrix.diagonal_apply]

/-- Positive semidefiniteness of `PaperLib.Optimization.adaptiveMetricDiag` for `0 ≤ lam`. -/
theorem posSemidef_adaptiveMetricDiag (p : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (y yPlus : EuclideanSpace ℝ (Fin m)) : (adaptiveMetricDiag p lam y yPlus).PosSemidef := by
  rw [adaptiveMetricDiag_def, Matrix.posSemidef_diagonal_iff]
  exact fun j ↦ mul_nonneg (Real.rpow_nonneg hlam _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Positive definiteness of `PaperLib.Optimization.adaptiveMetricDiag` when `0 < lam` and all
coordinate increments are nonzero. -/
theorem posDef_adaptiveMetricDiag (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hne : ∀ j, yPlus j ≠ y j) :
    (adaptiveMetricDiag p lam y yPlus).PosDef := by
  rw [adaptiveMetricDiag_def, Matrix.posDef_diagonal_iff]
  exact fun j ↦ mul_pos (Real.rpow_pos_of_pos hlam _)
    (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (hne j))) _)

private lemma neg_adaptiveMetricDiag_toEuclideanLin_eq_powerKernelGrad {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (y yPlus : EuclideanSpace ℝ (Fin m)) :
    -((adaptiveMetricDiag p lam y yPlus).toEuclideanLin (yPlus - y)) =
      powerKernelGrad .lp p (lam⁻¹ • (y - yPlus)) := by
  rw [powerKernelGrad_inv_smul .lp hp hlam]
  ext j
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, powerKernelGrad_lp,
    Matrix.toLpLin_apply, adaptiveMetricDiag_def, Matrix.mulVec_diagonal, PiLp.sub_apply]
  rw [abs_sub_comm (y j) (yPlus j), show y j - yPlus j = -(yPlus j - y j) by ring]; ring

/-- **Variable-metric Fermat inclusion** for the `.lp` power proximal update:
`-((adaptiveMetricDiag p lam y yPlus).toEuclideanLin (yPlus - y)) ∈ ∂ψ(yPlus)`. -/
theorem neg_adaptiveMetricDiag_mul_sub_mem_subdifferential
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) {y yPlus : EuclideanSpace ℝ (Fin m)}
    (hyPlus : yPlus = anisotropicProx ψ .lp p lam y) :
    -((adaptiveMetricDiag p lam y yPlus).toEuclideanLin (yPlus - y)) ∈
      TauCeti.subdifferential (innerₗ _) ψ yPlus := by
  rw [neg_adaptiveMetricDiag_toEuclideanLin_eq_powerKernelGrad hp hlam]
  exact (mem_subdifferential_anisotropicProx_iff hψ .lp hp hlam).1 hyPlus

/-- **Implicit diagonal variable-metric quadratic minimization**: for
`yPlus = anisotropicProx ψ .lp p lam y`, `yPlus` globally minimizes
`η ↦ ψ η + (1 / 2) * ⟪η - y, (adaptiveMetricDiag p lam y yPlus).toEuclideanLin (η - y)⟫_ℝ`. -/
theorem isMinOn_add_half_inner_adaptiveMetricDiag {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hψ : InGamma0 ψ) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hyPlus : yPlus = anisotropicProx ψ .lp p lam y) :
    IsMinOn (fun η ↦ ψ η + (((1 / 2 : ℝ) *
      ⟪η - y, (adaptiveMetricDiag p lam y yPlus).toEuclideanLin (η - y)⟫_ℝ : ℝ) : EReal))
      univ yPlus := by
  have hsub := neg_adaptiveMetricDiag_mul_sub_mem_subdifferential hψ hp hlam hyPlus
  have hyPlus_top : ψ yPlus ≠ ⊤ := hyPlus ▸ apply_anisotropicProx_ne_top hψ .lp hp hlam y
  rw [isMinOn_univ_iff]
  intro η
  rcases eq_or_ne (ψ η) ⊤ with hη_top | hη_top
  · rw [hη_top, EReal.top_add_coe]; exact le_top
  · have hψ_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub hη_top
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hψ_ineq
    set d : Fin m → ℝ := fun j ↦ lam ^ (-p) * |yPlus j - y j| ^ (p - 1)
    have hinner_diff :
        (1 / 2 : ℝ) *
            ⟪η - y, (adaptiveMetricDiag p lam y yPlus).toEuclideanLin (η - y)⟫_ℝ -
          (1 / 2 : ℝ) *
            ⟪yPlus - y, (adaptiveMetricDiag p lam y yPlus).toEuclideanLin (yPlus - y)⟫_ℝ -
          ⟪(adaptiveMetricDiag p lam y yPlus).toEuclideanLin (yPlus - y), η - yPlus⟫_ℝ =
          ∑ j : Fin m, (1 / 2 : ℝ) * d j * (η j - yPlus j) ^ 2 := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, adaptiveMetricDiag_def,
        Matrix.mulVec_diagonal, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; ring
    have hsum_nn : 0 ≤ ∑ j : Fin m, (1 / 2 : ℝ) * d j * (η j - yPlus j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg (abs_nonneg _) _))) (sq_nonneg _)
    rw [← EReal.coe_toReal hyPlus_top (hψ.ne_bot yPlus),
      ← EReal.coe_toReal hη_top (hψ.ne_bot η), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

/-- The implicit diagonal adaptive penalty matrix `Λ_k` for the `.lp` power proximal update:
`Matrix.diagonal (fun j ↦ lam ^ p * |yPlus j - y j| ^ (1 - p))`. -/
noncomputable def adaptivePenaltyDiag (p lam : ℝ)
    (y yPlus : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ lam ^ p * |yPlus j - y j| ^ (1 - p)

/-- Definitional unfolding of `PaperLib.Optimization.adaptivePenaltyDiag`. -/
theorem adaptivePenaltyDiag_def (p lam : ℝ) (y yPlus : EuclideanSpace ℝ (Fin m)) :
    adaptivePenaltyDiag p lam y yPlus =
      Matrix.diagonal fun j ↦ lam ^ p * |yPlus j - y j| ^ (1 - p) := by rfl

@[simp, grind =]
theorem adaptivePenaltyDiag_apply (p lam : ℝ) (y yPlus : EuclideanSpace ℝ (Fin m))
    (i j : Fin m) : adaptivePenaltyDiag p lam y yPlus i j =
      if i = j then lam ^ p * |yPlus i - y i| ^ (1 - p) else 0 := by
  rw [adaptivePenaltyDiag_def, Matrix.diagonal_apply]

/-- Positive definiteness of `PaperLib.Optimization.adaptivePenaltyDiag` when `0 < lam` and all
coordinate increments are nonzero. -/
theorem posDef_adaptivePenaltyDiag (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hne : ∀ j, yPlus j ≠ y j) :
    (adaptivePenaltyDiag p lam y yPlus).PosDef := by
  rw [adaptivePenaltyDiag_def, Matrix.posDef_diagonal_iff]
  exact fun j ↦ mul_pos (Real.rpow_pos_of_pos hlam _)
    (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (hne j))) _)

private lemma diagonal_rpow_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] {a p q : ℝ}
    (ha : 0 < a) {b : n → ℝ} (hb : ∀ j, 0 < b j) :
    Matrix.diagonal (fun j ↦ a ^ p * b j ^ q) * Matrix.diagonal (fun j ↦ a ^ (-p) * b j ^ (-q)) =
      1 := by
  rw [Matrix.diagonal_mul_diagonal, show (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ ↦ 1) from
    Matrix.diagonal_one.symm]
  congr 1; ext j
  calc (a ^ p * b j ^ q) * (a ^ (-p) * b j ^ (-q))
      = (a ^ p * a ^ (-p)) * (b j ^ q * b j ^ (-q)) := by ring
    _ = a ^ (p + -p) * b j ^ (q + -q) := by rw [← Real.rpow_add ha, ← Real.rpow_add (hb j)]
    _ = 1 := by simp

/-- `adaptiveMetricDiag * adaptivePenaltyDiag = 1` when `0 < lam` and all coordinate increments
are nonzero. -/
theorem adaptiveMetricDiag_mul_adaptivePenaltyDiag (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hne : ∀ j, yPlus j ≠ y j) :
    adaptiveMetricDiag p lam y yPlus * adaptivePenaltyDiag p lam y yPlus = 1 := by
  rw [adaptiveMetricDiag_def, adaptivePenaltyDiag_def]
  simpa only [neg_neg, neg_sub] using diagonal_rpow_mul_eq_one hlam (a := lam) (p := -p)
    (q := p - 1) fun j ↦ abs_pos.2 (sub_ne_zero.2 (hne j))

/-- `adaptivePenaltyDiag * adaptiveMetricDiag = 1` when `0 < lam` and all coordinate increments
are nonzero. -/
theorem adaptivePenaltyDiag_mul_adaptiveMetricDiag (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hne : ∀ j, yPlus j ≠ y j) :
    adaptivePenaltyDiag p lam y yPlus * adaptiveMetricDiag p lam y yPlus = 1 := by
  rw [adaptivePenaltyDiag_def, adaptiveMetricDiag_def]
  simpa only [neg_sub] using diagonal_rpow_mul_eq_one hlam (a := lam) (p := p) (q := 1 - p)
    fun j ↦ abs_pos.2 (sub_ne_zero.2 (hne j))

/-- `(adaptiveMetricDiag p lam y yPlus)⁻¹ = adaptivePenaltyDiag p lam y yPlus` under nonzero
coordinate increments. -/
theorem adaptiveMetricDiag_inv_eq_adaptivePenaltyDiag (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hne : ∀ j, yPlus j ≠ y j) :
    (adaptiveMetricDiag p lam y yPlus)⁻¹ = adaptivePenaltyDiag p lam y yPlus :=
  Matrix.inv_eq_right_inv (adaptiveMetricDiag_mul_adaptivePenaltyDiag p hlam hne)

/-- `(adaptivePenaltyDiag p lam y yPlus)⁻¹ = adaptiveMetricDiag p lam y yPlus` under nonzero
coordinate increments. -/
theorem adaptivePenaltyDiag_inv_eq_adaptiveMetricDiag (p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {y yPlus : EuclideanSpace ℝ (Fin m)} (hne : ∀ j, yPlus j ≠ y j) :
    (adaptivePenaltyDiag p lam y yPlus)⁻¹ = adaptiveMetricDiag p lam y yPlus :=
  Matrix.inv_eq_right_inv (adaptivePenaltyDiag_mul_adaptiveMetricDiag p hlam hne)

/-- Inverse-penalty Fermat inclusion
`-((adaptivePenaltyDiag p lam y yPlus)⁻¹.toEuclideanLin (yPlus - y)) ∈ ∂ψ(yPlus)`. -/
theorem neg_adaptivePenaltyDiag_inv_mul_sub_mem_subdifferential
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ) {p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) {y yPlus : EuclideanSpace ℝ (Fin m)}
    (hyPlus : yPlus = anisotropicProx ψ .lp p lam y) (hne : ∀ j, yPlus j ≠ y j) :
    -((adaptivePenaltyDiag p lam y yPlus)⁻¹.toEuclideanLin (yPlus - y)) ∈
      TauCeti.subdifferential (innerₗ _) ψ yPlus := by
  rw [adaptivePenaltyDiag_inv_eq_adaptiveMetricDiag p hlam hne]
  exact neg_adaptiveMetricDiag_mul_sub_mem_subdifferential hψ hp hlam hyPlus

end ImplicitAdaptivePenalty

/-! ### Section 4: Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_unit_e0 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

private lemma powerKernel_smul_unit_e0 (kind : PowerNormKind) {p r : ℝ} (hp : 0 < p + 1)
    (hr : 0 ≤ r) :
    powerKernel kind p (r • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) = (p + 1)⁻¹ * r ^ (p + 1) := by
  rw [powerKernel_smul kind hp, abs_of_nonneg hr, mul_comm]
  have h1 : powerKernel kind p (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = (p + 1)⁻¹ := by
    cases kind
    · rw [powerKernel_euclidean, norm_unit_e0, Real.one_rpow, mul_one]
    · rw [powerKernel_lp hp, Fin.sum_univ_two]; simp [Real.one_rpow, Real.zero_rpow hp.ne']
  rw [h1]

private lemma powerKernelGrad_smul_unit_e0 (kind : PowerNormKind) {p r : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) :
    powerKernelGrad kind p (r • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) =
      r ^ p • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [powerKernelGrad_smul_of_nonneg kind hp hr]; congr 1
  cases kind
  · rw [powerKernelGrad_euclidean, norm_unit_e0, Real.one_rpow, one_smul]
  · ext i; fin_cases i <;> simp

private lemma subdifferential_halfNormSq_sub_self (yStar : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.subdifferential (innerₗ _) (fun z ↦ halfNormSq (z - yStar)) yStar = {0} := by
  ext v; rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hmem : v ∈ TauCeti.subdifferential (innerₗ _)
        (halfNormSq : EuclideanSpace ℝ (Fin 2) → EReal) 0 := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨VariationalAnalysis.halfNormSq_ne_bot 0, VariationalAnalysis.halfNormSq_ne_top 0,
        fun z ↦ ?_⟩
      simpa only [sub_self, add_sub_cancel_right, sub_zero, innerₗ_apply_apply] using hv (z + yStar)
    rwa [subdifferential_halfNormSq 0, Set.mem_singleton_iff] at hmem
  · subst hv
    refine ⟨VariationalAnalysis.halfNormSq_ne_bot _, VariationalAnalysis.halfNormSq_ne_top _,
      fun z ↦ ?_⟩
    simpa [sub_self, VariationalAnalysis.halfNormSq_zero] using
      VariationalAnalysis.halfNormSq_nonneg (z - yStar)

/-- Positive non-vacuity witness for `PaperLib.Optimization.inexact_power_ppm_prox_rate` on
`EuclideanSpace ℝ (Fin 2)` for both `.euclidean` and `.lp` geometries: ball indicator
`ψ = TauCeti.erealIndicator (Metric.closedBall !₂[1, 0] 1)`, `p = 2`, `lam = 1`, `c = 1 > 0`,
nonzero minimizer `yStar = !₂[2, 0]`, strictly inexact iterates, and positive initial gap. -/
private theorem inexact_power_ppm_prox_rate_witness (kind : PowerNormKind) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → EReal) (y : ℕ → EuclideanSpace ℝ (Fin 2))
      (eps : ℕ → ℝ) (yStar : EuclideanSpace ℝ (Fin 2)),
      InGamma0 ψ ∧ IsBounded {z | IsMinOn ψ univ z} ∧ IsMinOn ψ univ yStar ∧ yStar ≠ 0 ∧
      (∀ k, 0 ≤ eps k ∧ eps k ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) ∧
      (∀ k, epiScale (fun z ↦ (powerKernel kind 2 z : EReal)) 1
        (y (k + 1) - anisotropicProx ψ kind 2 1 (y k)) ≤ (eps k : EReal)) ∧
      (∀ k, y (k + 1) ≠ anisotropicProx ψ kind 2 1 (y k)) ∧
      (anisotropicEnv ψ kind 2 1 yStar).toReal < (anisotropicEnv ψ kind 2 1 (y 0)).toReal := by
  let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c₀ 1
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := TauCeti.erealIndicator S
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let r : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | n + 1 => 1 / ((n : ℝ) + 1)
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ yStar + r k • c₀
  let eps : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)
  have hψ : InGamma0 ψ := ⟨⟨TauCeti.erealIndicator_ne_bot S, c₀, by simp [ψ, S]⟩,
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 Metric.isClosed_closedBall,
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_closedBall c₀ 1)⟩
  have hr_pos (k : ℕ) : 0 < r k := by cases k <;> dsimp only [r] <;> positivity
  have hyStar_mem : yStar ∈ S := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show yStar - c₀ = c₀ by ext i; fin_cases i <;> simp [yStar, c₀]; norm_num, norm_unit_e0]
  have hyStar_min : IsMinOn ψ univ yStar := isMinOn_univ_iff.2 fun z ↦ by
    rw [show ψ yStar = 0 from TauCeti.erealIndicator_of_mem hyStar_mem]
    exact TauCeti.erealIndicator_nonneg S z
  have hbdd : IsBounded {z | IsMinOn ψ univ z} := by
    have hS_argmin : {z | IsMinOn ψ univ z} = S := by
      ext z; simp only [Set.mem_ofPred_eq, isMinOn_univ_iff]
      refine ⟨fun hz ↦ ?_, fun hz w ↦ ?_⟩
      · by_contra hnot
        have hle := hz yStar
        rw [show ψ z = ⊤ from TauCeti.erealIndicator_of_notMem hnot,
          show ψ yStar = 0 from TauCeti.erealIndicator_of_mem hyStar_mem] at hle
        exact EReal.zero_ne_top (top_le_iff.1 hle)
      · rw [show ψ z = 0 from TauCeti.erealIndicator_of_mem hz]
        exact TauCeti.erealIndicator_nonneg S w
    rw [hS_argmin]; exact Metric.isBounded_closedBall
  have hyStar_ne : yStar ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; simp [yStar] at h
  have hprox (k : ℕ) : anisotropicProx ψ kind 2 1 (y k) = yStar := by
    symm; refine (mem_subdifferential_anisotropicProx_iff hψ kind two_pos one_pos).2 ?_
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hψ.ne_bot yStar, by simp [ψ, hyStar_mem], fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · simp only [ψ, TauCeti.erealIndicator_of_mem hyStar_mem, TauCeti.erealIndicator_of_mem hx,
        zero_add, innerₗ_apply_apply]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff, inv_one, one_smul,
        show y k - yStar = r k • c₀ by simp [y],
        powerKernelGrad_smul_unit_e0 kind two_pos (hr_pos k).le, real_inner_smul_right,
        PiLp.inner_apply, Fin.sum_univ_two]
      have hx0 : x 0 ≤ 2 := by
        have h1 : |x 0 - 1| ≤ ‖x - c₀‖ := by simpa [c₀] using PiLp.norm_apply_le (x - c₀) 0
        have h2 : ‖x - c₀‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hx
        linarith [(abs_le.1 (h1.trans h2)).2]
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, yStar, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hr_pos k).le 2) (by linarith)
    · rw [show ψ x = ⊤ from TauCeti.erealIndicator_of_notMem hx]; exact le_top
  refine ⟨ψ, y, eps, yStar, hψ, hbdd, hyStar_min, hyStar_ne, fun _ ↦ ⟨by positivity, le_rfl⟩,
    fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [hprox k, show y (k + 1) - yStar = r (k + 1) • c₀ by simp [y],
      epiScale_powerKernel kind (by norm_num) one_pos,
      powerKernel_smul_unit_e0 kind (by norm_num) (hr_pos (k + 1)).le,
      Real.one_rpow, one_mul, EReal.coe_le_coe_iff]
    dsimp only [r, eps]; rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
    linarith [show 0 < (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) by positivity]
  · rw [hprox k]; intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c₀, yStar,
      Matrix.cons_val_zero, mul_one] at h0
    linarith [hr_pos (k + 1)]
  · rw [toReal_anisotropicEnv_eq hψ kind two_pos one_pos yStar,
      toReal_anisotropicEnv_eq hψ kind two_pos one_pos (y 0),
      (anisotropicProx_eq_self_iff_isMinOn hψ kind two_pos one_pos).2 hyStar_min, hprox 0,
      sub_self, powerKernel_zero kind (by norm_num), mul_zero, add_zero,
      show y 0 - yStar = r 0 • c₀ by simp [y],
      powerKernel_smul_unit_e0 kind (by norm_num) (hr_pos 0).le]
    simp only [r, Real.one_rpow, one_mul]; norm_num

/-- Positive non-vacuity witness for `PaperLib.Optimization.power_ppm_local_superlinear` on
`EuclideanSpace ℝ (Fin 2)` for both `.euclidean` and `.lp` geometries at `p = 2, nu = 2`
(order `ω = 2 > 1`) with nonzero minimizer `yStar = !₂[1, 0]`. -/
private theorem power_ppm_local_superlinear_witness (kind : PowerNormKind) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → EReal) (y : ℕ → EuclideanSpace ℝ (Fin 2))
      (yStar : EuclideanSpace ℝ (Fin 2)),
      InGamma0 ψ ∧ {z | IsMinOn ψ univ z} = {yStar} ∧ yStar ≠ 0 ∧ y 0 ≠ yStar ∧
      (∀ k, y (k + 1) = anisotropicProx ψ kind 2 1 (y k)) ∧
      (∀ k, 0 < infPowerDist kind 2 (y k) {z | IsMinOn ψ univ z}) ∧ (2 : ℝ) / (2 - 1) = 2 ∧
      (∃ K : ℕ, ∀ k ≥ K, infPowerDist kind 2 (y (k + 1)) {z | IsMinOn ψ univ z} ≤
        2 * infPowerDist kind 2 (y k) {z | IsMinOn ψ univ z} ^ (2 : ℝ)) := by
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ halfNormSq (z - yStar)
  have hψ : InGamma0 ψ := inGamma0_halfNormSq.comp_sub yStar
  have hmin_iff (z : EuclideanSpace ℝ (Fin 2)) : IsMinOn ψ univ z ↔ z = yStar := by
    rw [isMinOn_univ_iff]; refine ⟨fun hz ↦ ?_, fun h z' ↦ ?_⟩
    · have h1 := hz yStar; dsimp only [ψ] at h1
      rw [sub_self, VariationalAnalysis.halfNormSq_zero, halfNormSq_apply, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h1
      have hsq : ‖z - yStar‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
    · subst h; dsimp only [ψ]; rw [sub_self, VariationalAnalysis.halfNormSq_zero]
      exact VariationalAnalysis.halfNormSq_nonneg _
  have hYStar : {z | IsMinOn ψ univ z} = {yStar} := Set.ext hmin_iff
  have hne : {z | IsMinOn ψ univ z}.Nonempty := ⟨yStar, (hmin_iff yStar).2 rfl⟩
  have hcpt : IsCompact {z | IsMinOn ψ univ z} := hYStar ▸ isCompact_singleton
  have hyStar_min : IsMinOn ψ univ yStar := (hmin_iff yStar).2 rfl
  have hyStar_ne : yStar ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; simp [yStar] at h
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec !₂[3 / 2, 0] fun _ cur ↦
    anisotropicProx ψ kind 2 1 cur
  have hy_rec (k : ℕ) : y (k + 1) = anisotropicProx ψ kind 2 1 (y k) := rfl
  have hy0_ne : y 0 ≠ yStar := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp only [y, yStar, Matrix.cons_val_zero] at h; norm_num at h
  have hy_ne (k : ℕ) : y k ≠ yStar := by
    induction k with
    | zero => exact hy0_ne
    | succ k ih =>
      intro heq
      have hsub := powerKernelGrad_anisotropicProx_mem_subdifferential hψ kind two_pos one_pos (y k)
      rw [← hy_rec k, heq, inv_one, one_smul, subdifferential_halfNormSq_sub_self yStar,
        Set.mem_singleton_iff] at hsub
      have h2 := congrArg (powerConjKernelGrad kind 2) hsub
      rw [powerConjKernelGrad_comp_powerKernelGrad kind two_pos, powerConjKernelGrad_zero] at h2
      exact ih (sub_eq_zero.1 h2)
  have hdist_eq (z : EuclideanSpace ℝ (Fin 2)) :
      infPowerDist kind 2 z {z | IsMinOn ψ univ z} = powerNorm kind 2 (z - yStar) := by
    rw [hYStar, infPowerDist_def, Set.image_singleton, csInf_singleton]
  have hgrowth : ∀ z : EuclideanSpace ℝ (Fin 2),
      infPowerDist kind 2 z {z | IsMinOn ψ univ z} < (1 : ℝ) →
        (((ψ yStar).toReal + (1 / 2 : ℝ) *
          infPowerDist kind 2 z {z | IsMinOn ψ univ z} ^ (2 : ℝ) : ℝ) : EReal) ≤ ψ z := fun z _ ↦ by
    rw [hdist_eq, show ψ yStar = 0 by simp [ψ], EReal.toReal_zero, zero_add]
    simp only [ψ, halfNormSq_apply, EReal.coe_le_coe_iff,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith [pow_le_pow_left₀ (powerNorm_nonneg kind 2 _)
      (powerNorm_le_norm kind (by norm_num : (1 : ℝ) ≤ 2) (z - yStar)) 2]
  obtain ⟨_, K, hK⟩ := power_ppm_local_superlinear hψ kind (by norm_num) one_pos hne hcpt
    hyStar_min one_pos (by norm_num) (by norm_num) (by norm_num) hgrowth hy_rec
  have hconst_simp : ((1 : ℝ) * (1 / 2 : ℝ) ^ powerDualParam 2) ^ (-(2 : ℝ)) = 2 := by
    rw [one_mul, powerDualParam_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_neg_one]
  refine ⟨ψ, y, yStar, hψ, hYStar, hyStar_ne, hy0_ne, hy_rec, fun k ↦ ?_, by norm_num, K, ?_⟩
  · rw [hdist_eq]; exact (powerNorm_pos_iff kind (by norm_num)).2 (sub_ne_zero.2 (hy_ne k))
  · intro k hk
    have h2_eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    have hk' := hK k hk; rw [h2_eq, hconst_simp] at hk'; exact hk'

/-- Sharpness / negative witness for `PaperLib.Optimization.power_ppm_local_superlinear` at
`p = 1, nu = 2` (where `nu - 1 = 1 = p` violates `nu - 1 < p`): for `ψ = halfNormSq` on
`EuclideanSpace ℝ (Fin 2)`, `lam = 1`, `y 0 = !₂[1, 0]`, exact proximal updates satisfy
`y k = ((1 / 2 : ℝ) ^ k) • !₂[1, 0]` and `infPowerDist .euclidean 1 (y k) YStar = (1 / 2 : ℝ) ^ k`,
failing every superlinear bound `∀ k ≥ K, d_{k+1} ≤ C * d_k ^ ω` (`ω > 1`, `C > 0`). -/
private theorem power_ppm_local_superlinear_sharpness_witness :
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := halfNormSq
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • !₂[1, 0]
    let YStar : Set (EuclideanSpace ℝ (Fin 2)) := {z | IsMinOn ψ univ z}
    InGamma0 ψ ∧ YStar = {0} ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        (((ψ 0).toReal + (1 / 2 : ℝ) * infPowerDist .euclidean 1 z YStar ^ (2 : ℝ) : ℝ) : EReal) ≤
          ψ z) ∧
      (∀ k, y (k + 1) = anisotropicProx ψ .euclidean 1 1 (y k)) ∧
      (∀ k, infPowerDist .euclidean 1 (y k) YStar = (1 / 2 : ℝ) ^ k) ∧
      (∀ ω : ℝ, 1 < ω → ∀ C : ℝ, 0 < C → ∀ K : ℕ, ∃ k ≥ K,
        C * infPowerDist .euclidean 1 (y k) YStar ^ ω <
          infPowerDist .euclidean 1 (y (k + 1)) YStar) := by
  intro ψ y YStar
  have hYStar : YStar = {0} := by
    ext z; simp only [YStar, Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_univ_iff]
    refine ⟨fun hz ↦ ?_, fun h z' ↦ ?_⟩
    · have h1 := hz 0; dsimp only [ψ] at h1
      rw [VariationalAnalysis.halfNormSq_zero, halfNormSq_apply, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h1
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
    · subst h; simp only [ψ, VariationalAnalysis.halfNormSq_zero]
      exact VariationalAnalysis.halfNormSq_nonneg _
  have hdist_eq (z : EuclideanSpace ℝ (Fin 2)) : infPowerDist .euclidean 1 z YStar = ‖z‖ := by
    rw [hYStar, infPowerDist_def, Set.image_singleton, csInf_singleton,
      powerNorm_euclidean, sub_zero]
  have hgrowth (z : EuclideanSpace ℝ (Fin 2)) :
      (((ψ 0).toReal + (1 / 2 : ℝ) * infPowerDist .euclidean 1 z YStar ^ (2 : ℝ) : ℝ) : EReal) ≤
        ψ z := by
    rw [hdist_eq, show ψ 0 = 0 by simp [ψ], EReal.toReal_zero, zero_add,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp [ψ, halfNormSq_apply]
  have hprox (k : ℕ) : y (k + 1) = anisotropicProx ψ .euclidean 1 1 (y k) := by
    refine
      (mem_subdifferential_anisotropicProx_iff inGamma0_halfNormSq .euclidean one_pos one_pos).2 ?_
    rw [subdifferential_halfNormSq, Set.mem_singleton_iff, inv_one, one_smul,
      powerKernelGrad_euclidean, sub_self, Real.rpow_zero, one_smul]
    dsimp only [y]; rw [pow_succ']; module
  have hdist_k (k : ℕ) : infPowerDist .euclidean 1 (y k) YStar = (1 / 2 : ℝ) ^ k := by
    rw [hdist_eq]; dsimp only [y]
    rw [norm_smul, norm_unit_e0, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨inGamma0_halfNormSq, hYStar, hgrowth, hprox, hdist_k, fun ω hω C _hC K ↦ ?_⟩
  by_contra hall; push Not at hall
  have hbound (k : ℕ) (hk : K ≤ k) : (1 / 2 : ℝ) ≤ C * ((1 / 2 : ℝ) ^ (ω - 1)) ^ k := by
    have hk_le := hall k hk; rw [hdist_k (k + 1), hdist_k k] at hk_le
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have h1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ (1 / 2 : ℝ) k
    have h2 : ((1 / 2 : ℝ) ^ k) ^ ω = (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (ω - 1)) ^ k := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (ω - 1)) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 1; ring
    rw [h1, h2, mul_left_comm C] at hk_le; exact le_of_mul_le_mul_left hk_le hpow_pos
  have htend : Tendsto (fun k : ℕ ↦ C * ((1 / 2 : ℝ) ^ (ω - 1)) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.2 hω))).const_mul C
  linarith [ge_of_tendsto htend (eventually_atTop.2 ⟨K, hbound⟩)]

end Witnesses

end PaperLib.Optimization
