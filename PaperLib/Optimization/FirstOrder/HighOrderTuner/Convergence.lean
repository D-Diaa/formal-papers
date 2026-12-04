/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.HighOrderTuner.Basic
public import PaperLib.Optimization.Nonconvex.WeaklyConvex

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Lyapunov Stability and Convergence of the Discrete-Time High-Order Tuner

Lyapunov energy analysis, one-step descent inequalities, global convex convergence,
domain-restricted convergence, strongly convex geometric convergence, and sharpness counterexamples
for the discrete-time High-Order Tuner `PaperLib.Optimization.htIter`
(`PaperLib.Optimization.htTheta`, `PaperLib.Optimization.htNu`) on real inner product spaces,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Algebraic step identities & Lyapunov functional**: `htStep_fst_sub_snd`, `htStep_fst_sub_fst`,
  `htLyapunov`, `htLyapunov_def`, `htLyapunov_nonneg`, `htLyapunov_self`, `htLyapunov_eq_zero_iff`,
  `norm_nu_sub_sq_le_htLyapunov`, `norm_theta_sub_nu_sq_le_htLyapunov`, `norm_sub_sq_le_htLyapunov`.
- **One-step Lyapunov decrease**: `htLyapunov_step_le`, `htLyapunov_step_le_of_cocoercive`,
  `htLyapunov_succ_le_of_hasLipschitzGrad`.
- **Global convex convergence**: `antitone_htLyapunov_of_hasLipschitzGrad`,
  `norm_htTheta_sub_le_of_hasLipschitzGrad`, `sum_htStep_energy_le_of_hasLipschitzGrad`,
  `tendsto_grad_htTheta_of_hasLipschitzGrad`, `tendsto_htIter_of_hasLipschitzGrad`.
- **Domain-restricted convergence**: `htLyapunov_on_succ_le_of_cocoercive`,
  `tendsto_htIter_on_of_cocoercive`, `tendsto_htIter_on_of_convexExtension`.
- **Strongly convex exponential convergence**: `htLyapunov_succ_le_of_strongConvexOn_norm`,
  `htLyapunov_succ_le_of_strongConvexOn`, `htLyapunov_le_pow_of_strongConvexOn`,
  `norm_htNu_sub_sq_le_of_strongConvexOn`, `norm_htTheta_sub_sq_le_of_strongConvexOn`,
  `sub_le_pow_of_strongConvexOn`, `tendsto_htIter_of_strongConvexOn`.
- **Sharpness counterexamples**:
  `exists_htIter_pointwise_hessian_cycle_counterexample`,
  `exists_htIter_large_gamma_divergence_counterexample`.

## References

- J. E. Gaudio, T. E. Gibson, A. M. Annaswamy, M. A. Bolender, and E. Lavretsky,
  *A Stable High-Order Tuner for General Convex Functions*,
  IEEE Control Systems Letters 5(6):2156–2161, 2021, DOI: `10.1109/lcsys.2021.3082875`.
- Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  DOI: `10.1007/978-1-4419-8853-9`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Algebraic Step Identities and Lyapunov Functional -/

section StepIdentities

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Difference between the next primal iterate `(htStep g N β γ (θ, ν)).1` and the current
momentum state `ν`: `(θ' - ν) = (1 - β) • ((θ - ν) - (γ * β / N) • g θ)`. -/
theorem htStep_fst_sub_snd (g : E → E) (N β γ : ℝ) (θ ν : E) :
    (htStep g N β γ (θ, ν)).1 - ν = (1 - β) • ((θ - ν) - (γ * β / N) • g θ) := by
  rw [htStep_fst, htThetaBar_def]; module

/-- Primal step displacement `(htStep g N β γ (θ, ν)).1 - θ` expressed in terms of `θ - ν` and
`g θ`: `(-β) • (θ - ν) - (γ * β * (1 - β) / N) • g θ`. -/
theorem htStep_fst_sub_fst (g : E → E) (N β γ : ℝ) (θ ν : E) :
    (htStep g N β γ (θ, ν)).1 - θ = (-β) • (θ - ν) - (γ * β * (1 - β) / N) • g θ := by
  rw [htStep_fst, htThetaBar_def]; module

private lemma htTheta_succ_eq_step (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htTheta g N β γ θ₀ ν₀ (k + 1) =
      (htStep g (N k) β γ (htTheta g N β γ θ₀ ν₀ k, htNu g N β γ θ₀ ν₀ k)).1 := by
  rw [htTheta_succ, htStep_fst]

private lemma htNu_succ_eq_step (g : E → E) (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : E) (k : ℕ) :
    htNu g N β γ θ₀ ν₀ (k + 1) =
      (htStep g (N k) β γ (htTheta g N β γ θ₀ ν₀ k, htNu g N β γ θ₀ ν₀ k)).2 := by
  rw [htNu_succ_eq_sub, htStep_snd_eq, htTheta_succ_eq_step]

end StepIdentities

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- High-Order Tuner Lyapunov energy functional
`V(θ, ν) = γ⁻¹ * ‖ν - xStar‖ ^ 2 + γ⁻¹ * ‖θ - ν‖ ^ 2` relative to target `xStar`. -/
@[expose] def htLyapunov (γ : ℝ) (xStar θ ν : E) : ℝ :=
  γ⁻¹ * ‖ν - xStar‖ ^ 2 + γ⁻¹ * ‖θ - ν‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.htLyapunov`. -/
theorem htLyapunov_def (γ : ℝ) (xStar θ ν : E) :
    htLyapunov γ xStar θ ν = γ⁻¹ * ‖ν - xStar‖ ^ 2 + γ⁻¹ * ‖θ - ν‖ ^ 2 := rfl

/-- Nonnegativity of `htLyapunov` for `0 < γ`. -/
theorem htLyapunov_nonneg {γ : ℝ} (hγ : 0 < γ) (xStar θ ν : E) :
    0 ≤ htLyapunov γ xStar θ ν := by
  rw [htLyapunov_def]
  have hγ_inv : 0 ≤ γ⁻¹ := inv_nonneg.2 hγ.le
  positivity

/-- Vanishing of `htLyapunov` at the equilibrium pair `(xStar, xStar)`. -/
@[simp, grind =]
theorem htLyapunov_self (γ : ℝ) (xStar : E) : htLyapunov γ xStar xStar xStar = 0 := by
  simp [htLyapunov_def]

/-- For `0 < γ`, `htLyapunov γ xStar θ ν = 0` holds if and only if `θ = xStar` and `ν = xStar`. -/
theorem htLyapunov_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) (xStar θ ν : E) :
    htLyapunov γ xStar θ ν = 0 ↔ θ = xStar ∧ ν = xStar := by
  rw [htLyapunov_def]
  have hinv : 0 < γ⁻¹ := inv_pos.2 hγ
  constructor
  · intro h
    have h1 : 0 ≤ γ⁻¹ * ‖ν - xStar‖ ^ 2 := by positivity
    have h2 : 0 ≤ γ⁻¹ * ‖θ - ν‖ ^ 2 := by positivity
    have hν : ν = xStar := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 (by linarith : γ⁻¹ * ‖ν - xStar‖ ^ 2 = 0)).resolve_left hinv.ne')))
    have hθ : θ = ν := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 (by linarith : γ⁻¹ * ‖θ - ν‖ ^ 2 = 0)).resolve_left hinv.ne')))
    exact ⟨hθ.trans hν, hν⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Momentum error bound `‖ν - xStar‖ ^ 2 ≤ γ * htLyapunov γ xStar θ ν` for `0 < γ`. -/
theorem norm_nu_sub_sq_le_htLyapunov {γ : ℝ} (hγ : 0 < γ) (xStar θ ν : E) :
    ‖ν - xStar‖ ^ 2 ≤ γ * htLyapunov γ xStar θ ν := by
  rw [htLyapunov_def, mul_add, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
  linarith [show 0 ≤ γ * (γ⁻¹ * ‖θ - ν‖ ^ 2) by positivity]

/-- Primal-momentum discrepancy bound `‖θ - ν‖ ^ 2 ≤ γ * htLyapunov γ xStar θ ν` for `0 < γ`. -/
theorem norm_theta_sub_nu_sq_le_htLyapunov {γ : ℝ} (hγ : 0 < γ) (xStar θ ν : E) :
    ‖θ - ν‖ ^ 2 ≤ γ * htLyapunov γ xStar θ ν := by
  rw [htLyapunov_def, mul_add, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
  linarith [sq_nonneg ‖ν - xStar‖]

/-- Primal target distance bound `‖θ - xStar‖ ^ 2 ≤ 2 * γ * htLyapunov γ xStar θ ν` for
`0 < γ`. -/
theorem norm_sub_sq_le_htLyapunov {γ : ℝ} (hγ : 0 < γ) (xStar θ ν : E) :
    ‖θ - xStar‖ ^ 2 ≤ 2 * γ * htLyapunov γ xStar θ ν := by
  have htri : ‖θ - xStar‖ ≤ ‖θ - ν‖ + ‖ν - xStar‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (θ - ν) (ν - xStar)
  have hsq : ‖θ - xStar‖ ^ 2 ≤ (‖θ - ν‖ + ‖ν - xStar‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (θ - xStar), norm_nonneg (θ - ν), norm_nonneg (ν - xStar)])
      htri
  have h2 : (‖θ - ν‖ + ‖ν - xStar‖) ^ 2 ≤ 2 * (‖θ - ν‖ ^ 2 + ‖ν - xStar‖ ^ 2) := by
    nlinarith [sq_nonneg (‖θ - ν‖ - ‖ν - xStar‖)]
  have heq : 2 * γ * htLyapunov γ xStar θ ν = 2 * (‖θ - ν‖ ^ 2 + ‖ν - xStar‖ ^ 2) := by
    rw [htLyapunov_def]; field_simp [hγ.ne']; ring
  linarith

end Lyapunov

/-! ### One-Step Lyapunov Decrease -/

section OneStepDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma htStep_lyapunov_exact_diff (g : E → E) (β : ℝ) {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    (xStar θ ν : E) :
    γ * (htLyapunov γ xStar (htStep g N β γ (θ, ν)).1 (htStep g N β γ (θ, ν)).2 -
        htLyapunov γ xStar θ ν) =
      -2 * (γ / N) * ⟪g (htStep g N β γ (θ, ν)).1, (htStep g N β γ (θ, ν)).1 - xStar⟫_ℝ +
        2 * γ ^ 2 * ‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ ^ 2 +
        4 * (γ / N) * ⟪(htStep g N β γ (θ, ν)).1 - ν, g (htStep g N β γ (θ, ν)).1⟫_ℝ +
        ‖(htStep g N β γ (θ, ν)).1 - ν‖ ^ 2 - ‖θ - ν‖ ^ 2 := by
  set θ' := (htStep g N β γ (θ, ν)).1; set ν' := (htStep g N β γ (θ, ν)).2
  have hν' : ν' = ν - (γ / N) • g θ' := htStep_snd_eq g N β γ (θ, ν)
  have hν_star : ν' - xStar = (ν - xStar) - (γ / N) • g θ' := by rw [hν']; abel
  have hθ_ν' : θ' - ν' = (θ' - ν) + (γ / N) • g θ' := by rw [hν']; abel
  have hsplit : ν - xStar = (θ' - xStar) - (θ' - ν) := by abel
  have hnorm_smul : ‖(γ / N) • g θ'‖ ^ 2 = γ ^ 2 * ‖N⁻¹ • g θ'‖ ^ 2 := by
    rw [show (γ / N) • g θ' = γ • (N⁻¹ • g θ') by rw [smul_smul, div_eq_mul_inv],
      norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hdiff1 : ‖ν' - xStar‖ ^ 2 - ‖ν - xStar‖ ^ 2 =
      -2 * (γ / N) * ⟪g θ', θ' - xStar⟫_ℝ + 2 * (γ / N) * ⟪θ' - ν, g θ'⟫_ℝ +
        γ ^ 2 * ‖N⁻¹ • g θ'‖ ^ 2 := by
    rw [hν_star, norm_sub_sq_real, hnorm_smul, real_inner_smul_right, hsplit, inner_sub_left,
      real_inner_comm (θ' - xStar) (g θ')]; ring
  have hdiff2 : ‖θ' - ν'‖ ^ 2 - ‖θ - ν‖ ^ 2 =
      2 * (γ / N) * ⟪θ' - ν, g θ'⟫_ℝ + γ ^ 2 * ‖N⁻¹ • g θ'‖ ^ 2 + ‖θ' - ν‖ ^ 2 - ‖θ - ν‖ ^ 2 := by
    rw [hθ_ν', norm_add_sq_real, hnorm_smul, real_inner_smul_right]; ring
  have hlyap : γ * (htLyapunov γ xStar θ' ν' - htLyapunov γ xStar θ ν) =
      (‖ν' - xStar‖ ^ 2 - ‖ν - xStar‖ ^ 2) + (‖θ' - ν'‖ ^ 2 - ‖θ - ν‖ ^ 2) := by
    rw [htLyapunov_def, htLyapunov_def]; field_simp [hγ.ne']; ring
  have hN0 : N ≠ 0 := hN.ne'
  linarith [hlyap, hdiff1, hdiff2, hN0]

private lemma gamma_lt_one_eighth {β γ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) : γ < 1 / 8 := by
  have hbm : β * (2 - β) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.2 hβ₁)]
  exact hγ₁.trans ((div_lt_div_iff₀ (by linarith) (by norm_num)).2 (by nlinarith))

private lemma htStep_Z_le (g : E → E) {N β γ L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hLN : L ≤ N) (hN : 0 < N) {θ ν : E}
    (hlip : ‖g θ - g (htStep g N β γ (θ, ν)).1‖ ≤ L * ‖θ - (htStep g N β γ (θ, ν)).1‖) :
    7 / 8 < 1 - γ * β * (1 - β) ∧ (1 - γ * β * (1 - β))⁻¹ < 8 / 7 ∧
      ‖(htStep g N β γ (θ, ν)).1 - ν‖ ≤ (1 - β) * ‖θ - ν‖ + γ * β * (1 - β) * ‖N⁻¹ • g θ‖ ∧
      ‖N⁻¹ • g θ‖ ≤ (‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ + β * ‖θ - ν‖) / (1 - γ * β * (1 - β)) ∧
      ‖N⁻¹ • g θ‖ ^ 2 ≤ (‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ ^ 2 +
        2 * β * ‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ * ‖θ - ν‖ + β ^ 2 * ‖θ - ν‖ ^ 2) /
          (1 - γ * β * (1 - β)) ^ 2 := by
  set θ' := (htStep g N β γ (θ, ν)).1; set X := ‖N⁻¹ • g θ'‖; set Y := ‖θ - ν‖
  set Z := ‖N⁻¹ • g θ‖; set d := 1 - γ * β * (1 - β)
  have hγ_8 : γ < 1 / 8 := gamma_lt_one_eighth hβ₀ hβ₁ hγ₁
  have hβ1mβ : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
  have ha_lt : γ * β * (1 - β) < 1 / 32 := by
    have ha0 : 0 < γ * β * (1 - β) := mul_pos (mul_pos hγ₀ hβ₀) (sub_pos.2 hβ₁); nlinarith
  have hd_gt : 7 / 8 < d := by dsimp only [d]; linarith
  have hd_pos : 0 < d := by linarith
  have hd_inv : d⁻¹ < 8 / 7 := by rw [inv_lt_comm₀ hd_pos (by norm_num)]; linarith
  have hθ'_ν : ‖θ' - ν‖ ≤ (1 - β) * Y + γ * β * (1 - β) * Z := by
    rw [show θ' - ν = (1 - β) • ((θ - ν) - (γ * β / N) • g θ) from htStep_fst_sub_snd g N β γ θ ν,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hβ₁.le)]
    have hsm : (γ * β / N) • g θ = (γ * β) • (N⁻¹ • g θ) := by rw [smul_smul, div_eq_mul_inv]
    have htri := (norm_sub_le (θ - ν) ((γ * β / N) • g θ)).trans_eq (by
      rw [hsm, norm_smul, Real.norm_of_nonneg (mul_nonneg hγ₀.le hβ₀.le)])
    calc (1 - β) * ‖(θ - ν) - (γ * β / N) • g θ‖
        ≤ (1 - β) * (Y + γ * β * Z) := mul_le_mul_of_nonneg_left htri (sub_nonneg.2 hβ₁.le)
      _ = (1 - β) * Y + γ * β * (1 - β) * Z := by ring
  have hθ_θ' : ‖θ - θ'‖ ≤ β * Y + γ * β * (1 - β) * Z := by
    rw [norm_sub_rev, show θ' - θ = (-β) • (θ - ν) - (γ * β * (1 - β) / N) • g θ from
      htStep_fst_sub_fst g N β γ θ ν]
    have h1 : ‖(-β) • (θ - ν)‖ = β * Y := by rw [norm_smul, norm_neg, Real.norm_of_nonneg hβ₀.le]
    have h2 : ‖(γ * β * (1 - β) / N) • g θ‖ = γ * β * (1 - β) * Z := by
      rw [show (γ * β * (1 - β) / N) • g θ = (γ * β * (1 - β)) • (N⁻¹ • g θ) by
        rw [smul_smul, div_eq_mul_inv], norm_smul,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg hγ₀.le hβ₀.le) (sub_nonneg.2 hβ₁.le))]
    exact (norm_sub_le _ _).trans_eq (by rw [h1, h2])
  have hZ_tri : Z ≤ X + ‖N⁻¹ • (g θ - g θ')‖ := by
    calc Z = ‖N⁻¹ • g θ' + N⁻¹ • (g θ - g θ')‖ := by dsimp only [Z]; rw [← smul_add, add_sub_cancel]
      _ ≤ X + ‖N⁻¹ • (g θ - g θ')‖ := norm_add_le _ _
  have hdiff_le : ‖N⁻¹ • (g θ - g θ')‖ ≤ ‖θ - θ'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le)]
    calc N⁻¹ * ‖g θ - g θ'‖ ≤ N⁻¹ * (L * ‖θ - θ'‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
      _ ≤ N⁻¹ * (N * ‖θ - θ'‖) := by gcongr
      _ = ‖θ - θ'‖ := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have hdZ : d * Z ≤ X + β * Y := by
    have hle : Z ≤ X + (β * Y + γ * β * (1 - β) * Z) := by linarith [hZ_tri, hdiff_le, hθ_θ']
    dsimp only [d]; linarith
  have hZ_le : Z ≤ (X + β * Y) / d := (le_div_iff₀ hd_pos).2 (by linarith)
  have hZ_sq : Z ^ 2 ≤ (X ^ 2 + 2 * β * X * Y + β ^ 2 * Y ^ 2) / d ^ 2 := by
    have hsq := mul_self_le_mul_self (norm_nonneg _) hZ_le
    have hmul : ((X + β * Y) / d) * ((X + β * Y) / d) =
        (X ^ 2 + 2 * β * X * Y + β ^ 2 * Y ^ 2) / d ^ 2 := by field_simp [hd_pos.ne']; ring
    exact (show Z ^ 2 = Z * Z from sq Z).symm ▸ hsq.trans_eq hmul
  exact ⟨hd_gt, hd_inv, hθ'_ν, hZ_le, hZ_sq⟩

private lemma htStep_scalar_quad_le {β γ X Y Z : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hZ_le : Z ≤ (X + β * Y) / (1 - γ * β * (1 - β)))
    (hZ_sq : Z ^ 2 ≤ (X ^ 2 + 2 * β * X * Y + β ^ 2 * Y ^ 2) / (1 - γ * β * (1 - β)) ^ 2) :
    2 * γ ^ 2 * X ^ 2 + (4 * γ * (1 - β) * X * Y + 4 * γ ^ 2 * β * (1 - β) * X * Z) +
        (-β * (2 - β) * Y ^ 2 + 2 * γ * β * (1 - β) ^ 2 * Y * Z +
          γ ^ 2 * β ^ 2 * (1 - β) ^ 2 * Z ^ 2) ≤
      (79 / 196 : ℝ) * γ * X ^ 2 + 4 * γ * X * Y - 8 * γ * Y ^ 2 := by
  set d := 1 - γ * β * (1 - β); set r := d⁻¹
  have hγ_8 : γ < 1 / 8 := gamma_lt_one_eighth hβ₀ hβ₁ hγ₁
  have h1mβ0 : 0 ≤ 1 - β := sub_nonneg.2 hβ₁.le
  have hβ1mβ : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
  have hβ1mβ_0 : 0 ≤ β * (1 - β) := mul_nonneg hβ₀.le h1mβ0
  have hd_gt : 7 / 8 < d := by dsimp only [d]; nlinarith only [hγ_8, hβ1mβ, hγ₀, hβ1mβ_0]
  have hd_pos : 0 < d := by linarith only [hd_gt]
  have hr_pos : 0 < r := inv_pos.2 hd_pos
  have hr_lt : r < 8 / 7 := by
    dsimp only [r]; rw [inv_lt_comm₀ hd_pos (by norm_num)]; norm_num; exact hd_gt
  have hr_sq : r ^ 2 < 64 / 49 := by
    have hm := mul_self_lt_mul_self hr_pos.le hr_lt
    linarith only [hm, show r * r = r ^ 2 from (sq r).symm]
  have hβ1mβ_sq : β ^ 2 * (1 - β) ^ 2 ≤ 1 / 16 := by
    have hm := mul_self_le_mul_self hβ1mβ_0 hβ1mβ
    linarith only [hm, show (β * (1 - β)) * (β * (1 - β)) = β ^ 2 * (1 - β) ^ 2 by ring]
  have hZ_r : Z ≤ (X + β * Y) * r := by simpa only [div_eq_mul_inv, r] using hZ_le
  have hZ_sq_r : Z ^ 2 ≤ (X ^ 2 + 2 * β * X * Y + β ^ 2 * Y ^ 2) * r ^ 2 := by
    simpa only [div_eq_mul_inv, inv_pow, r] using hZ_sq
  have hXZ : X * Z ≤ (X ^ 2 + β * X * Y) * r := by
    have hm := mul_le_mul_of_nonneg_left hZ_r hX0
    linarith only [hm, show X * ((X + β * Y) * r) = (X ^ 2 + β * X * Y) * r by ring]
  have hYZ : Y * Z ≤ (X * Y + β * Y ^ 2) * r := by
    have hm := mul_le_mul_of_nonneg_left hZ_r hY0
    linarith only [hm, show Y * ((X + β * Y) * r) = (X * Y + β * Y ^ 2) * r by ring]
  have hA : 4 * γ ^ 2 * β * (1 - β) * X * Z ≤
      4 * γ ^ 2 * β * (1 - β) * ((X ^ 2 + β * X * Y) * r) := by
    rw [mul_assoc (4 * γ ^ 2 * β * (1 - β)) X Z]
    exact mul_le_mul_of_nonneg_left hXZ (by positivity)
  have hB : 2 * γ * β * (1 - β) ^ 2 * Y * Z ≤
      2 * γ * β * (1 - β) ^ 2 * ((X * Y + β * Y ^ 2) * r) := by
    rw [mul_assoc (2 * γ * β * (1 - β) ^ 2) Y Z]
    exact mul_le_mul_of_nonneg_left hYZ (by positivity)
  have hC := mul_le_mul_of_nonneg_left hZ_sq_r (by positivity : 0 ≤ γ ^ 2 * β ^ 2 * (1 - β) ^ 2)
  have halg : 2 * γ ^ 2 * X ^ 2 + 4 * γ * (1 - β) * X * Y +
      4 * γ ^ 2 * β * (1 - β) * ((X ^ 2 + β * X * Y) * r) +
      (-β * (2 - β) * Y ^ 2 + 2 * γ * β * (1 - β) ^ 2 * ((X * Y + β * Y ^ 2) * r) +
        γ ^ 2 * β ^ 2 * (1 - β) ^ 2 * ((X ^ 2 + 2 * β * X * Y + β ^ 2 * Y ^ 2) * r ^ 2)) =
      γ * (2 * γ + 4 * γ * β * (1 - β) * r + γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2) * X ^ 2 +
        γ * (4 * (1 - β) + β * (4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
          2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2)) * X * Y +
        (-β * (2 - β) + β * γ * (2 * β * (1 - β) ^ 2 * r +
          γ * β ^ 3 * (1 - β) ^ 2 * r ^ 2)) * Y ^ 2 := by ring
  have h4_bd : 4 * γ * β * (1 - β) * r ≤ 1 / 7 := by
    have hm := mul_le_mul (mul_le_mul hγ_8.le hβ1mβ hβ1mβ_0 (by norm_num))
      hr_lt.le hr_pos.le (by norm_num)
    linarith only [hm, show 4 * (γ * (β * (1 - β)) * r) = 4 * γ * β * (1 - β) * r by ring]
  have h2_sq_bd : γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2 ≤ 1 / 98 := by
    have hm := mul_le_mul (mul_le_mul hγ_8.le hβ1mβ_sq (by positivity) (by norm_num))
      hr_sq.le (sq_nonneg r) (by norm_num)
    linarith only [hm, show γ * (β ^ 2 * (1 - β) ^ 2) * r ^ 2 =
      γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2 by ring]
  have h_1mβ_r : 2 * (1 - β) ^ 2 * r ≤ 16 / 7 := by
    have hm := mul_le_mul (by nlinarith only [hβ₀, hβ₁] : (1 - β) ^ 2 ≤ 1)
      hr_lt.le hr_pos.le zero_le_one
    linarith only [hm]
  have h_2β_r : 2 * β * (1 - β) ^ 2 * r ≤ 4 / 7 := by
    have hbd : β * (1 - β) ^ 2 ≤ 1 / 4 := by
      have hm := mul_le_mul hβ1mβ (by linarith only [hβ₀] : 1 - β ≤ 1) h1mβ0 (by norm_num)
      linarith only [hm, show β * (1 - β) * (1 - β) = β * (1 - β) ^ 2 by ring]
    have hm := mul_le_mul hbd hr_lt.le hr_pos.le (by norm_num)
    linarith only [hm, show 2 * (β * (1 - β) ^ 2 * r) = 2 * β * (1 - β) ^ 2 * r by ring]
  have h_β3_r : γ * β ^ 3 * (1 - β) ^ 2 * r ^ 2 ≤ 1 / 98 := by
    have hβ3 : β ^ 3 * (1 - β) ^ 2 ≤ 1 / 16 := by
      have hm := mul_le_mul hβ₁.le hβ1mβ_sq (by positivity) zero_le_one
      linarith only [hm, show β * (β ^ 2 * (1 - β) ^ 2) = β ^ 3 * (1 - β) ^ 2 by ring]
    have hm := mul_le_mul (mul_le_mul hγ_8.le hβ3 (by positivity) (by norm_num))
      hr_sq.le (sq_nonneg r) (by norm_num)
    linarith only [hm, show γ * (β ^ 3 * (1 - β) ^ 2) * r ^ 2 =
      γ * β ^ 3 * (1 - β) ^ 2 * r ^ 2 by ring]
  have hcXX : γ * (2 * γ + 4 * γ * β * (1 - β) * r + γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2) ≤
      (79 / 196 : ℝ) * γ :=
    (mul_le_mul_of_nonneg_left (by linarith only [hγ_8, h4_bd, h2_sq_bd] :
      2 * γ + 4 * γ * β * (1 - β) * r + γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2 ≤ 79 / 196)
      hγ₀.le).trans_eq (by ring)
  have hcXY : γ * (4 * (1 - β) + β * (4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
      2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2)) ≤ 4 * γ := by
    have hm := mul_le_mul_of_nonneg_left (by linarith only [h4_bd, h_1mβ_r, h2_sq_bd] :
      4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
        2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2 ≤ 4) hβ₀.le
    exact (mul_le_mul_of_nonneg_left (by linarith only [hm] :
      4 * (1 - β) + β * (4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
        2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2) ≤ 4) hγ₀.le).trans_eq (by ring)
  have hcYY : -β * (2 - β) + β * γ * (2 * β * (1 - β) ^ 2 * r +
      γ * β ^ 3 * (1 - β) ^ 2 * r ^ 2) ≤ -8 * γ := by
    have hγ_mul : γ * (8 + β) < β * (2 - β) := (lt_div_iff₀ (by linarith only [hβ₀])).1 hγ₁
    have hm := mul_le_mul_of_nonneg_left (by linarith only [h_2β_r, h_β3_r] :
      2 * β * (1 - β) ^ 2 * r + γ * β ^ 3 * (1 - β) ^ 2 * r ^ 2 ≤ 1) (mul_nonneg hβ₀.le hγ₀.le)
    linarith only [hγ_mul, hm]
  have hX_mul := mul_le_mul_of_nonneg_right hcXX (sq_nonneg X)
  have hXY_mul : γ * (4 * (1 - β) + β * (4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
      2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2)) * X * Y ≤ 4 * γ * X * Y := by
    have hm := mul_le_mul_of_nonneg_right hcXY (mul_nonneg hX0 hY0)
    have hr1 : γ * (4 * (1 - β) + β * (4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
        2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2)) * (X * Y) =
        γ * (4 * (1 - β) + β * (4 * γ * β * (1 - β) * r + 2 * (1 - β) ^ 2 * r +
          2 * γ * β ^ 2 * (1 - β) ^ 2 * r ^ 2)) * X * Y := by ring
    linarith only [hm, hr1, show 4 * γ * (X * Y) = 4 * γ * X * Y by ring]
  have hY_mul := mul_le_mul_of_nonneg_right hcYY (sq_nonneg Y)
  linarith only [hA, hB, hC, halg, hX_mul, hXY_mul, hY_mul]

private lemma htStep_lyapunov_remainder_le (g : E → E) {N β γ L : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < β * (2 - β) / (8 + β))
    (hLN : L ≤ N) (hN : 0 < N) {θ ν : E}
    (hlip : ‖g θ - g (htStep g N β γ (θ, ν)).1‖ ≤ L * ‖θ - (htStep g N β γ (θ, ν)).1‖) :
    2 * γ ^ 2 * ‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ ^ 2 +
        4 * (γ / N) * ⟪(htStep g N β γ (θ, ν)).1 - ν, g (htStep g N β γ (θ, ν)).1⟫_ℝ +
        ‖(htStep g N β γ (θ, ν)).1 - ν‖ ^ 2 - ‖θ - ν‖ ^ 2 ≤
      (79 / 196 : ℝ) * γ * ‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ ^ 2 +
        4 * γ * ‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ * ‖θ - ν‖ - 8 * γ * ‖θ - ν‖ ^ 2 := by
  set θ' := (htStep g N β γ (θ, ν)).1; set X := ‖N⁻¹ • g θ'‖; set Y := ‖θ - ν‖
  set Z := ‖N⁻¹ • g θ‖
  obtain ⟨_, _, hθ'_ν, hZ_le, hZ_sq⟩ := htStep_Z_le g hβ₀ hβ₁ hγ₀ hγ₁ hLN hN hlip
  have hinner : 4 * (γ / N) * ⟪θ' - ν, g θ'⟫_ℝ ≤
      4 * γ * (1 - β) * X * Y + 4 * γ ^ 2 * β * (1 - β) * X * Z := by
    have hcs : ⟪θ' - ν, g θ'⟫_ℝ ≤ ‖θ' - ν‖ * ‖g θ'‖ := real_inner_le_norm _ _
    have hNX : ‖g θ'‖ = N * X := by
      dsimp only [X]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le), ← mul_assoc,
        mul_inv_cancel₀ hN.ne', one_mul]
    rw [hNX] at hcs
    have h1 : 4 * (γ / N) * ⟪θ' - ν, g θ'⟫_ℝ ≤ 4 * γ * (‖θ' - ν‖ * X) :=
      (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hN.ne'])
    have h2 : 4 * γ * (‖θ' - ν‖ * X) ≤
        4 * γ * (((1 - β) * Y + γ * β * (1 - β) * Z) * X) := by gcongr
    linarith only [h1, h2]
  have hnorm_diff : ‖θ' - ν‖ ^ 2 - Y ^ 2 ≤
      -β * (2 - β) * Y ^ 2 + 2 * γ * β * (1 - β) ^ 2 * Y * Z +
        γ ^ 2 * β ^ 2 * (1 - β) ^ 2 * Z ^ 2 := by
    have hsq : ‖θ' - ν‖ ^ 2 ≤ ((1 - β) * Y + γ * β * (1 - β) * Z) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (θ' - ν)]) hθ'_ν
    linarith only [hsq]
  have hquad := htStep_scalar_quad_le hβ₀ hβ₁ hγ₀ hγ₁ (norm_nonneg _) (norm_nonneg _) hZ_le hZ_sq
  linarith only [hinner, hnorm_diff, hquad]

/-- One-step Lyapunov decrease for `htStep` under `L`-Lipschitz gradient difference between
`θ` and `θ'` and `L`-cocoercivity of `g` at `θ'` relative to `xStar`. -/
theorem htLyapunov_step_le (g : E → E) {N β γ L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < β * (2 - β) / (8 + β)) (hL : 0 ≤ L) (hLN : L ≤ N) (hN : 0 < N)
    {xStar θ ν : E}
    (hlip : ‖g θ - g (htStep g N β γ (θ, ν)).1‖ ≤ L * ‖θ - (htStep g N β γ (θ, ν)).1‖)
    (hcoco : ‖g (htStep g N β γ (θ, ν)).1‖ ^ 2 ≤
      L * ⟪g (htStep g N β γ (θ, ν)).1, (htStep g N β γ (θ, ν)).1 - xStar⟫_ℝ) :
    let θ' := (htStep g N β γ (θ, ν)).1
    let ν' := (htStep g N β γ (θ, ν)).2
    htLyapunov γ xStar θ' ν' + (1 / 2 : ℝ) * (‖N⁻¹ • g θ'‖ ^ 2 + ‖θ - ν‖ ^ 2) ≤
      htLyapunov γ xStar θ ν := by
  intro θ' ν'; set X := ‖N⁻¹ • g θ'‖; set Y := ‖θ - ν‖
  have hbh_N : X ^ 2 ≤ N⁻¹ * ⟪g θ', θ' - xStar⟫_ℝ := by
    have hX_eq : X ^ 2 = (N⁻¹) ^ 2 * ‖g θ'‖ ^ 2 := by
      dsimp only [X]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le), mul_pow]
    rcases hL.eq_or_lt with rfl | hL_pos
    · have hg_eq0 : g θ' = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith [hcoco, sq_nonneg ‖g θ'‖]))
      simp [X, hg_eq0]
    · have hdivL : ‖g θ'‖ ^ 2 / L ≤ ⟪g θ', θ' - xStar⟫_ℝ := (div_le_iff₀ hL_pos).2 (by linarith)
      have hdivN := (div_le_div_of_nonneg_left (sq_nonneg ‖g θ'‖) hL_pos hLN).trans hdivL
      have hmul := mul_le_mul_of_nonneg_left hdivN (inv_nonneg.2 hN.le)
      rw [hX_eq]
      calc (N⁻¹) ^ 2 * ‖g θ'‖ ^ 2 = N⁻¹ * (‖g θ'‖ ^ 2 / N) := by ring
        _ ≤ N⁻¹ * ⟪g θ', θ' - xStar⟫_ℝ := hmul
  have hexact := htStep_lyapunov_exact_diff g β hN hγ₀ xStar θ ν
  have hrem := htStep_lyapunov_remainder_le g hβ₀ hβ₁ hγ₀ hγ₁ hLN hN hlip
  have hterm1 : -2 * (γ / N) * ⟪g θ', θ' - xStar⟫_ℝ ≤ -2 * γ * X ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hbh_N (by positivity : 0 ≤ 2 * γ)
    have heq : 2 * γ * (N⁻¹ * ⟪g θ', θ' - xStar⟫_ℝ) = 2 * (γ / N) * ⟪g θ', θ' - xStar⟫_ℝ := by ring
    linarith only [hm, heq]
  have hquad : γ * (htLyapunov γ xStar θ' ν' - htLyapunov γ xStar θ ν) ≤
      -(3 / 2 : ℝ) * γ * X ^ 2 + 4 * γ * X * Y - 8 * γ * Y ^ 2 := by
    have hsum : γ * (htLyapunov γ xStar θ' ν' - htLyapunov γ xStar θ ν) ≤
        (-2 + 79 / 196 : ℝ) * γ * X ^ 2 + 4 * γ * X * Y - 8 * γ * Y ^ 2 := by
      dsimp only [θ', ν', X, Y] at hexact hrem hterm1 ⊢; linarith only [hexact, hterm1, hrem]
    linarith only [hsum, mul_le_mul_of_nonneg_right (by linarith only [hγ₀] :
      (-2 + 79 / 196 : ℝ) * γ ≤ -(3 / 2 : ℝ) * γ) (sq_nonneg X)]
  have hsq_comp : -(3 / 2 : ℝ) * γ * X ^ 2 + 4 * γ * X * Y - 8 * γ * Y ^ 2 ≤
      -(γ / 2) * (X ^ 2 + Y ^ 2) := by
    have hcomp : -(3 / 2 : ℝ) * γ * X ^ 2 + 4 * γ * X * Y - 8 * γ * Y ^ 2 =
        -(γ / 2) * (X ^ 2 + Y ^ 2) - γ * (X - 2 * Y) ^ 2 - (7 / 2 : ℝ) * γ * Y ^ 2 := by ring
    linarith only [hcomp, show 0 ≤ γ * (X - 2 * Y) ^ 2 by positivity,
      show 0 ≤ (7 / 2 : ℝ) * γ * Y ^ 2 by positivity]
  exact (mul_le_mul_iff_right₀ hγ₀).1 (by linarith only [hquad.trans hsq_comp])

/-- Cocoercive form of `htLyapunov_step_le` explicitly assuming `g xStar = 0`. -/
theorem htLyapunov_step_le_of_cocoercive (g : E → E) {N β γ L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < β * (2 - β) / (8 + β)) (hL : 0 ≤ L) (hLN : L ≤ N) (hN : 0 < N)
    {xStar θ ν : E} (hg_star : g xStar = 0)
    (hlip : ‖g θ - g (htStep g N β γ (θ, ν)).1‖ ≤ L * ‖θ - (htStep g N β γ (θ, ν)).1‖)
    (hcoco : ‖g (htStep g N β γ (θ, ν)).1 - g xStar‖ ^ 2 ≤
      L * ⟪g (htStep g N β γ (θ, ν)).1 - g xStar, (htStep g N β γ (θ, ν)).1 - xStar⟫_ℝ) :
    let θ' := (htStep g N β γ (θ, ν)).1
    let ν' := (htStep g N β γ (θ, ν)).2
    htLyapunov γ xStar θ' ν' + (1 / 2 : ℝ) * (‖N⁻¹ • g θ'‖ ^ 2 + ‖θ - ν‖ ^ 2) ≤
      htLyapunov γ xStar θ ν := by
  rw [hg_star, sub_zero] at hcoco
  exact htLyapunov_step_le g hβ₀ hβ₁ hγ₀ hγ₁ hL hLN hN hlip hcoco

private lemma baillon_haddad_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hL_pos
  · have hlip := hsmooth.lipschitz x y
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    simp [hlip, ← hL0]
  · exact TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL_pos hf hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq x y

/-- One-step Lyapunov decrease along `htTheta` and `htNu` for a globally convex `L`-smooth
objective `f` with gradient `g` and global minimizer `xStar`. -/
theorem htLyapunov_succ_le_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L β γ : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    {k : ℕ} (hNk : 0 < N k) (hLNk : L ≤ N k) :
    htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ (k + 1)) (htNu g N β γ θ₀ ν₀ (k + 1)) +
      (1 / 2 : ℝ) * (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
      htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) := by
  have hg_star : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  rw [htTheta_succ_eq_step, htNu_succ_eq_step]
  exact htLyapunov_step_le_of_cocoercive g hβ₀ hβ₁ hγ₀ hγ₁ hsmooth.nonneg hLNk hNk hg_star
    (hsmooth.lipschitz _ _) (baillon_haddad_of_hasLipschitzGrad hf hsmooth _ xStar)

end OneStepDecrease

/-! ### Global Convergence for Smooth Convex Objectives -/

section GlobalConvexConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along a smooth convex objective with `0 < N k` and `L ≤ N k`, the High-Order Tuner Lyapunov
sequence `k ↦ htLyapunov γ xStar (htTheta ... k) (htNu ... k)` is antitone. -/
theorem antitone_htLyapunov_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L β γ : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) :
    Antitone (fun k : ℕ ↦
      htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hstep := htLyapunov_succ_le_of_hasLipschitzGrad hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin
      (hN k).1 (hN k).2 (θ₀ := θ₀) (ν₀ := ν₀)
    have hnn : 0 ≤ (1 / 2 : ℝ) * (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) := by positivity
    linarith

/-- Uniform iterate boundedness for the High-Order Tuner on globally convex `L`-smooth
objectives: `‖htTheta ... k - xStar‖ ≤ Real.sqrt (2 * γ * htLyapunov γ xStar θ₀ ν₀)`. -/
theorem norm_htTheta_sub_le_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L β γ : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) (k : ℕ) :
    ‖htTheta g N β γ θ₀ ν₀ k - xStar‖ ≤ Real.sqrt (2 * γ * htLyapunov γ xStar θ₀ ν₀) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hanti := antitone_htLyapunov_of_hasLipschitzGrad hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin hN
    (θ₀ := θ₀) (ν₀ := ν₀) (Nat.zero_le k)
  dsimp only at hanti; rw [htTheta_zero, htNu_zero] at hanti
  exact (norm_sub_sq_le_htLyapunov hγ₀ xStar (htTheta g N β γ θ₀ ν₀ k)
    (htNu g N β γ θ₀ ν₀ k)).trans (mul_le_mul_of_nonneg_left hanti (by positivity))

/-- Partial-sum energy bound for the High-Order Tuner on globally convex `L`-smooth objectives:
`∑ k ∈ Finset.range K, (‖(N k)⁻¹ • g (θ_{k+1})‖ ^ 2 + ‖θ_k - ν_k‖ ^ 2) ≤ 2 * V_0`. -/
theorem sum_htStep_energy_le_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L β γ : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
      2 * htLyapunov γ xStar θ₀ ν₀ := by
  let V : ℕ → ℝ := fun k ↦ htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k)
  have hsum : ∑ k ∈ Finset.range K,
      (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
      ∑ k ∈ Finset.range K, 2 * (V k - V (k + 1)) :=
    Finset.sum_le_sum fun k _ ↦ by
      have hstep := htLyapunov_succ_le_of_hasLipschitzGrad hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin
        (hN k).1 (hN k).2 (θ₀ := θ₀) (ν₀ := ν₀)
      dsimp only [V]; linarith
  rw [← Finset.mul_sum, Finset.sum_range_sub' V K] at hsum
  linarith [htLyapunov_nonneg hγ₀ xStar (htTheta g N β γ θ₀ ν₀ K) (htNu g N β γ θ₀ ν₀ K),
    show V 0 = htLyapunov γ xStar θ₀ ν₀ by simp [V]]

private lemma tendsto_grad_zero_of_sum_energy_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : F → F) (N : ℕ → ℝ) (θ : ℕ → F) (ν : ℕ → F) {B Nmax : ℝ}
    (hNmax : 0 < Nmax) (hN_pos : ∀ k : ℕ, 0 < N k) (hN_le : ∀ k : ℕ, N k ≤ Nmax)
    (hsum : ∀ K : ℕ, ∑ k ∈ Finset.range K, (‖(N k)⁻¹ • g (θ (k + 1))‖ ^ 2 + ‖θ k - ν k‖ ^ 2) ≤ B) :
    Tendsto (fun k ↦ g (θ k)) atTop (𝓝 0) := by
  have hs := summable_of_sum_range_le (fun k ↦ by positivity) hsum
  have hnorm_sq_lim : Tendsto (fun k : ℕ ↦ ‖(N k)⁻¹ • g (θ (k + 1))‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs.tendsto_atTop_zero
      (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
  have hgrad_sq_le : ∀ k : ℕ,
      ‖g (θ (k + 1))‖ ^ 2 ≤ Nmax ^ 2 * ‖(N k)⁻¹ • g (θ (k + 1))‖ ^ 2 := fun k ↦ by
    have heq : ‖g (θ (k + 1))‖ = N k * ‖(N k)⁻¹ • g (θ (k + 1))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN_pos k).le), ← mul_assoc,
        mul_inv_cancel₀ (hN_pos k).ne', one_mul]
    rw [heq, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hN_pos k, hNmax]) (hN_le k))
      (sq_nonneg _)
  have hgrad_sq_lim : Tendsto (fun k : ℕ ↦ ‖g (θ (k + 1))‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hnorm_sq_lim.const_mul (Nmax ^ 2)
    rw [mul_zero] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ sq_nonneg _) hgrad_sq_le
  have hgrad_norm_lim : Tendsto (fun k : ℕ ↦ ‖g (θ (k + 1))‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hgrad_sq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  exact (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_iff_norm_tendsto_zero.2 hgrad_norm_lim)

/-- Gradient convergence `g (htTheta ... k) → 0` for globally convex `L`-smooth objectives when
the normalization sequence is uniformly bounded above by `Nmax > 0`. -/
theorem tendsto_grad_htTheta_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) (hN_le : ∀ k : ℕ, N k ≤ Nmax) :
    Tendsto (fun k : ℕ ↦ g (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 0) :=
  tendsto_grad_zero_of_sum_energy_bound g N (htTheta g N β γ θ₀ ν₀) (htNu g N β γ θ₀ ν₀)
    hNmax (fun k ↦ (hN k).1) hN_le
    (sum_htStep_energy_le_of_hasLipschitzGrad hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin hN)

private lemma htIter_energy_and_value_of_step {f : E → ℝ} {g : E → E} {N : ℕ → ℝ} {β γ Nmax : ℝ}
    {xStar θ₀ ν₀ : E} (hγ₀ : 0 < γ) (hNmax : 0 < Nmax) (hN_pos : ∀ k : ℕ, 0 < N k)
    (hN_le : ∀ k : ℕ, N k ≤ Nmax)
    (hstep : ∀ k : ℕ,
      htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ (k + 1)) (htNu g N β γ θ₀ ν₀ (k + 1)) +
        (1 / 2 : ℝ) * (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
          ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
        htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k))
    (hmin : ∀ k : ℕ, f xStar ≤ f (htTheta g N β γ θ₀ ν₀ k))
    (htan : ∀ k : ℕ, f (htTheta g N β γ θ₀ ν₀ k) +
      ⟪g (htTheta g N β γ θ₀ ν₀ k), xStar - htTheta g N β γ θ₀ ν₀ k⟫_ℝ ≤ f xStar) :
    Tendsto (fun k : ℕ ↦ g (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f xStar)) := by
  let V : ℕ → ℝ := fun k ↦ htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k)
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have hk := hstep k
    have hnn : 0 ≤ (1 / 2 : ℝ) * (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) := by positivity
    linarith
  have hsum : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
      2 * htLyapunov γ xStar θ₀ ν₀ := fun K ↦ by
    have hle : ∑ k ∈ Finset.range K,
        (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
          ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
        ∑ k ∈ Finset.range K, 2 * (V k - V (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
    rw [← Finset.mul_sum, Finset.sum_range_sub' V K] at hle
    linarith [htLyapunov_nonneg hγ₀ xStar (htTheta g N β γ θ₀ ν₀ K) (htNu g N β γ θ₀ ν₀ K),
      show V 0 = htLyapunov γ xStar θ₀ ν₀ by simp [V]]
  have hgrad : Tendsto (fun k : ℕ ↦ g (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 0) :=
    tendsto_grad_zero_of_sum_energy_bound g N (htTheta g N β γ θ₀ ν₀) (htNu g N β γ θ₀ ν₀)
      hNmax hN_pos hN_le hsum
  refine ⟨hgrad, ?_⟩
  set R : ℝ := Real.sqrt (2 * γ * htLyapunov γ xStar θ₀ ν₀)
  have hR_lim := ((tendsto_zero_iff_norm_tendsto_zero.1 hgrad).mul_const R).add_const (f xStar)
  rw [zero_mul, zero_add] at hR_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_lim hmin (fun k ↦ ?_)
  have hbd : ‖htTheta g N β γ θ₀ ν₀ k - xStar‖ ≤ R := Real.le_sqrt_of_sq_le <|
    (norm_sub_sq_le_htLyapunov hγ₀ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k)).trans
      (mul_le_mul_of_nonneg_left ((show V 0 = htLyapunov γ xStar θ₀ ν₀ by simp [V]) ▸
        hanti (Nat.zero_le k)) (by positivity))
  have hcs := real_inner_le_norm (g (htTheta g N β γ θ₀ ν₀ k)) (htTheta g N β γ θ₀ ν₀ k - xStar)
  have hneg : -⟪g (htTheta g N β γ θ₀ ν₀ k), xStar - htTheta g N β γ θ₀ ν₀ k⟫_ℝ =
      ⟪g (htTheta g N β γ θ₀ ν₀ k), htTheta g N β γ θ₀ ν₀ k - xStar⟫_ℝ := by
    rw [show xStar - htTheta g N β γ θ₀ ν₀ k = -(htTheta g N β γ θ₀ ν₀ k - xStar) by abel,
      inner_neg_right, neg_neg]
  linarith [htan k, mul_le_mul_of_nonneg_left hbd (norm_nonneg (g (htTheta g N β γ θ₀ ν₀ k)))]

/-- Global function-value convergence `f (htTheta ... k) → f xStar` for the discrete-time
High-Order Tuner on globally convex `L`-smooth objectives. -/
theorem tendsto_htIter_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) (hN_le : ∀ k : ℕ, N k ≤ Nmax) :
    Tendsto (fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f xStar)) :=
  (htIter_energy_and_value_of_step hγ₀ hNmax (fun k ↦ (hN k).1) hN_le
    (fun k ↦ htLyapunov_succ_le_of_hasLipschitzGrad hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin
      (hN k).1 (hN k).2)
    (fun _ ↦ hmin (mem_univ _))
    (fun k ↦ hf.add_inner_le_of_hasFDerivAt
      (hsmooth.hasFDerivAt (htTheta g N β γ θ₀ ν₀ k)) xStar)).2

end GlobalConvexConvergence

/-! ### Domain-Restricted Convergence on Invariant Sets -/

section DomainRestrictedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step Lyapunov decrease on a domain `Ω` along an invariant HT trajectory under gradient
Lipschitz continuity and cocoercivity on `Ω` with `g xStar = 0`. -/
theorem htLyapunov_on_succ_le_of_cocoercive {Ω : Set E} {f : E → ℝ} {g : E → E}
    {L β γ : ℝ} {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hLip : PaperLib.Optimization.IsLipschitzGradOn L f g Ω)
    (hxStar : xStar ∈ Ω) (hg_star : g xStar = 0)
    (hcoco : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ)
    (hθ_mem : ∀ k : ℕ, htTheta g N β γ θ₀ ν₀ k ∈ Ω) {k : ℕ} (hNk : 0 < N k) (hLNk : L ≤ N k) :
    htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ (k + 1)) (htNu g N β γ θ₀ ν₀ (k + 1)) +
      (1 / 2 : ℝ) * (‖(N k)⁻¹ • g (htTheta g N β γ θ₀ ν₀ (k + 1))‖ ^ 2 +
        ‖htTheta g N β γ θ₀ ν₀ k - htNu g N β γ θ₀ ν₀ k‖ ^ 2) ≤
      htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) := by
  have hk0 : htTheta g N β γ θ₀ ν₀ k ∈ Ω := hθ_mem k
  have hk1 : (htStep g (N k) β γ (htTheta g N β γ θ₀ ν₀ k, htNu g N β γ θ₀ ν₀ k)).1 ∈ Ω := by
    rw [← htTheta_succ_eq_step]; exact hθ_mem (k + 1)
  rw [htTheta_succ_eq_step, htNu_succ_eq_step]
  exact htLyapunov_step_le_of_cocoercive g hβ₀ hβ₁ hγ₀ hγ₁ hLip.nonneg hLNk hNk hg_star
    (hLip.lipschitz hk0 hk1) (hcoco _ hk1 _ hxStar)

/-- Domain-restricted convergence along an invariant HT trajectory under convexity,
`IsLipschitzGradOn`, and gradient cocoercivity on `Ω`. -/
theorem tendsto_htIter_on_of_cocoercive {Ω : Set E} {f : E → ℝ} {g : E → E}
    {L β γ Nmax : ℝ} {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : ConvexOn ℝ Ω f)
    (hLip : PaperLib.Optimization.IsLipschitzGradOn L f g Ω) (hxStar : xStar ∈ Ω)
    (hmin : IsMinOn f Ω xStar) (hg_star : g xStar = 0)
    (hcoco : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ)
    (hθ_mem : ∀ k : ℕ, htTheta g N β γ θ₀ ν₀ k ∈ Ω) (hNmax : 0 < Nmax)
    (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) (hN_le : ∀ k : ℕ, N k ≤ Nmax) :
    Tendsto (fun k : ℕ ↦ g (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f xStar)) :=
  htIter_energy_and_value_of_step hγ₀ hNmax (fun k ↦ (hN k).1) hN_le
    (fun k ↦ htLyapunov_on_succ_le_of_cocoercive hβ₀ hβ₁ hγ₀ hγ₁ hLip hxStar hg_star hcoco
      hθ_mem (hN k).1 (hN k).2)
    (fun k ↦ hmin (hθ_mem k))
    (fun k ↦ by
      have hk := hθ_mem k
      simpa only [zero_div, zero_mul, add_zero, innerSL_apply_apply] using
        (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hk hxStar
          (hLip.hasFDerivAt hk).hasFDerivWithinAt)

private lemma htIter_eq_of_eqOn {F : Type*} [AddCommGroup F] [Module ℝ F] {g G : F → F}
    {Ω : Set F} (N : ℕ → ℝ) (β γ : ℝ) (θ₀ ν₀ : F) (hGeq : EqOn G g Ω)
    (hθ_mem : ∀ k : ℕ, htTheta g N β γ θ₀ ν₀ k ∈ Ω) (k : ℕ) :
    htIter g N β γ θ₀ ν₀ k = htIter G N β γ θ₀ ν₀ k := by
  induction k with
  | zero => rw [htIter_zero, htIter_zero]
  | succ k ih =>
    rw [htIter_succ, htIter_succ, ← ih]
    have hk_mem : (htIter g N β γ θ₀ ν₀ k).1 ∈ Ω := by rw [← htTheta_def]; exact hθ_mem k
    have hθ_succ : (htStep g (N k) β γ (htIter g N β γ θ₀ ν₀ k)).1 =
        (htStep G (N k) β γ (htIter g N β γ θ₀ ν₀ k)).1 := by
      rw [htStep_fst, htStep_fst, htThetaBar_def, htThetaBar_def, hGeq hk_mem]
    have hk1_mem : (htStep g (N k) β γ (htIter g N β γ θ₀ ν₀ k)).1 ∈ Ω := by
      have h1 := hθ_mem (k + 1); rwa [htTheta_def, htIter_succ] at h1
    ext
    · exact hθ_succ
    · rw [htStep_snd_eq, htStep_snd_eq, ← hθ_succ, hGeq hk1_mem]

/-- Domain-restricted convergence on an invariant set `Ω` admitting a global convex `L`-smooth
extension `(F, G)` agreeing with `(f, g)` on `Ω`. -/
theorem tendsto_htIter_on_of_convexExtension {Ω : Set E} {f : E → ℝ} {g : E → E}
    {L β γ Nmax : ℝ} {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hxStar : xStar ∈ Ω) (hg_star : g xStar = 0)
    (hθ_mem : ∀ k : ℕ, htTheta g N β γ θ₀ ν₀ k ∈ Ω)
    (hext : ∃ F : E → ℝ, ∃ G : E → E, ConvexOn ℝ univ F ∧ TauCeti.HasLipschitzGrad L F G ∧
      EqOn F f Ω ∧ EqOn G g Ω)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k) (hN_le : ∀ k : ℕ, N k ≤ Nmax) :
    Tendsto (fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f xStar)) := by
  obtain ⟨F, G, hF_conv, hF_smooth, hFeq, hGeq⟩ := hext
  have hG_star : G xStar = 0 := by rw [hGeq hxStar, hg_star]
  have hF_min : IsMinOn F univ xStar := fun y _ ↦ by
    simpa [hG_star] using hF_conv.add_inner_le_of_hasFDerivAt (hF_smooth.hasFDerivAt xStar) y
  have hlim := tendsto_htIter_of_hasLipschitzGrad hβ₀ hβ₁ hγ₀ hγ₁ hF_conv hF_smooth hF_min
    hNmax hN hN_le (θ₀ := θ₀) (ν₀ := ν₀)
  have hcongr : (fun k : ℕ ↦ F (htTheta G N β γ θ₀ ν₀ k)) =
      fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k) := funext fun k ↦ by
    have heq := htIter_eq_of_eqOn N β γ θ₀ ν₀ hGeq hθ_mem k
    rw [htTheta_def, ← heq, ← htTheta_def, hFeq (hθ_mem k)]
  rwa [hcongr, hFeq hxStar] at hlim

end DomainRestrictedConvergence

/-! ### Exponential Convergence for Strongly Convex Smooth Objectives -/

section StronglyConvexConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma htStep_norm_nu_sub_sq_le (g : E → E) {N β γ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < β * (2 - β) / (8 + β)) {xStar θ ν : E}
    (hd_gt : 7 / 8 < 1 - γ * β * (1 - β)) (hd_inv : (1 - γ * β * (1 - β))⁻¹ < 8 / 7)
    (hZ_le : ‖N⁻¹ • g θ‖ ≤
      (‖N⁻¹ • g (htStep g N β γ (θ, ν)).1‖ + β * ‖θ - ν‖) / (1 - γ * β * (1 - β))) :
    let θ' := (htStep g N β γ (θ, ν)).1
    ‖ν - xStar‖ ^ 2 ≤
      2 * ‖θ' - xStar‖ ^ 2 + (1 / 100 : ℝ) * ‖N⁻¹ • g θ'‖ ^ 2 + 4 * ‖θ - ν‖ ^ 2 := by
  intro θ'
  set X := ‖N⁻¹ • g θ'‖; set Y := ‖θ - ν‖; set Z := ‖N⁻¹ • g θ‖
  set d := 1 - γ * β * (1 - β)
  have hθ'_ν : ‖θ' - ν‖ ≤ (1 / 28 : ℝ) * X + Y := by
    rw [show θ' - ν = (1 - β) • ((θ - ν) - (γ * β / N) • g θ) from htStep_fst_sub_snd g N β γ θ ν,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hβ₁.le)]
    have hsm : (γ * β / N) • g θ = (γ * β) • (N⁻¹ • g θ) := by rw [smul_smul, div_eq_mul_inv]
    have htri : ‖(θ - ν) - (γ * β / N) • g θ‖ ≤ Y + γ * β * Z := by
      rw [hsm]; exact (norm_sub_le (θ - ν) _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hγ₀.le hβ₀.le)])
    have h1 : (1 - β) * ‖(θ - ν) - (γ * β / N) • g θ‖ ≤
        (1 - β) * Y + γ * β * (1 - β) * ((X + β * Y) / d) := by
      have hm1 := mul_le_mul_of_nonneg_left htri (sub_nonneg.2 hβ₁.le)
      have hm2 := mul_le_mul_of_nonneg_left hZ_le
        (mul_nonneg (mul_nonneg hγ₀.le hβ₀.le) (sub_nonneg.2 hβ₁.le))
      linarith only [hm1, hm2, show (1 - β) * (Y + γ * β * Z) =
        (1 - β) * Y + γ * β * (1 - β) * Z by ring]
    have hγ_8 : γ < 1 / 8 := gamma_lt_one_eighth hβ₀ hβ₁ hγ₁
    have hd_pos : 0 < d := by dsimp only [d]; linarith only [hd_gt]
    have hγd : γ * d⁻¹ ≤ 1 / 7 := by
      linarith only [mul_le_mul hγ_8.le hd_inv.le (inv_nonneg.2 hd_pos.le) (by norm_num)]
    have hβ1mβ : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
    have hcoefX : γ * β * (1 - β) * d⁻¹ ≤ 1 / 28 := by
      have hm := mul_le_mul hγd hβ1mβ (mul_nonneg hβ₀.le (sub_nonneg.2 hβ₁.le)) (by norm_num)
      linarith only [hm, show γ * d⁻¹ * (β * (1 - β)) = γ * β * (1 - β) * d⁻¹ by ring]
    have hcoefY : (1 - β) + γ * β ^ 2 * (1 - β) * d⁻¹ ≤ 1 := by
      have hβ2 : β ^ 2 * (1 - β) ≤ β := by
        have hm := mul_le_mul_of_nonneg_left (by linarith only [hβ1mβ] : β * (1 - β) ≤ 1) hβ₀.le
        linarith only [hm, show β * (β * (1 - β)) = β ^ 2 * (1 - β) by ring]
      have hm1 := mul_le_mul_of_nonneg_left hβ2 (mul_nonneg hγ₀.le (inv_nonneg.2 hd_pos.le))
      have hm2 := mul_le_mul_of_nonneg_right hγd hβ₀.le
      linarith only [hm1, hm2, hβ₀, show γ * d⁻¹ * (β ^ 2 * (1 - β)) =
        γ * β ^ 2 * (1 - β) * d⁻¹ by ring]
    have hX_mul := mul_le_mul_of_nonneg_right hcoefX (norm_nonneg (N⁻¹ • g θ'))
    have hY_mul := mul_le_mul_of_nonneg_right hcoefY (norm_nonneg (θ - ν))
    have hid : (1 - β) * Y + γ * β * (1 - β) * ((X + β * Y) / d) =
        γ * β * (1 - β) * d⁻¹ * X + ((1 - β) + γ * β ^ 2 * (1 - β) * d⁻¹) * Y := by ring
    linarith only [h1, hX_mul, hY_mul, hid]
  have htri : ‖ν - xStar‖ ≤ ‖θ' - xStar‖ + ‖θ' - ν‖ := by
    simpa only [sub_sub_sub_cancel_left] using norm_sub_le (θ' - xStar) (θ' - ν)
  have hnn1 : -(‖θ' - xStar‖ + ‖θ' - ν‖) ≤ ‖ν - xStar‖ := by
    linarith only [norm_nonneg (ν - xStar), norm_nonneg (θ' - xStar), norm_nonneg (θ' - ν)]
  have hsq : ‖ν - xStar‖ ^ 2 ≤ (‖θ' - xStar‖ + ‖θ' - ν‖) ^ 2 := sq_le_sq' hnn1 htri
  have h2 : (‖θ' - xStar‖ + ‖θ' - ν‖) ^ 2 ≤ 2 * ‖θ' - xStar‖ ^ 2 + 2 * ‖θ' - ν‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖θ' - xStar‖ - ‖θ' - ν‖)]
  have hnn2 : -((1 / 28 : ℝ) * X + Y) ≤ ‖θ' - ν‖ := by
    linarith only [norm_nonneg (θ' - ν), norm_nonneg (N⁻¹ • g θ'), norm_nonneg (θ - ν)]
  have hθ'_ν_sq : ‖θ' - ν‖ ^ 2 ≤ ((1 / 28 : ℝ) * X + Y) ^ 2 := sq_le_sq' hnn2 hθ'_ν
  have h2' : 2 * ((1 / 28 : ℝ) * X + Y) ^ 2 ≤ (1 / 100 : ℝ) * X ^ 2 + 4 * Y ^ 2 := by
    nlinarith only [sq_nonneg ((1 / 28 : ℝ) * X - Y), sq_nonneg X]
  linarith only [hsq, h2, hθ'_ν_sq, h2']

/-- One-step contraction of `htLyapunov` with per-step factor `1 - γ * μ / (10 * N k)` for
`μ`-strongly convex `L`-smooth objectives (`0 < μ`, `0 < N k`, `L ≤ N k`). -/
theorem htLyapunov_succ_le_of_strongConvexOn_norm {f : E → ℝ} {g : E → E} {μ L β γ : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    {k : ℕ} (hNk : 0 < N k) (hLNk : L ≤ N k) :
    htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ (k + 1)) (htNu g N β γ θ₀ ν₀ (k + 1)) ≤
      (1 - γ * μ / (10 * N k)) *
        htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (htTheta g N β γ θ₀ ν₀ (k + 1)) xStar,
      Subsingleton.elim (htNu g N β γ θ₀ ν₀ (k + 1)) xStar,
      Subsingleton.elim (htTheta g N β γ θ₀ ν₀ k) xStar,
      Subsingleton.elim (htNu g N β γ θ₀ ν₀ k) xStar, htLyapunov_self, mul_zero]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hL_pos : 0 < L := hμ.trans_le hμL
    have hg_star : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
    set θ := htTheta g N β γ θ₀ ν₀ k; set ν := htNu g N β γ θ₀ ν₀ k
    set θ' := htTheta g N β γ θ₀ ν₀ (k + 1); set ν' := htNu g N β γ θ₀ ν₀ (k + 1)
    have hθ'_step : θ' = (htStep g (N k) β γ (θ, ν)).1 := htTheta_succ_eq_step g N β γ θ₀ ν₀ k
    have hν'_step : ν' = (htStep g (N k) β γ (θ, ν)).2 := htNu_succ_eq_step g N β γ θ₀ ν₀ k
    set X := ‖(N k)⁻¹ • g θ'‖; set Y := ‖θ - ν‖
    have hlip_step : ‖g θ - g (htStep g (N k) β γ (θ, ν)).1‖ ≤
        L * ‖θ - (htStep g (N k) β γ (θ, ν)).1‖ := hθ'_step ▸ hsmooth.lipschitz θ θ'
    obtain ⟨hd_gt, hd_inv, _, hZ_le, _⟩ := htStep_Z_le g hβ₀ hβ₁ hγ₀ hγ₁ hLNk hNk hlip_step
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hμ hL_pos hf hsmooth θ' xStar
    rw [hg_star, sub_zero] at hnest
    have hμ_half : μ / 2 ≤ μ * L / (μ + L) := by
      rw [div_le_div_iff₀ (by norm_num) (add_pos hμ hL_pos)]; nlinarith only [hμ, hμL]
    have hinv_half : (2 * N k)⁻¹ ≤ 1 / (μ + L) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (add_pos hμ hL_pos)]
      nlinarith only [hμL, hLNk]
    have hnest_N : μ / 2 * ‖θ' - xStar‖ ^ 2 + (2 * N k)⁻¹ * ‖g θ'‖ ^ 2 ≤ ⟪g θ', θ' - xStar⟫_ℝ := by
      linarith [mul_le_mul_of_nonneg_right hμ_half (sq_nonneg ‖θ' - xStar‖),
        mul_le_mul_of_nonneg_right hinv_half (sq_nonneg ‖g θ'‖)]
    have hX_eq : X ^ 2 = (N k)⁻¹ ^ 2 * ‖g θ'‖ ^ 2 := by
      dsimp only [X]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNk.le), mul_pow]
    have hterm1 : -2 * (γ / N k) * ⟪g θ', θ' - xStar⟫_ℝ ≤
        -(γ * μ / N k) * ‖θ' - xStar‖ ^ 2 - γ * X ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hnest_N (by positivity : 0 ≤ 2 * (γ / N k))
      have heq1 : 2 * (γ / N k) * (μ / 2 * ‖θ' - xStar‖ ^ 2 + (2 * N k)⁻¹ * ‖g θ'‖ ^ 2) =
          γ * μ / N k * ‖θ' - xStar‖ ^ 2 + γ * X ^ 2 := by rw [hX_eq]; field_simp [hNk.ne']
      linarith only [hmul, heq1]
    have hexact := htStep_lyapunov_exact_diff g β hNk hγ₀ xStar θ ν
    have hrem := htStep_lyapunov_remainder_le g hβ₀ hβ₁ hγ₀ hγ₁ hLNk hNk hlip_step
    rw [← hθ'_step, ← hν'_step] at hexact; rw [← hθ'_step] at hrem
    have hmid_γ : γ * (htLyapunov γ xStar θ' ν' - htLyapunov γ xStar θ ν) ≤
        γ * (-(μ / N k * ‖θ' - xStar‖ ^ 2 + (1 / 32 : ℝ) * X ^ 2 + (1 / 2 : ℝ) * Y ^ 2)) := by
      have hsum : γ * (htLyapunov γ xStar θ' ν' - htLyapunov γ xStar θ ν) ≤
          -(γ * μ / N k) * ‖θ' - xStar‖ ^ 2 - (117 / 196 : ℝ) * γ * X ^ 2 +
            4 * γ * X * Y - 8 * γ * Y ^ 2 := by
        dsimp only [X, Y] at hexact hrem hterm1 ⊢; linarith only [hexact, hterm1, hrem]
      have hcomp : -((117 / 196 : ℝ) - 1 / 32) * X ^ 2 + 4 * X * Y - (8 - 1 / 2) * Y ^ 2 ≤ 0 := by
        have hsq : 0 ≤ (3 / 4 * X - 8 / 3 * Y) ^ 2 + (7 / 18 : ℝ) * Y ^ 2 := by positivity
        have hid : (3 / 4 * X - 8 / 3 * Y) ^ 2 + (7 / 18 : ℝ) * Y ^ 2 =
            (9 / 16 : ℝ) * X ^ 2 - 4 * X * Y + (15 / 2 : ℝ) * Y ^ 2 := by ring
        linarith only [hsq, hid, mul_nonpos_of_nonpos_of_nonneg (by norm_num :
          (9 / 16 : ℝ) - ((117 / 196 : ℝ) - 1 / 32) ≤ 0) (sq_nonneg X)]
      have hmul := mul_le_mul_of_nonneg_left hcomp hγ₀.le
      linarith only [hsum, hmul, show -(γ * μ / N k) * ‖θ' - xStar‖ ^ 2 -
          (117 / 196 : ℝ) * γ * X ^ 2 + 4 * γ * X * Y - 8 * γ * Y ^ 2 -
          γ * (-((117 / 196 : ℝ) - 1 / 32) * X ^ 2 + 4 * X * Y - (8 - 1 / 2) * Y ^ 2) =
        γ * (-(μ / N k * ‖θ' - xStar‖ ^ 2 + (1 / 32 : ℝ) * X ^ 2 + (1 / 2 : ℝ) * Y ^ 2)) by ring]
    have hmid := (mul_le_mul_iff_right₀ hγ₀).1 hmid_γ
    have hν_star_sq := htStep_norm_nu_sub_sq_le g hβ₀ hβ₁ hγ₀ hγ₁ hd_gt hd_inv hZ_le
      (xStar := xStar)
    rw [← hθ'_step] at hν_star_sq
    have hμN_le : μ / (10 * N k) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hμL, hLNk]
    have hV_mul : μ / (10 * N k) * (‖ν - xStar‖ ^ 2 + Y ^ 2) ≤
        μ / N k * ‖θ' - xStar‖ ^ 2 + (1 / 32 : ℝ) * X ^ 2 + (1 / 2 : ℝ) * Y ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hν_star_sq] :
        ‖ν - xStar‖ ^ 2 + Y ^ 2 ≤ 2 * ‖θ' - xStar‖ ^ 2 + (1 / 100 : ℝ) * X ^ 2 + 5 * Y ^ 2)
        (by positivity : 0 ≤ μ / (10 * N k))
      have h1 : μ / (10 * N k) * (2 * ‖θ' - xStar‖ ^ 2) ≤ μ / N k * ‖θ' - xStar‖ ^ 2 := by
        rw [show μ / (10 * N k) * (2 * ‖θ' - xStar‖ ^ 2) =
          (1 / 5) * (μ / N k * ‖θ' - xStar‖ ^ 2) by ring]
        linarith only [show 0 ≤ μ / N k * ‖θ' - xStar‖ ^ 2 by positivity]
      have h2 : μ / (10 * N k) * ((1 / 100 : ℝ) * X ^ 2) ≤ (1 / 32 : ℝ) * X ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hμN_le (by positivity : 0 ≤ (1 / 100 : ℝ) * X ^ 2)
        have hnum := mul_le_mul_of_nonneg_right (by norm_num : (1 / 10 : ℝ) * (1 / 100) ≤ 1 / 32)
          (sq_nonneg X)
        linarith only [hm, hnum]
      have h3 : μ / (10 * N k) * (5 * Y ^ 2) ≤ (1 / 2 : ℝ) * Y ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hμN_le (by positivity : 0 ≤ 5 * Y ^ 2)
        linarith only [hm]
      have hdist : μ / (10 * N k) * (2 * ‖θ' - xStar‖ ^ 2 + (1 / 100 : ℝ) * X ^ 2 + 5 * Y ^ 2) =
          μ / (10 * N k) * (2 * ‖θ' - xStar‖ ^ 2) + μ / (10 * N k) * ((1 / 100 : ℝ) * X ^ 2) +
            μ / (10 * N k) * (5 * Y ^ 2) := by ring
      linarith only [hm1, hdist, h1, h2, h3]
    have hV_eq : γ * μ / (10 * N k) * htLyapunov γ xStar θ ν =
        μ / (10 * N k) * (‖ν - xStar‖ ^ 2 + Y ^ 2) := by
      rw [htLyapunov_def]; field_simp [hγ₀.ne']; rfl
    have hexp : (1 - γ * μ / (10 * N k)) * htLyapunov γ xStar θ ν =
        htLyapunov γ xStar θ ν - γ * μ / (10 * N k) * htLyapunov γ xStar θ ν := by ring
    linarith only [hmid, hV_mul, hV_eq, hexp]

/-- One-step contraction of `htLyapunov` with uniform rate `1 - γ * μ / (10 * Nmax)` for
`μ`-strongly convex `L`-smooth objectives (`0 < μ`, `0 < N k`, `L ≤ N k ≤ Nmax`, `0 < Nmax`). -/
theorem htLyapunov_succ_le_of_strongConvexOn {f : E → ℝ} {g : E → E} {μ L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) {k : ℕ} (hNk : 0 < N k) (hLNk : L ≤ N k) (hN_le : N k ≤ Nmax) :
    htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ (k + 1)) (htNu g N β γ θ₀ ν₀ (k + 1)) ≤
      (1 - γ * μ / (10 * Nmax)) *
        htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) := by
  have hstep := htLyapunov_succ_le_of_strongConvexOn_norm hμ hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin
    hNk hLNk (θ₀ := θ₀) (ν₀ := ν₀)
  have hdiv : γ * μ / (10 * Nmax) ≤ γ * μ / (10 * N k) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hNmax) (mul_pos (by norm_num) hNk)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hN_le]) (mul_nonneg hγ₀.le hμ.le)
  exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith only [hdiv])
    (htLyapunov_nonneg hγ₀ _ _ _))

/-- Geometric Lyapunov decay `V_k ≤ (1 - γ * μ / (10 * Nmax)) ^ k * V_0` for `μ`-strongly convex
`L`-smooth objectives. -/
theorem htLyapunov_le_pow_of_strongConvexOn {f : E → ℝ} {g : E → E} {μ L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k ∧ N k ≤ Nmax) (k : ℕ) :
    htLyapunov γ xStar (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) ≤
      (1 - γ * μ / (10 * Nmax)) ^ k * htLyapunov γ xStar θ₀ ν₀ := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (htTheta g N β γ θ₀ ν₀ k) xStar,
      Subsingleton.elim (htNu g N β γ θ₀ ν₀ k) xStar,
      Subsingleton.elim θ₀ xStar, Subsingleton.elim ν₀ xStar, htLyapunov_self, mul_zero]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hN0 : L ≤ Nmax := (hN 0).2.1.trans (hN 0).2.2
    have hγ8 : γ < 1 / 8 := gamma_lt_one_eighth hβ₀ hβ₁ hγ₁
    have hρ_nonneg : 0 ≤ 1 - γ * μ / (10 * Nmax) := by
      have : γ * μ / (10 * Nmax) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
      linarith
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := htLyapunov_succ_le_of_strongConvexOn hμ hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin
        hNmax (hN k).1 (hN k).2.1 (hN k).2.2 (θ₀ := θ₀) (ν₀ := ν₀)
      rw [pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hρ_nonneg)

/-- Geometric decay of squared momentum error `‖ν_k - xStar‖ ^ 2 ≤ γ * ρ ^ k * V_0` for
`μ`-strongly convex `L`-smooth objectives. -/
theorem norm_htNu_sub_sq_le_of_strongConvexOn {f : E → ℝ} {g : E → E} {μ L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k ∧ N k ≤ Nmax) (k : ℕ) :
    ‖htNu g N β γ θ₀ ν₀ k - xStar‖ ^ 2 ≤
      γ * (1 - γ * μ / (10 * Nmax)) ^ k * htLyapunov γ xStar θ₀ ν₀ := by
  have h1 := norm_nu_sub_sq_le_htLyapunov hγ₀ xStar (htTheta g N β γ θ₀ ν₀ k)
    (htNu g N β γ θ₀ ν₀ k)
  have h2 := htLyapunov_le_pow_of_strongConvexOn hμ hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin hNmax hN
    (θ₀ := θ₀) (ν₀ := ν₀) k
  nlinarith [hγ₀]

/-- Geometric decay of squared primal iterate error `‖θ_k - xStar‖ ^ 2 ≤ 2 * γ * ρ ^ k * V_0` for
`μ`-strongly convex `L`-smooth objectives. -/
theorem norm_htTheta_sub_sq_le_of_strongConvexOn {f : E → ℝ} {g : E → E} {μ L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k ∧ N k ≤ Nmax) (k : ℕ) :
    ‖htTheta g N β γ θ₀ ν₀ k - xStar‖ ^ 2 ≤
      2 * γ * (1 - γ * μ / (10 * Nmax)) ^ k * htLyapunov γ xStar θ₀ ν₀ := by
  have h1 := norm_sub_sq_le_htLyapunov hγ₀ xStar (htTheta g N β γ θ₀ ν₀ k)
    (htNu g N β γ θ₀ ν₀ k)
  have h2 := htLyapunov_le_pow_of_strongConvexOn hμ hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin hNmax hN
    (θ₀ := θ₀) (ν₀ := ν₀) k
  nlinarith [hγ₀]

/-- Geometric decay of objective suboptimality `f θ_k - f xStar ≤ L * γ * ρ ^ k * V_0` for
`μ`-strongly convex `L`-smooth objectives. -/
theorem sub_le_pow_of_strongConvexOn {f : E → ℝ} {g : E → E} {μ L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k ∧ N k ≤ Nmax) (k : ℕ) :
    f (htTheta g N β γ θ₀ ν₀ k) - f xStar ≤
      L * γ * (1 - γ * μ / (10 * Nmax)) ^ k * htLyapunov γ xStar θ₀ ν₀ := by
  have hsub := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (htTheta g N β γ θ₀ ν₀ k)
  have hnorm := norm_htTheta_sub_sq_le_of_strongConvexOn hμ hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin
    hNmax hN (θ₀ := θ₀) (ν₀ := ν₀) k
  have hmul := mul_le_mul_of_nonneg_left hnorm (div_nonneg hsmooth.nonneg zero_le_two)
  linarith [hsub, hmul]

/-- Exponential convergence `f (htTheta ... k) → f xStar` for `μ`-strongly convex `L`-smooth
objectives. -/
theorem tendsto_htIter_of_strongConvexOn {f : E → ℝ} {g : E → E} {μ L β γ Nmax : ℝ}
    {N : ℕ → ℝ} {xStar θ₀ ν₀ : E} (hμ : 0 < μ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < β * (2 - β) / (8 + β)) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hNmax : 0 < Nmax) (hN : ∀ k : ℕ, 0 < N k ∧ L ≤ N k ∧ N k ≤ Nmax) :
    Tendsto (fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f xStar)) := by
  by_cases hsub : Subsingleton E
  · have hconst : (fun k : ℕ ↦ f (htTheta g N β γ θ₀ ν₀ k)) = fun _ ↦ f xStar :=
      funext fun k ↦ by rw [Subsingleton.elim (htTheta g N β γ θ₀ ν₀ k) xStar]
    rw [hconst]; exact tendsto_const_nhds
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hN0 : L ≤ Nmax := (hN 0).2.1.trans (hN 0).2.2
    have hγ8 : γ < 1 / 8 := gamma_lt_one_eighth hβ₀ hβ₁ hγ₁
    have hρ_nonneg : 0 ≤ 1 - γ * μ / (10 * Nmax) := by
      have : γ * μ / (10 * Nmax) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
      linarith
    have hρ_lt : 1 - γ * μ / (10 * Nmax) < 1 := by
      have : 0 < γ * μ / (10 * Nmax) := div_pos (mul_pos hγ₀ hμ) (by positivity)
      linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt
    have hrhs := ((hpow.const_mul (L * γ)).mul_const (htLyapunov γ xStar θ₀ ν₀)).add_const (f xStar)
    simp only [mul_zero, zero_mul, zero_add] at hrhs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun k ↦ hmin (mem_univ _)) (fun k ↦ ?_)
    linarith [sub_le_pow_of_strongConvexOn hμ hβ₀ hβ₁ hγ₀ hγ₁ hf hsmooth hmin hNmax hN
      (θ₀ := θ₀) (ν₀ := ν₀) k]

end StronglyConvexConvergence

/-! ### Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive 2D convergence witness on `EuclideanSpace ℝ (Fin 2)` for the anisotropic quadratic
`f(θ) = (θ 0 ^ 2 + 2 * θ 1 ^ 2) / 2` (`μ = 1`, `L = 2`, `β = 1 / 2`, `γ = 1 / 12`, `N = 3`). -/
private theorem exists_htIter_stronglyConvex_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun θ ↦ (θ 0 ^ 2 + 2 * θ 1 ^ 2) / 2
    let g : E → E := fun θ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then θ 0 else 2 * θ 1)
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 12
    let N : ℕ → ℝ := fun _ ↦ 3
    let θ₀ : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ 1)
    let ν₀ : E := 0
    StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 2 f g ∧
      IsMinOn f univ 0 ∧
      0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < β * (2 - β) / (8 + β) ∧
      (∀ k : ℕ, 0 < N k ∧ 2 ≤ N k ∧ N k ≤ 3) ∧
      htLyapunov γ 0 θ₀ ν₀ = 24 ∧
      (∀ k : ℕ, htLyapunov γ 0 (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) ≤
        (359 / 360 : ℝ) ^ k * 24) ∧
      (∀ k : ℕ, ‖htTheta g N β γ θ₀ ν₀ k‖ ^ 2 ≤ (1 / 6 : ℝ) * (359 / 360 : ℝ) ^ k * 24) ∧
      Tendsto (fun k ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f 0)) := by
  intro E f g β γ N θ₀ ν₀
  let L₀ : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let L₁ : E →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hL0 (x : E) : L₀ x = x 0 := rfl
  have hL1 (x : E) : L₁ x = x 1 := rfl
  have hf_sc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hshift : (fun θ : E ↦ f θ - 1 / 2 * ‖θ‖ ^ 2) = fun θ : E ↦ (1 / 2 : ℝ) * (L₁ θ) ^ 2 := by
      ext θ
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [one_div, Fin.isValue, Real.norm_eq_abs, sq_abs]
      rw [hL1 θ]; dsimp only [f]; ring
    rw [hshift]
    exact ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap L₁.toLinearMap).smul
      (by norm_num)
  have hsmooth : TauCeti.HasLipschitzGrad 2 f g := by
    refine ⟨by norm_num, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
    · have hfd0 : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * L₀ x ^ 2) (θ 0 • L₀) θ := by
        refine (((L₀.hasFDerivAt (x := θ)).pow 2).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
        ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]; rw [hL0 θ, hL0 v]; ring
      have hfd1 : HasFDerivAt (fun x : E ↦ L₁ x ^ 2) ((2 * θ 1) • L₁) θ := by
        refine ((L₁.hasFDerivAt (x := θ)).pow 2).congr_fderiv ?_
        ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]; rw [hL1 θ, hL1 v]; ring
      have hfeq : f = fun x : E ↦ (1 / 2 : ℝ) * L₀ x ^ 2 + L₁ x ^ 2 := by
        ext x; rw [hL0 x, hL1 x]; dsimp only [f]; ring
      rw [hfeq]; refine (hfd0.add hfd1).congr_fderiv ?_; ext v
      have hv : ⟪g θ, v⟫_ℝ = θ 0 * v 0 + 2 * θ 1 * v 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Fin.isValue, g, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
          RCLike.inner_apply, conj_trivial]
        ring
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hv]; rw [hL0 v, hL1 v]
    · have hg_sq : ‖g θ - g θ'‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖θ - θ'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have h0 : (g θ - g θ') 0 = θ 0 - θ' 0 := by change g θ 0 - g θ' 0 = _; simp [g]
        have h1 : (g θ - g θ') 1 = 2 * θ 1 - 2 * θ' 1 := by change g θ 1 - g θ' 1 = _; simp [g]
        have hd0 : (θ - θ') 0 = θ 0 - θ' 0 := rfl
        have hd1 : (θ - θ') 1 = θ 1 - θ' 1 := rfl
        rw [h0, h1, hd0, hd1]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (θ 1 - θ' 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by simpa [mul_pow] using hg_sq)
  have hmin : IsMinOn f univ 0 := fun θ _ ↦ by
    change f 0 ≤ f θ
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0]; dsimp only [f]; positivity
  have hβ₀ : (0 : ℝ) < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  have hγ₀ : (0 : ℝ) < γ := by norm_num [γ]
  have hγ₁ : γ < β * (2 - β) / (8 + β) := by norm_num [β, γ]
  have hN : ∀ k : ℕ, 0 < N k ∧ 2 ≤ N k ∧ N k ≤ 3 := fun _ ↦ by norm_num [N]
  have hV0 : htLyapunov γ 0 θ₀ ν₀ = 24 := by
    rw [htLyapunov_def]
    have hnorm : ‖θ₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θ₀]; norm_num
    simp only [ν₀, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, hnorm, γ]; norm_num
  have hV_pow : ∀ k : ℕ, htLyapunov γ 0 (htTheta g N β γ θ₀ ν₀ k) (htNu g N β γ θ₀ ν₀ k) ≤
      (359 / 360 : ℝ) ^ k * 24 := fun k ↦ by
    have h := htLyapunov_le_pow_of_strongConvexOn (μ := 1) (L := 2) (Nmax := 3)
      zero_lt_one hβ₀ hβ₁ hγ₀ hγ₁ hf_sc hsmooth hmin (by norm_num) hN (θ₀ := θ₀) (ν₀ := ν₀) k
    have hrate : (1 - (1 / 12 : ℝ) * 1 / (10 * 3)) = 359 / 360 := by norm_num
    simpa only [γ, hrate, hV0] using h
  have hθ_pow : ∀ k : ℕ, ‖htTheta g N β γ θ₀ ν₀ k‖ ^ 2 ≤
      (1 / 6 : ℝ) * (359 / 360 : ℝ) ^ k * 24 := fun k ↦ by
    have h := norm_htTheta_sub_sq_le_of_strongConvexOn (μ := 1) (L := 2) (Nmax := 3)
      zero_lt_one hβ₀ hβ₁ hγ₀ hγ₁ hf_sc hsmooth hmin (by norm_num) hN (θ₀ := θ₀) (ν₀ := ν₀) k
    have hrate : (1 - (1 / 12 : ℝ) * 1 / (10 * 3)) = 359 / 360 := by norm_num
    have h2γ : 2 * γ = 1 / 6 := by norm_num [γ]
    simpa only [sub_zero, γ, hrate, hV0, h2γ] using h
  exact ⟨hf_sc, hsmooth, hmin, hβ₀, hβ₁, hγ₀, hγ₁, hN, hV0, hV_pow, hθ_pow,
    tendsto_htIter_of_strongConvexOn (μ := 1) (L := 2) (Nmax := 3)
      zero_lt_one hβ₀ hβ₁ hγ₀ hγ₁ hf_sc hsmooth hmin (by norm_num) hN (θ₀ := θ₀) (ν₀ := ν₀)⟩

private lemma half_sq_real_props :
    StrongConvexOn univ 1 (fun x : ℝ ↦ x ^ 2 / 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) id ∧
      IsMinOn (fun x : ℝ ↦ x ^ 2 / 2) univ 0 := by
  refine ⟨?_, ?_, fun x _ ↦ by change (0 : ℝ) ^ 2 / 2 ≤ x ^ 2 / 2; norm_num; positivity⟩
  · rw [strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) convex_univ using 1
    ext x; simp; ring
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const 2
      rwa [show ((2 : ℕ) * x ^ (2 - 1)) / 2 = x by push_cast; ring] at hp
    refine hd.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [RCLike.inner_apply]

/-- Counterexample showing that the `γ` factor in the contraction rate `1 - γ * μ / (10 * Nmax)`
is essential: for `f(x) = x ^ 2 / 2` (`μ = L = 1`) with `β = 1 / 2`,
`γ = 1 / 1000 < β * (2 - β) / (8 + β)`, `N = 1`, and `(θ₀, ν₀) = (1, 1)`, one has
`(1 - 1 / (10 * 1)) * htLyapunov γ 0 θ₀ ν₀ < htLyapunov γ 0 (htTheta ... 1) (htNu ... 1)`. -/
private theorem not_htLyapunov_succ_le_without_gamma_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := id
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 1000
    let N : ℕ → ℝ := fun _ ↦ 1
    let θ₀ : ℝ := 1
    let ν₀ : ℝ := 1
    StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsMinOn f univ 0 ∧
      0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < β * (2 - β) / (8 + β) ∧
      (∀ k : ℕ, 0 < N k ∧ 1 ≤ N k ∧ N k ≤ 1) ∧
      (1 - 1 / (10 * 1 : ℝ)) * htLyapunov γ 0 θ₀ ν₀ <
        htLyapunov γ 0 (htTheta g N β γ θ₀ ν₀ 1) (htNu g N β γ θ₀ ν₀ 1) := by
  intro f g β γ N θ₀ ν₀
  obtain ⟨hf_sc, hsmooth, hmin⟩ := half_sq_real_props
  refine ⟨hf_sc, hsmooth, hmin, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, ?_⟩
  have hθ1 : htTheta g N β γ θ₀ ν₀ 1 = 3999 / 4000 := by
    rw [htTheta_succ_eq_step, htStep_fst, htThetaBar_def]
    norm_num [g, β, γ, N, θ₀, ν₀]
  have hν1 : htNu g N β γ θ₀ ν₀ 1 = 3996001 / 4000000 := by
    rw [htNu_succ_eq_step, htStep_snd_eq, ← htTheta_succ_eq_step, hθ1]
    norm_num [g, γ, N, ν₀]
  rw [hθ1, hν1, htLyapunov_def, htLyapunov_def]
  norm_num [γ, θ₀, ν₀]

private def smoothedHuber (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 300 * x ^ 2 - 50 * x ^ 4 else 400 * |x| - 150

private def smoothedHuberDeriv (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 600 * x - 200 * x ^ 3 else if 1 < x then 400 else -400

private def smoothedHuberSecond (x : ℝ) : ℝ := max 0 (600 * (1 - x ^ 2))

private lemma hasDerivAt_piecewise_hub {f f' p qL qR : ℝ → ℝ}
    (hp : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt p (f' x) x)
    (hqL : ∀ x ≤ (-1 : ℝ), HasDerivAt qL (f' x) x)
    (hqR : ∀ x ≥ (1 : ℝ), HasDerivAt qR (f' x) x)
    (h_in : ∀ x : ℝ, |x| ≤ 1 → f x = p x)
    (h_left : ∀ x : ℝ, x ≤ -1 → f x = qL x)
    (h_right : ∀ x : ℝ, 1 ≤ x → f x = qR x) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  by_cases h1 : x < -1
  · exact (hqL x h1.le).congr_of_eventuallyEq <|
      eventually_of_mem (Iio_mem_nhds h1) fun t ht ↦ h_left t (le_of_lt ht)
  · by_cases h2 : x = -1
    · subst h2
      have hL : HasDerivWithinAt f (f' (-1)) (Iic (-1)) (-1) :=
        (hqL (-1) le_rfl).hasDerivWithinAt.congr (fun t ht ↦ h_left t ht) (h_left (-1) le_rfl)
      have hR : HasDerivWithinAt f (f' (-1)) (Ici (-1)) (-1) :=
        (hp (-1) (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          (eventually_of_mem (Ico_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1))
            fun t ht ↦ h_in t (abs_le.2 ⟨ht.1, ht.2.le⟩)) le_rfl
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (-1 : ℝ))]; exact hL.union hR
    · by_cases h3 : x < 1
      · have hgt : -1 < x := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
        exact (hp x ⟨hgt.le, h3.le⟩).congr_of_eventuallyEq <|
          eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, h3⟩)
            fun t ht ↦ h_in t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      · by_cases h4 : x = 1
        · subst h4
          have hL : HasDerivWithinAt f (f' 1) (Iic 1) 1 :=
            (hp 1 (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
              (eventually_of_mem (Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1))
                fun t ht ↦ h_in t (abs_le.2 ⟨ht.1.le, ht.2⟩)) le_rfl
          have hR : HasDerivWithinAt f (f' 1) (Ici 1) 1 :=
            (hqR 1 le_rfl).hasDerivWithinAt.congr (fun t ht ↦ h_right t ht) (h_right 1 le_rfl)
          rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR
        · have hgt : 1 < x := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h4)
          exact (hqR x hgt.le).congr_of_eventuallyEq <|
            eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ h_right t (le_of_lt ht)

private lemma hasDerivAt_smoothedHuber (x : ℝ) :
    HasDerivAt smoothedHuber (smoothedHuberDeriv x) x := by
  let p : ℝ → ℝ := fun t ↦ 300 * t ^ 2 - 50 * t ^ 4
  let qL : ℝ → ℝ := fun t ↦ -400 * t - 150
  let qR : ℝ → ℝ := fun t ↦ 400 * t - 150
  refine hasDerivAt_piecewise_hub (p := p) (qL := qL) (qR := qR) ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro t ht
    have hsub := ((hasDerivAt_pow 2 t).const_mul 300).fun_sub ((hasDerivAt_pow 4 t).const_mul 50)
    have hp' : HasDerivAt p (600 * t - 200 * t ^ 3) t := by
      rwa [show 300 * ((2 : ℕ) * t ^ (2 - 1)) - 50 * ((4 : ℕ) * t ^ (4 - 1)) =
        600 * t - 200 * t ^ 3 by push_cast; ring] at hsub
    simpa [smoothedHuberDeriv, abs_le.2 ht] using hp'
  · intro t ht
    have hq : HasDerivAt qL (-400) t := by
      have hid := (hasDerivAt_id' t).const_mul (-400 : ℝ)
      rw [mul_one] at hid; exact hid.sub_const 150
    rcases ht.eq_or_lt with rfl | hlt
    · have hd : smoothedHuberDeriv (-1) = -400 := by simp [smoothedHuberDeriv]; norm_num
      rwa [hd]
    · simpa [smoothedHuberDeriv, not_le.2 (lt_abs.2 (Or.inr (by linarith : 1 < -t))),
        show ¬ (1 < t) by linarith] using hq
  · intro t ht
    have hq : HasDerivAt qR 400 t := by
      have hid := (hasDerivAt_id' t).const_mul (400 : ℝ)
      rw [mul_one] at hid; exact hid.sub_const 150
    rcases ht.eq_or_lt with rfl | hlt
    · have hd : smoothedHuberDeriv 1 = 400 := by simp [smoothedHuberDeriv]; norm_num
      rwa [hd]
    · simpa [smoothedHuberDeriv, not_le.2 (lt_abs.2 (Or.inl hlt)), hlt] using hq
  · intro t ht; simp [smoothedHuber, ht, p]
  · intro t ht; rcases ht.eq_or_lt with rfl | hlt
    · simp [smoothedHuber, qL]; norm_num
    · have hnot : ¬ (|t| ≤ 1) := not_le.2 (lt_abs.2 (Or.inr (by linarith)))
      rw [smoothedHuber, ite_eq_right_iff.2 fun h ↦ absurd h hnot, abs_of_neg (by linarith : t < 0)]
      dsimp only [qL]; ring
  · intro t ht; rcases ht.eq_or_lt with rfl | hlt
    · simp [smoothedHuber, qR]; norm_num
    · have hnot : ¬ (|t| ≤ 1) := not_le.2 (lt_abs.2 (Or.inl hlt))
      rw [smoothedHuber, ite_eq_right_iff.2 fun h ↦ absurd h hnot, abs_of_pos (by linarith : 0 < t)]

private lemma hasDerivAt_smoothedHuberDeriv (x : ℝ) :
    HasDerivAt smoothedHuberDeriv (smoothedHuberSecond x) x := by
  let p₁ : ℝ → ℝ := fun t ↦ 600 * t - 200 * t ^ 3
  refine hasDerivAt_piecewise_hub (p := p₁) (qL := fun _ ↦ -400) (qR := fun _ ↦ 400)
    ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro t ht
    have hsub := ((hasDerivAt_id' t).const_mul 600).fun_sub ((hasDerivAt_pow 3 t).const_mul 200)
    have hp : HasDerivAt p₁ (600 * (1 - t ^ 2)) t := by
      rwa [show 600 * 1 - 200 * ((3 : ℕ) * t ^ (3 - 1)) = 600 * (1 - t ^ 2) by
        push_cast; ring] at hsub
    simpa [smoothedHuberSecond, max_eq_right (by nlinarith [ht.1, ht.2] : 0 ≤ 600 * (1 - t ^ 2))]
      using hp
  · intro t ht; simpa [smoothedHuberSecond, max_eq_left (by nlinarith : 600 * (1 - t ^ 2) ≤ 0)]
      using hasDerivAt_const t (-400 : ℝ)
  · intro t ht; simpa [smoothedHuberSecond, max_eq_left (by nlinarith : 600 * (1 - t ^ 2) ≤ 0)]
      using hasDerivAt_const t (400 : ℝ)
  · intro t ht; simp [smoothedHuberDeriv, ht, p₁]
  · intro t ht; rcases ht.eq_or_lt with rfl | hlt
    · simp [smoothedHuberDeriv]; norm_num
    · simp [smoothedHuberDeriv, not_le.2 (lt_abs.2 (Or.inr (by linarith : 1 < -t))),
        show ¬ (1 < t) by linarith]
  · intro t ht; rcases ht.eq_or_lt with rfl | hlt
    · simp [smoothedHuberDeriv]; norm_num
    · simp [smoothedHuberDeriv, not_le.2 (lt_abs.2 (Or.inl hlt)), hlt]

private def smoothedHuberCycleTraj : ℕ → ℝ × ℝ
  | 0 => (14, 0)
  | k + 1 => htStep smoothedHuberDeriv (1 + smoothedHuberSecond (smoothedHuberCycleTraj k).1)
      (1 / 2) (1 / 20) (smoothedHuberCycleTraj k)

private lemma smoothedHuberCycleTraj_eval :
    smoothedHuberCycleTraj 0 = (14, 0) ∧ smoothedHuberCycleTraj 1 = (2, -20) ∧
    smoothedHuberCycleTraj 2 = (-14, 0) ∧ smoothedHuberCycleTraj 3 = (-2, 20) ∧
    smoothedHuberCycleTraj 4 = (14, 0) := by
  have h0 : smoothedHuberCycleTraj 0 = (14, 0) := rfl
  have h1 : smoothedHuberCycleTraj 1 = (2, -20) := by
    rw [smoothedHuberCycleTraj, h0]
    ext <;> simp [htStep_fst, htThetaBar_def, smoothedHuberDeriv, smoothedHuberSecond] <;> norm_num
  have h2 : smoothedHuberCycleTraj 2 = (-14, 0) := by
    rw [smoothedHuberCycleTraj, h1]
    ext <;> simp [htStep_fst, htThetaBar_def, smoothedHuberDeriv, smoothedHuberSecond] <;> norm_num
  have h3 : smoothedHuberCycleTraj 3 = (-2, 20) := by
    rw [smoothedHuberCycleTraj, h2]
    ext <;> simp [htStep_fst, htThetaBar_def, smoothedHuberDeriv, smoothedHuberSecond] <;> norm_num
  have h4 : smoothedHuberCycleTraj 4 = (14, 0) := by
    rw [smoothedHuberCycleTraj, h3]
    ext <;> simp [htStep_fst, htThetaBar_def, smoothedHuberDeriv, smoothedHuberSecond] <;> norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma smoothedHuberCycleTraj_step (k : ℕ) :
    smoothedHuberCycleTraj (k + 4) = smoothedHuberCycleTraj k := by
  induction k with
  | zero => exact smoothedHuberCycleTraj_eval.2.2.2.2.trans smoothedHuberCycleTraj_eval.1.symm
  | succ k ih => rw [show k + 1 + 4 = (k + 4) + 1 from rfl, smoothedHuberCycleTraj, ih]; rfl

/-- Counterexample showing that global domination `L ≤ N k` is essential: the `C^2` convex
`600`-smooth Huber-type function `f(x) = 300x^2 - 50x^4` (`|x| ≤ 1`), `400|x| - 150` (`|x| > 1`)
with valid gains `β = 1/2`, `γ = 1/20` and pointwise Hessian normalization
`N k = 1 + deriv (deriv f) (θ_k)` enters an exact period-4 cycle `(14, 0) ↦ (2, -20) ↦ (-14, 0) ↦
(-2, 20) ↦ (14, 0)` and fails to converge to `f 0 = 0`. -/
theorem exists_htIter_pointwise_hessian_cycle_counterexample :
    let f : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then 300 * x ^ 2 - 50 * x ^ 4 else 400 * |x| - 150
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 20
    ∃ (N : ℕ → ℝ) (θ₀ ν₀ : ℝ),
      ContDiff ℝ 2 f ∧
      ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad 600 f (deriv f) ∧
      IsMinOn f univ 0 ∧ (∀ x : ℝ, IsMinOn f univ x → x = 0) ∧
      0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < β * (2 - β) / (8 + β) ∧
      (∀ k : ℕ, N k = 1 + deriv (deriv f) (htTheta (deriv f) N β γ θ₀ ν₀ k)) ∧
      (∀ k : ℕ, 0 < N k) ∧
      htIter (deriv f) N β γ θ₀ ν₀ 0 = (14, 0) ∧
      htIter (deriv f) N β γ θ₀ ν₀ 1 = (2, -20) ∧
      htIter (deriv f) N β γ θ₀ ν₀ 2 = (-14, 0) ∧
      htIter (deriv f) N β γ θ₀ ν₀ 3 = (-2, 20) ∧
      htIter (deriv f) N β γ θ₀ ν₀ 4 = (14, 0) ∧
      (∀ k : ℕ, htIter (deriv f) N β γ θ₀ ν₀ (k + 4) = htIter (deriv f) N β γ θ₀ ν₀ k) ∧
      ¬ Tendsto (fun k ↦ f (htTheta (deriv f) N β γ θ₀ ν₀ k)) atTop (𝓝 (f 0)) := by
  intro f β γ
  have hf_eq : f = smoothedHuber := rfl
  have hderiv1 : deriv f = smoothedHuberDeriv := funext fun x ↦ (hasDerivAt_smoothedHuber x).deriv
  have hderiv2 : deriv (deriv f) = smoothedHuberSecond := by
    rw [hderiv1]; exact funext fun x ↦ (hasDerivAt_smoothedHuberDeriv x).deriv
  have hc2 : ContDiff ℝ 2 f := by
    rw [hf_eq, show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_smoothedHuber x).differentiableAt, by simp, ?_⟩
    rw [show deriv smoothedHuber = smoothedHuberDeriv from hderiv1,
      show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_smoothedHuberDeriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv smoothedHuberDeriv = smoothedHuberSecond from
      funext fun x ↦ (hasDerivAt_smoothedHuberDeriv x).deriv, contDiff_zero]
    unfold smoothedHuberSecond; fun_prop
  have hconv : ConvexOn ℝ univ f := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_smoothedHuber x).continuousAt).continuousOn
    (fun x _ ↦ (hasDerivAt_smoothedHuber x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_smoothedHuberDeriv x).hasDerivWithinAt) (fun _ _ ↦ le_max_left _ _)
  have hsmooth : TauCeti.HasLipschitzGrad 600 f (deriv f) := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hderiv1]; refine (hasDerivAt_smoothedHuber x).hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [RCLike.inner_apply]
    · rw [hderiv1]
      refine convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hasDerivAt_smoothedHuberDeriv z).differentiableAt) (fun z _ ↦ ?_)
        (mem_univ y) (mem_univ x)
      rw [(hasDerivAt_smoothedHuberDeriv z).deriv]; unfold smoothedHuberSecond
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (by nlinarith [sq_nonneg z])
  have hpos_of_ne : ∀ x : ℝ, x ≠ 0 → 0 < f x := fun x hx ↦ by
    dsimp only [f]; split_ifs with h
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have h1 : x ^ 2 ≤ 1 := by rcases abs_le.1 h with ⟨hl, hr⟩; nlinarith
      nlinarith
    · have h1 : 1 < |x| := lt_of_not_ge h; linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change f 0 ≤ f x; rw [hf0]
    by_cases hx : x = 0
    · simp [hx, f]
    · exact (hpos_of_ne x hx).le
  have huniq : ∀ x : ℝ, IsMinOn f univ x → x = 0 := fun x hx ↦ by
    by_contra hne; linarith [hpos_of_ne x hne, hf0, show f x ≤ f 0 from hx (mem_univ 0)]
  let N : ℕ → ℝ := fun k ↦ 1 + smoothedHuberSecond (smoothedHuberCycleTraj k).1
  have htraj : ∀ k : ℕ, htIter (deriv f) N β γ 14 0 k = smoothedHuberCycleTraj k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [htIter_succ, ih, hderiv1]; rfl
  have hNk_pos : ∀ k : ℕ, 0 < N k := fun k ↦ by
    dsimp only [N]
    unfold smoothedHuberSecond
    linarith [le_max_left (0 : ℝ) (600 * (1 - (smoothedHuberCycleTraj k).1 ^ 2))]
  refine ⟨N, 14, 0, hc2, hconv, hsmooth, hmin, huniq, by norm_num, by norm_num, by norm_num,
    by norm_num, fun k ↦ by rw [htTheta_def, htraj k, hderiv2], hNk_pos,
    by rw [htraj 0, smoothedHuberCycleTraj_eval.1],
    by rw [htraj 1, smoothedHuberCycleTraj_eval.2.1],
    by rw [htraj 2, smoothedHuberCycleTraj_eval.2.2.1],
    by rw [htraj 3, smoothedHuberCycleTraj_eval.2.2.2.1],
    by rw [htraj 4, smoothedHuberCycleTraj_eval.2.2.2.2],
    fun k ↦ by rw [htraj (k + 4), htraj k, smoothedHuberCycleTraj_step k], fun hlim ↦ ?_⟩
  have hsubseq : ∀ m : ℕ, f (htTheta (deriv f) N β γ 14 0 (4 * m)) = 5450 := fun m ↦ by
    have hcyc : htIter (deriv f) N β γ 14 0 (4 * m) = (14, 0) := by
      rw [htraj (4 * m)]; induction m with
      | zero => rfl
      | succ m ihm => rw [mul_add, mul_one, smoothedHuberCycleTraj_step (4 * m), ihm]
    rw [htTheta_def, hcyc]; simp [f]; norm_num
  have hlim4 := hlim.comp (tendsto_atTop_atTop.2 fun n ↦ ⟨n, by omega⟩ :
    Tendsto (fun m : ℕ ↦ 4 * m) atTop atTop)
  change Tendsto (fun m : ℕ ↦ f (htTheta (deriv f) N β γ 14 0 (4 * m))) atTop (𝓝 (f 0)) at hlim4
  rw [funext hsubseq, hf0] at hlim4
  have heq := tendsto_nhds_unique hlim4 tendsto_const_nhds
  norm_num at heq

/-- Counterexample showing that the upper step-size threshold `γ < β * (2 - β) / (8 + β)` is
essential: on `f(x) = x ^ 2 / 2` (`μ = L = 1`) with `β = 1 / 3`, `γ = 6`, `N = 1`, and
`(θ₀, ν₀) = (1, -4)`, `htIter ... k = ((-2) ^ k, -4 * (-2) ^ k)` and `f (θ_k) ↛ 0`. -/
theorem exists_htIter_large_gamma_divergence_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := id
    let β : ℝ := 1 / 3
    let γ : ℝ := 6
    let N : ℕ → ℝ := fun _ ↦ 1
    let θ₀ : ℝ := 1
    let ν₀ : ℝ := -4
    StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsMinOn f univ 0 ∧
      0 < β ∧ β < 1 ∧ β * (2 - β) / (8 + β) < γ ∧
      (∀ k : ℕ, 0 < N k ∧ 1 ≤ N k ∧ N k ≤ 1) ∧
      (∀ k : ℕ, htIter g N β γ θ₀ ν₀ k = ((-2 : ℝ) ^ k, -4 * (-2 : ℝ) ^ k)) ∧
      ¬ Tendsto (fun k ↦ f (htTheta g N β γ θ₀ ν₀ k)) atTop (𝓝 (f 0)) := by
  intro f g β γ N θ₀ ν₀
  obtain ⟨hf_sc, hsmooth, hmin⟩ := half_sq_real_props
  have htraj : ∀ k : ℕ, htIter g N β γ θ₀ ν₀ k = ((-2 : ℝ) ^ k, -4 * (-2 : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => simp [θ₀, ν₀]
    | succ k ih =>
      rw [htIter_succ, ih]
      ext
      · simp only [htStep_fst, htThetaBar_def, g, id_eq, β, γ, N]; rw [pow_succ']; ring
      · simp only [htStep_snd_eq, htStep_fst, htThetaBar_def, g, id_eq, β, γ, N]
        rw [pow_succ']; ring
  refine ⟨hf_sc, hsmooth, hmin, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num,
    htraj, fun hlim ↦ ?_⟩
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) ≤ f (htTheta g N β γ θ₀ ν₀ k) := fun k ↦ by
    rw [htTheta_def, htraj k]; dsimp only [f]
    have hpow : (1 : ℝ) ≤ ((-2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact one_le_pow₀ (by norm_num)
    linarith
  have hf0 : f 0 = 0 := by simp [f]
  linarith [ge_of_tendsto hlim (Eventually.of_forall hge)]

end Witnesses

end PaperLib.Optimization

end
