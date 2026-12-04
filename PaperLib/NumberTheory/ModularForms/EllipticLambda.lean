/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import PaperLib.NumberTheory.Modular.LevelTwoDomain

import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Jacobi Theta Constants, Jacobi's Identity, and the Modular Lambda Function

This module develops Jacobi's three even modular theta constants $\vartheta_2(\tau)$,
$\vartheta_3(\tau)$, and $\vartheta_4(\tau)$ together with the modular lambda function
$\lambda(\tau) = \vartheta_2(\tau)^4 / \vartheta_3(\tau)^4$ on the upper half-plane
$\mathbb{H} = \{\tau \in \mathbb{C} : \mathrm{Im}\,\tau > 0\}$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Complex.thetaTwo`: Jacobi's theta constant $\vartheta_2(\tau) = \sum_{n \in \mathbb{Z}}
  \exp(\pi i (n + 1/2)^2 \tau)$.
- `Complex.thetaThree`: Jacobi's theta constant $\vartheta_3(\tau) = \theta(\tau) =
  \sum_{n \in \mathbb{Z}} \exp(\pi i n^2 \tau)$.
- `Complex.thetaFour`: Jacobi's theta constant $\vartheta_4(\tau) = \theta(1/2, \tau) =
  \sum_{n \in \mathbb{Z}} (-1)^n \exp(\pi i n^2 \tau)$.
- `Complex.ellipticLambda`: the modular lambda function
  $\lambda(\tau) = \vartheta_2(\tau)^4 / \vartheta_3(\tau)^4$.

## Main results

- **Bridges and shift/inversion laws**: `Complex.thetaTwo_eq_cexp_mul_jacobiTheta₂`,
  `Complex.thetaFour_eq_jacobiTheta_add_one`, `Complex.thetaThree_add_one`,
  `Complex.thetaFour_add_one`, `Complex.thetaTwo_add_one`, `Complex.thetaTwo_add_one_pow_four`,
  `Complex.thetaTwo_add_two`, `Complex.thetaThree_add_two`, `Complex.thetaFour_add_two`,
  `Complex.thetaTwo_S_smul`, `Complex.thetaThree_S_smul`, `Complex.thetaFour_S_smul`.
- **Holomorphy and nonvanishing on $\mathbb{H}$**: `Complex.differentiableOn_thetaTwo`,
  `Complex.differentiableOn_thetaThree`, `Complex.differentiableOn_thetaFour`,
  `Complex.differentiableOn_ellipticLambda`, `Complex.analyticOnNhd_ellipticLambda`,
  `Complex.thetaTwo_ne_zero`, `Complex.thetaThree_ne_zero`, `Complex.thetaFour_ne_zero`.
- **Landen–Gauss and Jacobi's abstruse identities, and omission of $0$ and $1$**:
  `Complex.thetaThree_sq_eq_add_sq`, `Complex.thetaFour_sq_eq_sub_sq`,
  `Complex.thetaTwo_sq_eq_two_mul`, `Complex.thetaTwo_pow_four_add_thetaFour_pow_four`,
  `Complex.one_sub_ellipticLambda`, `Complex.ellipticLambda_ne_zero`,
  `Complex.ellipticLambda_ne_one`.
- **Modular transformations, $\Gamma(2)$-invariance, and six-coset orbit**:
  `Complex.ellipticLambda_add_two`, `Complex.ellipticLambda_S_smul`,
  `Complex.ellipticLambda_T_smul`, `ModularGroup.Gamma_two_eq_closure`,
  `Complex.ellipticLambda_gamma_two_smul`, `ModularGroup.gamma_two_coset_cases`,
  `Complex.ellipticLambda_sl_smul_mem`.
- **Special values and exponential decay at $i\infty$**:
  `Complex.ellipticLambda_I`, `Complex.ellipticLambda_T_smul_I`,
  `Complex.ellipticLambda_S_mul_T_smul_I`, `Complex.isBigO_at_im_infty_thetaTwo`,
  `Complex.isBigO_at_im_infty_ellipticLambda`, `Complex.tendsto_ellipticLambda_im_atTop`.

## References

- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Springer,
  New York, 1990, doi:10.1007/978-1-4612-0999-7.
- D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, Boston, 1983,
  doi:10.1007/978-1-4899-2843-6.
- N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer, New York,
  1993, doi:10.1007/978-1-4612-0909-6.
- D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*,
  Springer, Berlin, 2008, doi:10.1007/978-3-540-74119-0_1.

## Tags

Jacobi theta constants, modular lambda function, Jacobi identity, congruence subgroup Gamma(2)
-/

public section

noncomputable section

open Asymptotics Filter Topology
open scoped MatrixGroups Real UpperHalfPlane

namespace Complex

/-! ### Definitions and Two-Variable / One-Variable Bridges -/

/-- Jacobi's theta constant $\vartheta_2(\tau) = \sum_{n \in \mathbb{Z}}
\exp(\pi i (n + 1/2)^2 \tau)$. -/
@[expose]
def thetaTwo (τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)

/-- Defining formula for `Complex.thetaTwo`. -/
theorem thetaTwo_def (τ : ℂ) :
    thetaTwo τ = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [thetaTwo]

/-- Jacobi's theta constant $\vartheta_3(\tau) = \theta(\tau) = \sum_{n \in \mathbb{Z}}
\exp(\pi i n^2 \tau)$. -/
@[expose]
def thetaThree (τ : ℂ) : ℂ :=
  jacobiTheta τ

/-- Defining formula for `Complex.thetaThree`. -/
theorem thetaThree_def (τ : ℂ) : thetaThree τ = jacobiTheta τ := by
  rw [thetaThree]

/-- Jacobi's theta constant $\vartheta_4(\tau) = \theta(1/2, \tau) = \sum_{n \in \mathbb{Z}}
(-1)^n \exp(\pi i n^2 \tau)$. -/
@[expose]
def thetaFour (τ : ℂ) : ℂ :=
  jacobiTheta₂ (1 / 2) τ

/-- Defining formula for `Complex.thetaFour`. -/
theorem thetaFour_def (τ : ℂ) : thetaFour τ = jacobiTheta₂ (1 / 2) τ := by
  rw [thetaFour]

/-- The elliptic modular lambda function
$\lambda(\tau) = \vartheta_2(\tau)^4 / \vartheta_3(\tau)^4$. -/
@[expose]
def ellipticLambda (τ : ℂ) : ℂ :=
  thetaTwo τ ^ 4 / thetaThree τ ^ 4

/-- Defining formula for `Complex.ellipticLambda`. -/
theorem ellipticLambda_def (τ : ℂ) :
    ellipticLambda τ = thetaTwo τ ^ 4 / thetaThree τ ^ 4 := by
  rw [ellipticLambda]

private lemma norm_thetaTwo_term (n : ℤ) (τ : ℂ) :
    ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖ =
      Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im) := by
  rw [Complex.norm_exp]
  have hre : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ).re =
      -π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im := by
    have hsplit : π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ =
        ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (I * τ) := by
      push_cast; ring
    rw [hsplit, re_ofReal_mul, I_mul_re]
    ring
  rw [hre]

private lemma not_summable_thetaTwo_term {τ : ℂ} (hτ : τ.im ≤ 0) :
    ¬ Summable (fun n : ℤ ↦ cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)) := by
  intro hs
  have ht : Tendsto (fun n : ℕ ↦ ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖)
      atTop (𝓝 0) := by
    simpa using (hs.comp_injective Int.ofNat_injective).tendsto_atTop_zero.norm
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖ := fun n ↦ by
    have hnorm := norm_thetaTwo_term (n : ℤ) τ
    simp only [Int.cast_natCast] at hnorm
    rw [hnorm, Real.one_le_exp_iff]
    have hnonneg : 0 ≤ π * ((n : ℝ) + 1 / 2) ^ 2 := by positivity
    nlinarith
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hge)
  linarith

/-- Two-variable bridge for $\vartheta_2$:
$\vartheta_2(\tau) = e^{\pi i \tau / 4}\,\theta(\tau/2, \tau)$ for all $\tau \in \mathbb{C}$. -/
@[simp, grind =]
theorem thetaTwo_eq_cexp_mul_jacobiTheta₂ (τ : ℂ) :
    thetaTwo τ = cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by
  rw [thetaTwo_def]
  rcases le_or_gt τ.im 0 with hτ | _
  · rw [tsum_eq_zero_of_not_summable (not_summable_thetaTwo_term hτ),
      jacobiTheta₂_undef (τ / 2) hτ, mul_zero]
  · rw [jacobiTheta₂, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    ring

/-- One-variable bridge for $\vartheta_4$: $\vartheta_4(\tau) = \theta(\tau + 1)$ for all
$\tau \in \mathbb{C}$. -/
@[simp, grind =]
theorem thetaFour_eq_jacobiTheta_add_one (τ : ℂ) :
    thetaFour τ = jacobiTheta (τ + 1) := by
  rw [thetaFour_def, jacobiTheta₂, jacobiTheta]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * ((n : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  have hexp : π * I * (n : ℂ) ^ 2 * (τ + 1) =
      (2 * π * I * (n : ℂ) * (1 / 2) + π * I * (n : ℂ) ^ 2 * τ) + (m : ℂ) * (2 * π * I) := by
    linear_combination (π * I) * hm'
  rw [jacobiTheta₂_term, hexp]
  conv_rhs => rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Alternating series representation $\vartheta_4(\tau) = \sum_{n \in \mathbb{Z}} (-1)^n
\exp(\pi i n^2 \tau)$. -/
theorem thetaFour_eq_tsum (τ : ℂ) :
    thetaFour τ = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ) := by
  rw [thetaFour_def, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, Complex.exp_add,
    show 2 * (π : ℂ) * I * (n : ℂ) * (1 / 2) = (n : ℂ) * (π * I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-! ### Shift Identities and Modular $S$-Transformations -/

/-- $\vartheta_3(\tau + 1) = \vartheta_4(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem thetaThree_add_one (τ : ℂ) : thetaThree (τ + 1) = thetaFour τ := by
  rw [thetaThree_def, thetaFour_eq_jacobiTheta_add_one]

/-- $\vartheta_4(\tau + 1) = \vartheta_3(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem thetaFour_add_one (τ : ℂ) : thetaFour (τ + 1) = thetaThree τ := by
  rw [thetaFour_eq_jacobiTheta_add_one, thetaThree_def,
    show τ + 1 + 1 = 2 + τ by ring, jacobiTheta_two_add]

/-- $\vartheta_2(\tau + 1) = e^{\pi i / 4} \vartheta_2(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem thetaTwo_add_one (τ : ℂ) :
    thetaTwo (τ + 1) = cexp (π * I / 4) * thetaTwo τ := by
  rw [thetaTwo_def, thetaTwo_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
  have hm' : (n : ℂ) * ((n : ℂ) + 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  have hexp : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) =
      π * I / 4 + π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + (m : ℂ) * (2 * π * I) := by
    linear_combination (π * I) * hm'
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

/-- $\vartheta_2(\tau + 1)^4 = -\vartheta_2(\tau)^4$ for all $\tau \in \mathbb{C}$. -/
theorem thetaTwo_add_one_pow_four (τ : ℂ) : thetaTwo (τ + 1) ^ 4 = -(thetaTwo τ ^ 4) := by
  rw [thetaTwo_add_one, mul_pow, ← Complex.exp_nat_mul]
  have h4 : (4 : ℕ) * (π * I / 4) = π * I := by push_cast; ring
  rw [h4, Complex.exp_pi_mul_I, neg_one_mul]

/-- $\vartheta_2(\tau + 2) = i\,\vartheta_2(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem thetaTwo_add_two (τ : ℂ) : thetaTwo (τ + 2) = I * thetaTwo τ := by
  rw [show τ + 2 = τ + 1 + 1 by ring, thetaTwo_add_one, thetaTwo_add_one, ← mul_assoc,
    ← Complex.exp_add, show π * I / 4 + π * I / 4 = π / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- $\vartheta_3(\tau + 2) = \vartheta_3(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem thetaThree_add_two (τ : ℂ) : thetaThree (τ + 2) = thetaThree τ := by
  rw [thetaThree_def, add_comm τ 2, jacobiTheta_two_add, thetaThree_def]

/-- $\vartheta_4(\tau + 2) = \vartheta_4(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem thetaFour_add_two (τ : ℂ) : thetaFour (τ + 2) = thetaFour τ := by
  rw [thetaFour_eq_jacobiTheta_add_one, thetaFour_eq_jacobiTheta_add_one,
    show τ + 2 + 1 = 2 + (τ + 1) by ring, jacobiTheta_two_add]

private lemma neg_I_mul_cpow_half_ne_zero (τ : ℍ) : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  have h0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [Ne, cpow_eq_zero_iff, not_and_or]
  exact Or.inl <| mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h0

/-- Inversion law $\vartheta_3(S \cdot \tau) = (-i\tau)^{1/2} \vartheta_3(\tau)$ on $\mathbb{H}$. -/
theorem thetaThree_S_smul (τ : ℍ) :
    thetaThree ↑(ModularGroup.S • τ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * thetaThree τ := by
  rw [thetaThree_def, thetaThree_def, jacobiTheta_S_smul]

/-- Inversion law $\vartheta_2(S \cdot \tau) = (-i\tau)^{1/2} \vartheta_4(\tau)$ on $\mathbb{H}$. -/
theorem thetaTwo_S_smul (τ : ℍ) :
    thetaTwo ↑(ModularGroup.S • τ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * thetaFour τ := by
  have hne := neg_I_mul_cpow_half_ne_zero τ
  have hS : (↑(ModularGroup.S • τ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (τ : ℂ)
  have heven : jacobiTheta₂ ((1 / 2 : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) =
      jacobiTheta₂ ((-1 / (τ : ℂ)) / 2) (-1 / (τ : ℂ)) := by
    rw [show (-1 / (τ : ℂ)) / 2 = -((1 / 2 : ℂ) / (τ : ℂ)) by ring, jacobiTheta₂_neg_left]
  have hth2 : thetaTwo (-1 / (τ : ℂ)) =
      cexp (-π * I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ)) *
        jacobiTheta₂ ((-1 / (τ : ℂ)) / 2) (-1 / (τ : ℂ)) := by
    rw [thetaTwo_eq_cexp_mul_jacobiTheta₂]
    congr 2
    ring
  rw [thetaFour_def, hfe, heven, hS, mul_assoc (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)), ← hth2,
    ← mul_assoc, mul_one_div_cancel hne, one_mul]

/-- Inversion law $\vartheta_4(S \cdot \tau) = (-i\tau)^{1/2} \vartheta_2(\tau)$ on $\mathbb{H}$. -/
theorem thetaFour_S_smul (τ : ℍ) :
    thetaFour ↑(ModularGroup.S • τ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * thetaTwo τ := by
  have hne := neg_I_mul_cpow_half_ne_zero τ
  have hS : (↑(ModularGroup.S • τ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
  have hfe := jacobiTheta₂_functional_equation ((τ : ℂ) / 2) (τ : ℂ)
  have hdiv : ((τ : ℂ) / 2) / (τ : ℂ) = 1 / 2 := by
    field_simp [τ.ne_zero]
  have hexp : cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ)) * cexp (π * I * (τ : ℂ) / 4) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ) + π * I * (τ : ℂ) / 4 = 0 := by
      field_simp [τ.ne_zero]; ring
    rw [h0, Complex.exp_zero]
  rw [hdiv, ← thetaFour_def] at hfe
  have hth2 := thetaTwo_eq_cexp_mul_jacobiTheta₂ (τ : ℂ)
  rw [hth2, hfe, hS]
  have hcoeff :
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          (cexp (π * I * (τ : ℂ) / 4) *
            (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ)) *
              thetaFour (-1 / (τ : ℂ)))) =
        thetaFour (-1 / (τ : ℂ)) := by
    calc
      _ = ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
            (cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ)) * cexp (π * I * (τ : ℂ) / 4)) *
            thetaFour (-1 / (τ : ℂ)) := by ring
      _ = thetaFour (-1 / (τ : ℂ)) := by
          rw [mul_one_div_cancel hne, hexp, one_mul, one_mul]
  exact hcoeff.symm

/-! ### Holomorphy and Nonvanishing on the Upper Half-Plane -/

/-- $\vartheta_3$ is complex-differentiable at every point of $\mathbb{H}$. -/
theorem differentiableAt_thetaThree {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaThree τ := by
  simpa only [funext thetaThree_def] using differentiableAt_jacobiTheta hτ

/-- $\vartheta_3$ is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_thetaThree : DifferentiableOn ℂ thetaThree {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_thetaThree hτ).differentiableWithinAt

/-- $\vartheta_3$ is complex-analytic on $\mathbb{H}$. -/
theorem analyticOnNhd_thetaThree : AnalyticOnNhd ℂ thetaThree {τ : ℂ | 0 < τ.im} :=
  differentiableOn_thetaThree.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- $\vartheta_4$ is complex-differentiable at every point of $\mathbb{H}$. -/
theorem differentiableAt_thetaFour {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaFour τ := by
  rw [funext thetaFour_eq_jacobiTheta_add_one]
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  exact (differentiableAt_jacobiTheta hτ1).comp τ (differentiableAt_id.add_const 1)

/-- $\vartheta_4$ is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_thetaFour : DifferentiableOn ℂ thetaFour {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_thetaFour hτ).differentiableWithinAt

/-- $\vartheta_4$ is complex-analytic on $\mathbb{H}$. -/
theorem analyticOnNhd_thetaFour : AnalyticOnNhd ℂ thetaFour {τ : ℂ | 0 < τ.im} :=
  differentiableOn_thetaFour.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- $\vartheta_2$ is complex-differentiable at every point of $\mathbb{H}$. -/
theorem differentiableAt_thetaTwo {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaTwo τ := by
  rw [funext thetaTwo_eq_cexp_mul_jacobiTheta₂]
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * w / 4)) τ := by fun_prop
  let φ : ℂ → ℂ × ℂ := fun w ↦ (w / 2, w)
  let ψ : ℂ × ℂ → ℂ := fun p ↦ jacobiTheta₂ p.1 p.2
  have hφ : DifferentiableAt ℂ φ τ := (differentiableAt_id.div_const 2).prodMk differentiableAt_id
  have hψ : DifferentiableAt ℂ ψ (φ τ) := (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt
  exact hexp.mul (hψ.comp τ hφ)

/-- $\vartheta_2$ is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_thetaTwo : DifferentiableOn ℂ thetaTwo {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_thetaTwo hτ).differentiableWithinAt

/-- $\vartheta_2$ is complex-analytic on $\mathbb{H}$. -/
theorem analyticOnNhd_thetaTwo : AnalyticOnNhd ℂ thetaTwo {τ : ℂ | 0 < τ.im} :=
  differentiableOn_thetaTwo.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- $\vartheta_3(\tau) \neq 0$ for every $\tau$ with $\mathrm{Im}\,\tau > 0$. -/
theorem thetaThree_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaThree τ ≠ 0 := by
  rw [thetaThree_def]
  exact jacobiTheta_ne_zero hτ

/-- $\vartheta_4(\tau) \neq 0$ for every $\tau$ with $\mathrm{Im}\,\tau > 0$. -/
theorem thetaFour_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaFour τ ≠ 0 := by
  rw [thetaFour_eq_jacobiTheta_add_one]
  exact jacobiTheta_ne_zero (by simpa using hτ)

/-- $\vartheta_2(\tau) \neq 0$ for every $\tau$ with $\mathrm{Im}\,\tau > 0$. -/
theorem thetaTwo_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaTwo τ ≠ 0 := by
  rw [thetaTwo_eq_cexp_mul_jacobiTheta₂]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  rw [ne_eq, jacobiTheta₂_eq_zero_iff hτ (τ / 2)]
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have hsum : τ / 2 + (1 + τ) / 2 = τ + 1 / 2 := by ring
  rw [hsum] at hmn
  have him := congrArg Complex.im hmn
  simp only [add_im, div_im, one_im, re_ofNat, im_ofNat, normSq_ofNat,
    zero_mul, zero_div, add_zero, mul_im, intCast_re, intCast_im] at him
  have hm : (m : ℝ) = 1 := (mul_right_cancel₀ hτ.ne' (by linarith)).symm
  have hmZ : m = 1 := by exact_mod_cast hm
  subst hmZ
  have hre := congrArg Complex.re hmn
  simp only [Int.cast_one, one_mul, add_re, div_re, one_re, re_ofNat, im_ofNat,
    normSq_ofNat, zero_mul, one_im, intCast_re] at hre
  have hn2 : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : 2 * (n : ℝ) = 1)
  omega

/-- $\lambda$ is complex-differentiable at every point of $\mathbb{H}$. -/
theorem differentiableAt_ellipticLambda {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ ellipticLambda τ := by
  rw [funext ellipticLambda_def]
  exact ((differentiableAt_thetaTwo hτ).pow 4).div
    ((differentiableAt_thetaThree hτ).pow 4) (pow_ne_zero 4 (thetaThree_ne_zero hτ))

/-- $\lambda$ is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_ellipticLambda : DifferentiableOn ℂ ellipticLambda {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_ellipticLambda hτ).differentiableWithinAt

/-- $\lambda$ is complex-analytic on $\mathbb{H}$. -/
theorem analyticOnNhd_ellipticLambda : AnalyticOnNhd ℂ ellipticLambda {τ : ℂ | 0 < τ.im} :=
  differentiableOn_ellipticLambda.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- $\lambda$ is continuous on $\mathbb{H}$. -/
theorem continuousOn_ellipticLambda : ContinuousOn ellipticLambda {τ : ℂ | 0 < τ.im} :=
  differentiableOn_ellipticLambda.continuousOn

/-! ### Landen--Gauss Quadratic Identities, Jacobi's Abstruse Identity, and Omission of $0, 1$ -/

private lemma summable_thetaThree_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ cexp (π * I * (n : ℂ) ^ 2 * τ) := by
  refine ((summable_jacobiTheta₂_term_iff 0 τ).mpr hτ).congr fun n ↦ ?_
  simp [jacobiTheta₂_term]

private lemma summable_norm_thetaThree_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ ‖cexp (π * I * (n : ℂ) ^ 2 * τ)‖ :=
  summable_norm_iff.mpr (summable_thetaThree_term hτ)

private lemma summable_norm_thetaFour_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ)‖ := by
  refine (summable_norm_thetaThree_term hτ).congr fun n ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma summable_thetaTwo_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  refine (((summable_jacobiTheta₂_term_iff (τ / 2) τ).mpr hτ).mul_left
    (cexp (π * I * τ / 4))).congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private lemma summable_norm_thetaTwo_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖ :=
  summable_norm_iff.mpr (summable_thetaTwo_term hτ)

private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (u, v) => (u + v, u - v)
    | .inr (u, v) => (u + v + 1, u - v)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      .inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv
    | .inl (u, v) => by
      have hmod : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      omega
    | .inr (u, v) => by
      have hmod : (u + v + 1 + (u - v)) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv
    | (m, n) => by
      by_cases hmod : (m + n) % 2 = 0
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]
        omega
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]
        omega

private lemma tsum_int_prod_parity {F : ℤ × ℤ → ℂ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q))) +
        ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) := by
  have hcomp : Summable (F ∘ intProdParityEquiv) :=
    (Equiv.summable_iff intProdParityEquiv).mpr hF
  rw [← intProdParityEquiv.tsum_eq F]
  exact Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective)

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul]
  norm_num

private lemma neg_one_zpow_two_mul_add_one (k : ℤ) : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul]
  norm_num

/-- Landen--Gauss identity $\vartheta_3(\tau)^2 = \vartheta_3(2\tau)^2 + \vartheta_2(2\tau)^2$
for $\mathrm{Im}\,\tau > 0$. -/
theorem thetaThree_sq_eq_add_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaThree τ ^ 2 = thetaThree (2 * τ) ^ 2 + thetaTwo (2 * τ) ^ 2 := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h3 := summable_norm_thetaThree_term hτ
  have h3_2 := summable_norm_thetaThree_term h2τ
  have h2_2 := summable_norm_thetaTwo_term h2τ
  let F : ℤ × ℤ → ℂ := fun p ↦
    cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)
  have hlhs : thetaThree τ ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, thetaThree_def, jacobiTheta]
    exact tsum_mul_tsum_of_summable_norm h3 h3
  have heven : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q)) = thetaThree (2 * τ) ^ 2 := by
    rw [sq, thetaThree_def, jacobiTheta, tsum_mul_tsum_of_summable_norm h3_2 h3_2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hodd : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) = thetaTwo (2 * τ) ^ 2 := by
    rw [sq, thetaTwo_def, tsum_mul_tsum_of_summable_norm h2_2 h2_2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlhs, tsum_int_prod_parity (summable_mul_of_summable_norm h3 h3), heven, hodd]

/-- Landen--Gauss identity $\vartheta_4(\tau)^2 = \vartheta_3(2\tau)^2 - \vartheta_2(2\tau)^2$
for $\mathrm{Im}\,\tau > 0$. -/
theorem thetaFour_sq_eq_sub_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaFour τ ^ 2 = thetaThree (2 * τ) ^ 2 - thetaTwo (2 * τ) ^ 2 := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h4 := summable_norm_thetaFour_term hτ
  have h3_2 := summable_norm_thetaThree_term h2τ
  have h2_2 := summable_norm_thetaTwo_term h2τ
  let F : ℤ × ℤ → ℂ := fun p ↦
    ((-1 : ℂ) ^ p.1 * cexp (π * I * (p.1 : ℂ) ^ 2 * τ)) *
      ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
  have hlhs : thetaFour τ ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, thetaFour_eq_tsum]
    exact tsum_mul_tsum_of_summable_norm h4 h4
  have heven : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q)) = thetaThree (2 * τ) ^ 2 := by
    rw [sq, thetaThree_def, jacobiTheta, tsum_mul_tsum_of_summable_norm h3_2 h3_2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hsign : (-1 : ℂ) ^ (u + v) * (-1 : ℂ) ^ (u - v) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show u + v + (u - v) = 2 * u by ring, neg_one_zpow_two_mul]
    rw [mul_mul_mul_comm, hsign, one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hodd : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) = -(thetaTwo (2 * τ) ^ 2) := by
    rw [sq, thetaTwo_def, tsum_mul_tsum_of_summable_norm h2_2 h2_2, ← tsum_neg]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hsign : (-1 : ℂ) ^ (u + v + 1) * (-1 : ℂ) ^ (u - v) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show u + v + 1 + (u - v) = 2 * u + 1 by ring, neg_one_zpow_two_mul_add_one]
    rw [mul_mul_mul_comm, hsign, neg_one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hlhs, tsum_int_prod_parity (summable_mul_of_summable_norm h4 h4), heven, hodd, sub_eq_add_neg]

/-- Landen--Gauss identity $\vartheta_2(\tau)^2 = 2\,\vartheta_3(2\tau)\,\vartheta_2(2\tau)$
for $\mathrm{Im}\,\tau > 0$. -/
theorem thetaTwo_sq_eq_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    thetaTwo τ ^ 2 = 2 * thetaThree (2 * τ) * thetaTwo (2 * τ) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h2 := summable_norm_thetaTwo_term hτ
  have h3_2 := summable_norm_thetaThree_term h2τ
  have h2_2 := summable_norm_thetaTwo_term h2τ
  let F : ℤ × ℤ → ℂ := fun p ↦
    cexp (π * I * ((p.1 : ℂ) + 1 / 2) ^ 2 * τ) *
      cexp (π * I * ((p.2 : ℂ) + 1 / 2) ^ 2 * τ)
  have hlhs : thetaTwo τ ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, thetaTwo_def]
    exact tsum_mul_tsum_of_summable_norm h2 h2
  have heven : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q)) =
      thetaTwo (2 * τ) * thetaThree (2 * τ) := by
    rw [thetaTwo_def, thetaThree_def, jacobiTheta, tsum_mul_tsum_of_summable_norm h2_2 h3_2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hodd : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) =
      thetaThree (2 * τ) * thetaTwo (2 * τ) := by
    let shift : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
    rw [thetaThree_def, jacobiTheta, thetaTwo_def, tsum_mul_tsum_of_summable_norm h3_2 h2_2]
    conv_rhs => rw [← shift.tsum_eq]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, shift, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
      Equiv.coe_addRight, Equiv.refl_apply, Prod.map_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlhs, tsum_int_prod_parity (summable_mul_of_summable_norm h2 h2), heven, hodd]
  ring

/-- **Jacobi's abstruse identity**:
$\vartheta_2(\tau)^4 + \vartheta_4(\tau)^4 = \vartheta_3(\tau)^4$ for every $\tau \in \mathbb{C}$
with $\mathrm{Im}\,\tau > 0$. -/
theorem thetaTwo_pow_four_add_thetaFour_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    thetaTwo τ ^ 4 + thetaFour τ ^ 4 = thetaThree τ ^ 4 := by
  have h1 := thetaThree_sq_eq_add_sq hτ
  have h2 := thetaFour_sq_eq_sub_sq hτ
  have h3 := thetaTwo_sq_eq_two_mul hτ
  calc
    thetaTwo τ ^ 4 + thetaFour τ ^ 4
        = (thetaTwo τ ^ 2) ^ 2 + (thetaFour τ ^ 2) ^ 2 := by ring
    _ = (2 * thetaThree (2 * τ) * thetaTwo (2 * τ)) ^ 2 +
          (thetaThree (2 * τ) ^ 2 - thetaTwo (2 * τ) ^ 2) ^ 2 := by rw [h3, h2]
    _ = (thetaThree (2 * τ) ^ 2 + thetaTwo (2 * τ) ^ 2) ^ 2 := by ring
    _ = (thetaThree τ ^ 2) ^ 2 := by rw [h1]
    _ = thetaThree τ ^ 4 := by ring

/-- Complementary ratio $1 - \lambda(\tau) = \vartheta_4(\tau)^4 / \vartheta_3(\tau)^4$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem one_sub_ellipticLambda {τ : ℂ} (hτ : 0 < τ.im) :
    1 - ellipticLambda τ = thetaFour τ ^ 4 / thetaThree τ ^ 4 := by
  have h3 : thetaThree τ ^ 4 ≠ 0 := pow_ne_zero 4 (thetaThree_ne_zero hτ)
  rw [ellipticLambda_def, one_sub_div h3, ← thetaTwo_pow_four_add_thetaFour_pow_four hτ,
    add_sub_cancel_left]

/-- $\lambda(\tau) \neq 0$ for every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$. -/
theorem ellipticLambda_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : ellipticLambda τ ≠ 0 := by
  rw [ellipticLambda_def]
  exact div_ne_zero (pow_ne_zero 4 (thetaTwo_ne_zero hτ)) (pow_ne_zero 4 (thetaThree_ne_zero hτ))

/-- $\lambda(\tau) \neq 1$ for every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$. -/
theorem ellipticLambda_ne_one {τ : ℂ} (hτ : 0 < τ.im) : ellipticLambda τ ≠ 1 := by
  intro h1
  have hsub : 1 - ellipticLambda τ = 0 := sub_eq_zero.mpr h1.symm
  rw [one_sub_ellipticLambda hτ] at hsub
  exact div_ne_zero (pow_ne_zero 4 (thetaFour_ne_zero hτ))
    (pow_ne_zero 4 (thetaThree_ne_zero hτ)) hsub

/-! ### Modular Transformations Under $\tau \mapsto \tau + 2$, $S$, and $T$ -/

/-- Periodicity $\lambda(\tau + 2) = \lambda(\tau)$ for all $\tau \in \mathbb{C}$. -/
theorem ellipticLambda_add_two (τ : ℂ) : ellipticLambda (τ + 2) = ellipticLambda τ := by
  rw [ellipticLambda_def, ellipticLambda_def, thetaTwo_add_two, thetaThree_add_two, mul_pow,
    I_pow_four, one_mul]

/-- $S$-transformation $\lambda(S \cdot \tau) = 1 - \lambda(\tau)$ on $\mathbb{H}$. -/
theorem ellipticLambda_S_smul (τ : ℍ) :
    ellipticLambda ↑(ModularGroup.S • τ) = 1 - ellipticLambda τ := by
  have hs : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (neg_I_mul_cpow_half_ne_zero τ)
  rw [ellipticLambda_def, thetaTwo_S_smul, thetaThree_S_smul, mul_pow, mul_pow,
    mul_div_mul_left _ _ hs, ← one_sub_ellipticLambda τ.im_pos]

/-- Inversion law $\lambda(-1 / \tau) = 1 - \lambda(\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem ellipticLambda_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    ellipticLambda (-1 / τ) = 1 - ellipticLambda τ := by
  let z : ℍ := ⟨τ, hτ⟩
  have hS : (↑(ModularGroup.S • z) : ℂ) = -1 / τ := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
  simpa only [hS] using ellipticLambda_S_smul z

/-- Additive shift law $\lambda(\tau + 1) = \lambda(\tau) / (\lambda(\tau) - 1)$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem ellipticLambda_add_one {τ : ℂ} (hτ : 0 < τ.im) :
    ellipticLambda (τ + 1) = ellipticLambda τ / (ellipticLambda τ - 1) := by
  have h3 : thetaThree τ ≠ 0 := thetaThree_ne_zero hτ
  have h4 : thetaFour τ ≠ 0 := thetaFour_ne_zero hτ
  have hsub : ellipticLambda τ - 1 = -(thetaFour τ ^ 4 / thetaThree τ ^ 4) := by
    rw [← one_sub_ellipticLambda hτ]; ring
  rw [ellipticLambda_def, thetaTwo_add_one_pow_four, thetaThree_add_one, hsub, ellipticLambda_def]
  field_simp [h3, h4]

/-- $T$-transformation $\lambda(T \cdot \tau) = \lambda(\tau) / (\lambda(\tau) - 1)$ on
$\mathbb{H}$. -/
theorem ellipticLambda_T_smul (τ : ℍ) :
    ellipticLambda ↑(ModularGroup.T • τ) = ellipticLambda τ / (ellipticLambda τ - 1) := by
  have hT : (↑(ModularGroup.T • τ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
  rw [hT, ellipticLambda_add_one τ.im_pos]

end Complex

namespace ModularGroup

private lemma neg_one_mem_Gamma_two : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [show (-1 : ZMod 2) = 1 by decide]

private lemma T_sq_mem_Gamma_two : T ^ (2 : ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl

private lemma coe_lowerShearTwo_inv :
    ((lowerShearTwo⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
  let invM : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by rw [Matrix.det_fin_two]; norm_num⟩
  have hmul : lowerShearTwo * invM = 1 := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [invM, coe_lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : lowerShearTwo⁻¹ = invM := inv_eq_of_mul_eq_one_right hmul
  rw [hinv]

private lemma coe_lowerShearTwo_zpow (k : ℤ) :
    ((lowerShearTwo ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * k, 1] := by
  induction k using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [zpow_add, zpow_one]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, ih]
    fin_cases i <;> fin_cases j <;>
      simp [coe_lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, ih, coe_lowerShearTwo_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma exists_add_two_mul_natAbs_lt {u v : ℤ} (hv0 : v ≠ 0)
    (hpar : (2 ∣ u) ↔ ¬ (2 ∣ v)) :
    ∃ k : ℤ, (u + 2 * k * v).natAbs < v.natAbs := by
  have hv_pos : 0 < |v| := abs_pos.mpr hv0
  have hm_pos : 0 < 2 * |v| := by omega
  let q := u / (2 * |v|)
  let r := u % (2 * |v|)
  have hqr : (2 * |v|) * q + r = u := Int.mul_ediv_add_emod u (2 * |v|)
  have hr0 : 0 ≤ r := Int.emod_nonneg u hm_pos.ne'
  have hrm : r < 2 * |v| := Int.emod_lt_of_pos u hm_pos
  have hne : r ≠ |v| := by
    intro hr_eq
    have h2u : 2 ∣ u ↔ 2 ∣ |v| := by
      rw [← hqr, hr_eq]
      exact ⟨fun h ↦ (dvd_add_right ⟨|v| * q, by ring⟩).mp h,
        fun h ↦ dvd_add ⟨|v| * q, by ring⟩ h⟩
    have h2eq : 2 ∣ u ↔ 2 ∣ v := h2u.trans (dvd_abs 2 v)
    tauto
  have step (s : ℤ) (hs : |u - s * (2 * |v|)| < |v|) :
      ∃ k : ℤ, (u + 2 * k * v).natAbs < v.natAbs := by
    refine ⟨if 0 ≤ v then -s else s, ?_⟩
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    split_ifs with hv
    · rw [abs_of_nonneg hv] at hs ⊢
      rwa [show u + 2 * -s * v = u - s * (2 * v) by ring]
    · have hlt : v < 0 := lt_of_not_ge hv
      rw [abs_of_neg hlt] at hs ⊢
      rw [show u + 2 * s * v = u - s * (2 * (-v)) by ring]
      exact hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine step q ?_
    rw [show u - q * (2 * |v|) = r by linarith, abs_of_nonneg hr0]
    exact hlt
  · refine step (q + 1) ?_
    have hneg : u - (q + 1) * (2 * |v|) = r - 2 * |v| := by linarith
    rw [hneg, abs_of_neg (by linarith)]
    linarith

/-- The principal congruence subgroup $\Gamma(2)$ is generated by $\{-I, T^2, L_2\}$ where
$L_2 = \begin{psmallmatrix} 1 & 0 \\ 2 & 1 \end{psmallmatrix}$. -/
theorem Gamma_two_eq_closure :
    CongruenceSubgroup.Gamma 2 =
      Subgroup.closure {(-1 : SL(2, ℤ)), T ^ (2 : ℤ), lowerShearTwo} := by
  apply le_antisymm
  · intro γ hγ
    suffices h : ∀ n : ℕ, ∀ g : SL(2, ℤ),
        (g 0 0).natAbs + (g 1 0).natAbs ≤ n → g ∈ CongruenceSubgroup.Gamma 2 →
          g ∈ Subgroup.closure {(-1 : SL(2, ℤ)), T ^ (2 : ℤ), lowerShearTwo} from
      h _ γ le_rfl hγ
    intro n
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro g hn hg
    have hg' := CongruenceSubgroup.Gamma_mem.mp hg
    have ha_odd : ¬ (2 ∣ g 0 0) := by
      intro ⟨t, ht⟩
      have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
      have h0 : ((g 0 0 : ℤ) : ZMod 2) = 0 := by
        rw [ht, Int.cast_mul, h2z, zero_mul]
      rw [hg'.1] at h0
      exact absurd h0 (by decide)
    have hc_even : 2 ∣ g 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) 2).mp (by simpa using hg'.2.2.1)
    have hb_even : 2 ∣ g 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 1) 2).mp (by simpa using hg'.2.1)
    let G := Subgroup.closure ({(-1 : SL(2, ℤ)), T ^ (2 : ℤ), lowerShearTwo} : Set SL(2, ℤ))
    have hmem_neg1 : (-1 : SL(2, ℤ)) ∈ G := Subgroup.subset_closure (by simp)
    have hmem_T2 : T ^ (2 : ℤ) ∈ G := Subgroup.subset_closure (by simp)
    have hmem_L2 : lowerShearTwo ∈ G := Subgroup.subset_closure (by simp)
    by_cases hc0 : g 1 0 = 0
    · have hdet : g 0 0 * g 1 1 = 1 := by
        have hd := g.det_coe; rw [Matrix.det_fin_two, hc0] at hd; omega
      obtain ⟨k, hk⟩ := hb_even
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
      · have hg_eq : g = (T ^ (2 : ℤ)) ^ k := by
          ext i j
          rw [← zpow_mul, coe_T_zpow]
          fin_cases i <;> fin_cases j <;> simp [ha1, hc0, hd1, hk]
        rw [hg_eq]
        exact Subgroup.zpow_mem G hmem_T2 k
      · have hg_eq : g = (-1 : SL(2, ℤ)) * (T ^ (2 : ℤ)) ^ (-k) := by
          ext i j
          rw [Matrix.SpecialLinearGroup.coe_mul, ← zpow_mul, coe_T_zpow]
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hc0, hd1, hk]
        rw [hg_eq]
        exact mul_mem hmem_neg1 (Subgroup.zpow_mem G hmem_T2 (-k))
    · have hpar_ac : (2 ∣ g 0 0) ↔ ¬ (2 ∣ g 1 0) := by
        simp [ha_odd, hc_even]
      have hpar_ca : (2 ∣ g 1 0) ↔ ¬ (2 ∣ g 0 0) := by
        simp [ha_odd, hc_even]
      have hne_abs : (g 0 0).natAbs ≠ (g 1 0).natAbs := by
        intro heq
        have hdvd : (2 : ℕ) ∣ (g 1 0).natAbs := Int.natCast_dvd.mp hc_even
        rw [← heq] at hdvd
        exact ha_odd (Int.natCast_dvd.mpr hdvd)
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · have ha0 : g 0 0 ≠ 0 := fun h0 ↦ ha_odd ⟨0, by simpa using h0⟩
        obtain ⟨k, hk⟩ := exists_add_two_mul_natAbs_lt ha0 hpar_ca
        let g' := lowerShearTwo ^ k * g
        have hg'_mem : g' ∈ CongruenceSubgroup.Gamma 2 :=
          mul_mem (Subgroup.zpow_mem (CongruenceSubgroup.Gamma 2) lowerShearTwo_mem_Gamma_two k)
            hg
        have hg'_00 : g' 0 0 = g 0 0 := by
          change (lowerShearTwo ^ k * g : SL(2, ℤ)) 0 0 = g 0 0
          rw [Matrix.SpecialLinearGroup.coe_mul, coe_lowerShearTwo_zpow]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hg'_10 : g' 1 0 = g 1 0 + 2 * k * g 0 0 := by
          change (lowerShearTwo ^ k * g : SL(2, ℤ)) 1 0 = g 1 0 + 2 * k * g 0 0
          rw [Matrix.SpecialLinearGroup.coe_mul, coe_lowerShearTwo_zpow]
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hdrop : (g' 0 0).natAbs + (g' 1 0).natAbs < n := by
          rw [hg'_00, hg'_10]
          omega
        have hg'_cl := ih _ hdrop g' le_rfl hg'_mem
        have hdecomp : g = (lowerShearTwo ^ k)⁻¹ * g' := by simp [g']
        rw [hdecomp]
        exact mul_mem (inv_mem (Subgroup.zpow_mem G hmem_L2 k)) hg'_cl
      · obtain ⟨k, hk⟩ := exists_add_two_mul_natAbs_lt hc0 hpar_ac
        let g' := (T ^ (2 : ℤ)) ^ k * g
        have hg'_mem : g' ∈ CongruenceSubgroup.Gamma 2 :=
          mul_mem (Subgroup.zpow_mem (CongruenceSubgroup.Gamma 2) T_sq_mem_Gamma_two k) hg
        have hg'_00 : g' 0 0 = g 0 0 + 2 * k * g 1 0 := by
          change ((T ^ (2 : ℤ)) ^ k * g : SL(2, ℤ)) 0 0 = g 0 0 + 2 * k * g 1 0
          rw [Matrix.SpecialLinearGroup.coe_mul, ← zpow_mul, coe_T_zpow]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hg'_10 : g' 1 0 = g 1 0 := by
          change ((T ^ (2 : ℤ)) ^ k * g : SL(2, ℤ)) 1 0 = g 1 0
          rw [Matrix.SpecialLinearGroup.coe_mul, ← zpow_mul, coe_T_zpow]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hdrop : (g' 0 0).natAbs + (g' 1 0).natAbs < n := by
          rw [hg'_00, hg'_10]
          omega
        have hg'_cl := ih _ hdrop g' le_rfl hg'_mem
        have hdecomp : g = ((T ^ (2 : ℤ)) ^ k)⁻¹ * g' := by simp [g']
        rw [hdecomp]
        exact mul_mem (inv_mem (Subgroup.zpow_mem G hmem_T2 k)) hg'_cl
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact neg_one_mem_Gamma_two
    · exact T_sq_mem_Gamma_two
    · exact lowerShearTwo_mem_Gamma_two

/-- Explicit left-coset decomposition of $\mathrm{SL}_2(\mathbb{Z})$ over $\Gamma(2)$ with
representatives $\{1, S, T, T S, S T, T S T\}$. -/
theorem gamma_two_coset_cases (g : SL(2, ℤ)) :
    g ∈ CongruenceSubgroup.Gamma 2 ∨
      S⁻¹ * g ∈ CongruenceSubgroup.Gamma 2 ∨
      T⁻¹ * g ∈ CongruenceSubgroup.Gamma 2 ∨
      (T * S)⁻¹ * g ∈ CongruenceSubgroup.Gamma 2 ∨
      (S * T)⁻¹ * g ∈ CongruenceSubgroup.Gamma 2 ∨
      (T * S * T)⁻¹ * g ∈ CongruenceSubgroup.Gamma 2 := by
  have hS_inv_mul (x : SL(2, ℤ)) (hx : S * x ∈ CongruenceSubgroup.Gamma 2) :
      S⁻¹ * x ∈ CongruenceSubgroup.Gamma 2 := by
    have heq : S⁻¹ * x = (-1 : SL(2, ℤ)) * (S * x) := by
      rw [S_inv, neg_mul, neg_eq_neg_one_mul]
    rw [heq]
    exact mul_mem neg_one_mem_Gamma_two hx
  have hS_ST_inv : S * (S * T)⁻¹ = T * S * T := by
    ext i j
    rw [mul_inv_rev, S_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  have hTST_sq : (T * S * T) * (T * S * T) = lowerShearTwo := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, coe_lowerShearTwo,
        Matrix.mul_apply, Fin.sum_univ_two]
  rcases GammaTheta_left_coset_decomp g with h1 | h2 | h3
  · rcases Gamma_two_in_GammaTheta_coset_decomp h1 with h | h
    · exact .inl h
    · exact .inr (.inl (hS_inv_mul g h))
  · rcases Gamma_two_in_GammaTheta_coset_decomp h2 with h | h
    · exact .inr (.inr (.inl h))
    · have h' := hS_inv_mul (T⁻¹ * g) h
      rw [← mul_assoc, ← mul_inv_rev] at h'
      exact .inr (.inr (.inr (.inl h')))
  · rcases Gamma_two_in_GammaTheta_coset_decomp h3 with h | h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · have hTSTg : (T * S * T) * g ∈ CongruenceSubgroup.Gamma 2 := by
        simpa only [← mul_assoc, hS_ST_inv] using h
      have hinv : (T * S * T)⁻¹ * g = lowerShearTwo⁻¹ * ((T * S * T) * g) := by
        conv_rhs => rw [← hTST_sq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      refine .inr (.inr (.inr (.inr (.inr ?_))))
      rw [hinv]
      exact mul_mem (inv_mem lowerShearTwo_mem_Gamma_two) hTSTg

end ModularGroup

namespace Complex

/-! ### $\Gamma(2)$-Invariance and the Six-Coset $\mathrm{SL}_2(\mathbb{Z})$ Orbit -/

private lemma ellipticLambda_T_sq_smul (τ : ℍ) :
    ellipticLambda ↑(ModularGroup.T ^ (2 : ℤ) • τ) = ellipticLambda τ := by
  have hT2 : (↑(ModularGroup.T ^ (2 : ℤ) • τ) : ℂ) = (τ : ℂ) + 2 := by
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  rw [hT2, ellipticLambda_add_two]

private lemma ellipticLambda_lowerShearTwo_smul (τ : ℍ) :
    ellipticLambda ↑(ModularGroup.lowerShearTwo • τ) = ellipticLambda τ := by
  have hT_inv : ellipticLambda ↑((ModularGroup.T ^ (2 : ℤ))⁻¹ • (ModularGroup.S • τ)) =
      ellipticLambda ↑(ModularGroup.S • τ) := by
    have h := ellipticLambda_T_sq_smul ((ModularGroup.T ^ (2 : ℤ))⁻¹ • (ModularGroup.S • τ))
    simpa only [smul_inv_smul] using h.symm
  have hS_inv : ModularGroup.S⁻¹ • τ = ModularGroup.S • τ := by
    rw [ModularGroup.S_inv, ModularGroup.SL_neg_smul]
  rw [ModularGroup.lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv, mul_smul, mul_smul, hS_inv,
    ellipticLambda_S_smul, show ModularGroup.T ^ (-2 : ℤ) = (ModularGroup.T ^ (2 : ℤ))⁻¹ from
      zpow_neg _ 2, hT_inv, ellipticLambda_S_smul, sub_sub_cancel]

/-- $\Gamma(2)$-invariance of $\lambda$: for every $\gamma \in \Gamma(2)$ and $\tau \in \mathbb{H}$,
$\lambda(\gamma \cdot \tau) = \lambda(\tau)$. -/
theorem ellipticLambda_gamma_two_smul {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 2)
    (τ : ℍ) : ellipticLambda ↑(γ • τ) = ellipticLambda τ := by
  rw [ModularGroup.Gamma_two_eq_closure] at hγ
  induction hγ using Subgroup.closure_induction generalizing τ with
  | one => rw [one_smul]
  | mem g hg =>
    rcases hg with rfl | rfl | rfl
    · have hneg1 : (-1 : SL(2, ℤ)) • τ = τ := by
        simpa only [one_smul] using ModularGroup.SL_neg_smul (1 : SL(2, ℤ)) τ
      rw [hneg1]
    · exact ellipticLambda_T_sq_smul τ
    · exact ellipticLambda_lowerShearTwo_smul τ
  | mul g h _ _ hg hh => rw [mul_smul, hg, hh]
  | inv g _ hg => rw [← hg, smul_inv_smul]

/-- Value of $\lambda((T S) \cdot \tau) = (\lambda(\tau) - 1) / \lambda(\tau)$. -/
theorem ellipticLambda_T_mul_S_smul (τ : ℍ) :
    ellipticLambda ↑((ModularGroup.T * ModularGroup.S) • τ) =
      (ellipticLambda τ - 1) / ellipticLambda τ := by
  rw [mul_smul, ellipticLambda_T_smul, ellipticLambda_S_smul]
  have h0 : ellipticLambda τ ≠ 0 := ellipticLambda_ne_zero τ.im_pos
  field_simp [h0]
  ring

/-- Value of $\lambda((S T) \cdot \tau) = (1 - \lambda(\tau))^{-1}$. -/
theorem ellipticLambda_S_mul_T_smul (τ : ℍ) :
    ellipticLambda ↑((ModularGroup.S * ModularGroup.T) • τ) =
      (1 - ellipticLambda τ)⁻¹ := by
  rw [mul_smul, ellipticLambda_S_smul, ellipticLambda_T_smul]
  have h1 : ellipticLambda τ - 1 ≠ 0 := sub_ne_zero.mpr (ellipticLambda_ne_one τ.im_pos)
  have h1' : 1 - ellipticLambda τ ≠ 0 := sub_ne_zero.mpr (ellipticLambda_ne_one τ.im_pos).symm
  field_simp [h1, h1']
  ring

/-- Value of $\lambda((T S T) \cdot \tau) = \lambda(\tau)^{-1}$. -/
theorem ellipticLambda_T_mul_S_mul_T_smul (τ : ℍ) :
    ellipticLambda ↑((ModularGroup.T * ModularGroup.S * ModularGroup.T) • τ) =
      (ellipticLambda τ)⁻¹ := by
  rw [mul_assoc, mul_smul, ellipticLambda_T_smul, ellipticLambda_S_mul_T_smul]
  have h0 : ellipticLambda τ ≠ 0 := ellipticLambda_ne_zero τ.im_pos
  have h1 : 1 - ellipticLambda τ ≠ 0 := sub_ne_zero.mpr (ellipticLambda_ne_one τ.im_pos).symm
  field_simp [h0, h1]
  ring

/-- Six-coset orbit theorem for $\lambda$: for every $g \in \mathrm{SL}_2(\mathbb{Z})$ and
$\tau \in \mathbb{H}$, writing $a = \lambda(\tau)$, $\lambda(g \cdot \tau)$ belongs to the
six-element anharmonic orbit
$\{a,\, 1 - a,\, a / (a - 1),\, (a - 1) / a,\, (1 - a)^{-1},\, a^{-1}\}$. -/
theorem ellipticLambda_sl_smul_mem (g : SL(2, ℤ)) (τ : ℍ) :
    ellipticLambda ↑(g • τ) ∈
      ({ellipticLambda τ, 1 - ellipticLambda τ, ellipticLambda τ / (ellipticLambda τ - 1),
        (ellipticLambda τ - 1) / ellipticLambda τ, (1 - ellipticLambda τ)⁻¹,
        (ellipticLambda τ)⁻¹} : Set ℂ) := by
  have step (r : SL(2, ℤ)) (hr : r⁻¹ * g ∈ CongruenceSubgroup.Gamma 2) :
      ellipticLambda ↑(g • τ) = ellipticLambda ↑(r • τ) := by
    have hg : g = r * (r⁻¹ * g) := by simp
    conv_lhs => rw [hg, mul_smul]
    have hconj : r * (r⁻¹ * g) * r⁻¹ ∈ CongruenceSubgroup.Gamma 2 :=
      (CongruenceSubgroup.Gamma_normal 2).conj_mem _ hr r
    have hr_inv : r • ((r⁻¹ * g) • τ) = (r * (r⁻¹ * g) * r⁻¹) • (r • τ) := by
      simp [mul_smul]
    rw [hr_inv, ellipticLambda_gamma_two_smul hconj]
  rcases ModularGroup.gamma_two_coset_cases g with h1 | h2 | h3 | h4 | h5 | h6
  · rw [ellipticLambda_gamma_two_smul h1 τ]; simp
  · rw [step ModularGroup.S h2, ellipticLambda_S_smul]; simp
  · rw [step ModularGroup.T h3, ellipticLambda_T_smul]; simp
  · rw [step (ModularGroup.T * ModularGroup.S) h4, ellipticLambda_T_mul_S_smul]; simp
  · rw [step (ModularGroup.S * ModularGroup.T) h5, ellipticLambda_S_mul_T_smul]; simp
  · rw [step (ModularGroup.T * ModularGroup.S * ModularGroup.T) h6,
      ellipticLambda_T_mul_S_mul_T_smul]
    simp

/-! ### Special Values and Exponential Decay at $i\infty$ -/

/-- Exact evaluation $\lambda(i) = 1 / 2$. -/
theorem ellipticLambda_I : ellipticLambda I = 1 / 2 := by
  have hS : (↑(ModularGroup.S • UpperHalfPlane.I) : ℂ) = I := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I]
    simp
  have heq := ellipticLambda_S_smul UpperHalfPlane.I
  rw [hS, UpperHalfPlane.coe_I] at heq
  linear_combination (1 / 2 : ℂ) * heq

/-- Exact evaluation $\lambda(T \cdot i) = -1$. -/
theorem ellipticLambda_T_smul_I :
    ellipticLambda ↑(ModularGroup.T • UpperHalfPlane.I) = -1 := by
  rw [ellipticLambda_T_smul, UpperHalfPlane.coe_I, ellipticLambda_I]
  norm_num

/-- Exact evaluation $\lambda(i + 1) = -1$. -/
theorem ellipticLambda_add_one_I : ellipticLambda (I + 1) = -1 := by
  rw [ellipticLambda_add_one (by simp), ellipticLambda_I]
  norm_num

/-- Exact evaluation $\lambda((S T) \cdot i) = 2$. -/
theorem ellipticLambda_S_mul_T_smul_I :
    ellipticLambda ↑((ModularGroup.S * ModularGroup.T) • UpperHalfPlane.I) = 2 := by
  rw [ellipticLambda_S_mul_T_smul, UpperHalfPlane.coe_I, ellipticLambda_I]
  norm_num

private lemma thetaTwo_eq_two_mul_tsum_nat {τ : ℂ} (hτ : 0 < τ.im) :
    thetaTwo τ = 2 * ∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [thetaTwo_def, ← tsum_nat_add_neg_add_one (summable_thetaTwo_term hτ)]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hsq : (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by
    push_cast; ring
  rw [hsq, Int.cast_natCast, two_mul]

/-- Exponential decay $\vartheta_2(\tau) = O(e^{-\pi\,\mathrm{Im}\,\tau / 4})$ as
$\mathrm{Im}\,\tau \to \infty$. -/
theorem isBigO_at_im_infty_thetaTwo :
    thetaTwo =O[comap im atTop] fun τ : ℂ ↦ Real.exp (-π * τ.im / 4) := by
  rw [isBigO_iff]
  refine ⟨2 / (1 - Real.exp (-π)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ) |>.comap im] with τ hτ_ge
  have hτ : 0 < τ.im := lt_of_lt_of_le zero_lt_one hτ_ge
  have hr_pos : 0 < Real.exp (-π * τ.im) := Real.exp_pos _
  have hr_lt : Real.exp (-π * τ.im) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr_le : Real.exp (-π * τ.im) ≤ Real.exp (-π) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h1pi_pos : 0 < 1 - Real.exp (-π) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  let u : ℕ → ℂ := fun n ↦ cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)
  have hsumm : Summable fun n : ℕ ↦ ‖u n‖ :=
    (summable_norm_thetaTwo_term hτ).comp_injective Int.ofNat_injective
  have hbound : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-π * τ.im / 4) * (Real.exp (-π * τ.im)) ^ n :=
    fun n ↦ by
      have hnorm := norm_thetaTwo_term (n : ℤ) τ
      simp only [Int.cast_natCast] at hnorm
      change ‖u n‖ = _ at hnorm
      rw [hnorm, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hquad : (n : ℝ) + 1 / 4 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
        rw [show ((n : ℝ) + 1 / 2) ^ 2 = (n : ℝ) ^ 2 + (n : ℝ) + 1 / 4 by ring]
        linarith [sq_nonneg (n : ℝ)]
      have hpi : 0 < π * τ.im := mul_pos Real.pi_pos hτ
      have hmul := mul_le_mul_of_nonneg_right hquad hpi.le
      linarith
  have hgeom : Summable fun n : ℕ ↦ Real.exp (-π * τ.im / 4) * (Real.exp (-π * τ.im)) ^ n :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have htsum_le : ‖∑' n : ℕ, u n‖ ≤ Real.exp (-π * τ.im / 4) / (1 - Real.exp (-π * τ.im)) := by
    calc
      ‖∑' n : ℕ, u n‖ ≤ ∑' n : ℕ, ‖u n‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' n : ℕ, Real.exp (-π * τ.im / 4) * (Real.exp (-π * τ.im)) ^ n :=
          hsumm.tsum_le_tsum hbound hgeom
      _ = Real.exp (-π * τ.im / 4) * (1 - Real.exp (-π * τ.im))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
      _ = Real.exp (-π * τ.im / 4) / (1 - Real.exp (-π * τ.im)) := div_eq_mul_inv _ _
  have hfrac_le : Real.exp (-π * τ.im / 4) / (1 - Real.exp (-π * τ.im)) ≤
      Real.exp (-π * τ.im / 4) / (1 - Real.exp (-π)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le h1pi_pos (by linarith)
  rw [thetaTwo_eq_two_mul_tsum_nat hτ, norm_mul, norm_ofNat,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    2 * ‖∑' n : ℕ, u n‖ ≤ 2 * (Real.exp (-π * τ.im / 4) / (1 - Real.exp (-π))) :=
        mul_le_mul_of_nonneg_left (htsum_le.trans hfrac_le) (by norm_num)
    _ = 2 / (1 - Real.exp (-π)) * Real.exp (-π * τ.im / 4) := by ring

/-- Exponential decay $\lambda(\tau) = O(e^{-\pi\,\mathrm{Im}\,\tau})$ as
$\mathrm{Im}\,\tau \to \infty$. -/
theorem isBigO_at_im_infty_ellipticLambda :
    ellipticLambda =O[comap im atTop] fun τ : ℂ ↦ Real.exp (-π * τ.im) := by
  have h2pow : (fun τ : ℂ ↦ thetaTwo τ ^ 4) =O[comap im atTop]
      fun τ : ℂ ↦ Real.exp (-π * τ.im) := by
    have hpow := isBigO_at_im_infty_thetaTwo.pow 4
    refine hpow.congr (fun _ ↦ rfl) fun τ ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3_lim : Tendsto (fun τ : ℂ ↦ (thetaThree τ ^ 4)⁻¹) (comap im atTop) (𝓝 1) := by
    have h0 : Tendsto (fun τ : ℂ ↦ thetaThree τ) (comap im atTop) (𝓝 1) := by
      simpa only [funext thetaThree_def] using TauCeti.tendsto_jacobiTheta_comap_im_atTop
    simpa only [one_pow, inv_one] using (h0.pow 4).inv₀ (by norm_num)
  have h3_O : (fun τ : ℂ ↦ (thetaThree τ ^ 4)⁻¹) =O[comap im atTop] fun _ : ℂ ↦ (1 : ℝ) :=
    h3_lim.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  simpa only [funext ellipticLambda_def, div_eq_mul_inv, mul_one] using h2pow.mul h3_O

/-- Limit at the cusp $i\infty$: $\lim_{\mathrm{Im}\,\tau \to \infty} \lambda(\tau) = 0$. -/
theorem tendsto_ellipticLambda_im_atTop :
    Tendsto ellipticLambda (comap im atTop) (𝓝 0) := by
  have hexp : Tendsto (fun τ : ℂ ↦ Real.exp (-π * τ.im)) (comap im atTop) (𝓝 0) := by
    have hmul : Tendsto (fun y : ℝ ↦ -π * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos)
    exact (Real.tendsto_exp_atBot.comp hmul).comp tendsto_comap
  exact isBigO_at_im_infty_ellipticLambda.trans_tendsto hexp

end Complex
