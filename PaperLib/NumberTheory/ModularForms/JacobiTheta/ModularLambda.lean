module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Eta
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo
import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant

/-!
# Level-Two Jacobi Theta Nullvalues and the Modular Lambda Function

This module defines the level-two Jacobi theta nullvalues $\theta_4(\tau) = \theta(\tau + 1)$
(`PaperLib.Complex.jacobiTheta₄`) and $\theta_2(\tau) = e^{\pi i \tau / 4} \theta(\tau / 2, \tau)$
(`PaperLib.Complex.jacobiTheta₂Null`), complements Mathlib's $\theta_3(\tau) = \theta(\tau)$
(`jacobiTheta`), and develops the modular lambda function
$\lambda(\tau) = (\theta_2(\tau) / \theta_3(\tau))^4$ (`PaperLib.Complex.modularLambda`) on the
upper half-plane $\mathbb{H}$.

Using `Complex.jacobiTheta_eq_tprod` and `Complex.jacobiTheta₂_eq_tprod`, we derive the infinite
product expansions of $\theta_4$ and $\theta_2$, connect the quotients $\theta_k(\tau)/\eta(\tau)$
to the level-two Siegel functions $g_{(0,1/2)}, g_{(1/2,0)}, g_{(1/2,1/2)}$, deduce Jacobi's
quartic identity $\theta_3^4 = \theta_2^4 + \theta_4^4$ and product identity
$\theta_2^4 \theta_3^4 \theta_4^4 = 16 \eta^{12}$, prove the real $S$-inversion law on the
imaginary axis, and establish the modular transformations of $\lambda$, the special value
$\lambda(i) = 1/2$, the $j$-invariant relation
$256(\lambda^2 - \lambda + 1)^3 = j \lambda^2 (1 - \lambda)^2$, and the discriminant relation
$\lambda^2 (1 - \lambda)^2 \theta_3^{24} = 256 \eta^{24}$.

## Main declarations

- `PaperLib.Complex.jacobiTheta₄`, `PaperLib.Complex.jacobiTheta₄_def`,
  `PaperLib.Complex.jacobiTheta₄_eq_tprod`, `PaperLib.Complex.jacobiTheta₄_I_mul`,
  `PaperLib.Complex.jacobiTheta₄_ne_zero`, `PaperLib.Complex.jacobiTheta₄_I_mul_pos`:
  alternating theta nullvalue $\theta_4$, Euler product, real-axis bridge, nonvanishing, and
  positivity on $i\mathbb{R}_{>0}$.
- `PaperLib.Complex.jacobiTheta₂Null`, `PaperLib.Complex.jacobiTheta₂Null_def`,
  `PaperLib.Complex.jacobiTheta₂Null_eq_tsum`, `PaperLib.Complex.jacobiTheta₂Null_eq_tprod`,
  `PaperLib.Complex.jacobiTheta₂Null_ne_zero`, `PaperLib.Complex.jacobiTheta₂Null_I_mul_pos`:
  half-shifted theta nullvalue $\theta_2$, $q$-series, Euler product, nonvanishing, and positivity
  on $i\mathbb{R}_{>0}$.
- `PaperLib.Complex.jacobiTheta₂Null_div_eta_pow_four`,
  `PaperLib.Complex.jacobiTheta₄_div_eta_pow_four`, `PaperLib.Complex.jacobiTheta_div_eta_pow_four`,
  `PaperLib.Complex.jacobiTheta_ne_zero_uhp`,
  `PaperLib.Complex.jacobiTheta_pow_four_eq_jacobiTheta₂Null_add_jacobiTheta₄`,
  `PaperLib.Complex.jacobiTheta₂Null_mul_jacobiTheta_mul_jacobiTheta₄_pow_four`,
  `PaperLib.Complex.jacobiTheta₄_I_mul_pow_four`: Siegel-function and Dedekind-eta links, Jacobi's
  quartic and product identities, and real $S$-inversion.
- `PaperLib.Complex.modularLambda`, `PaperLib.Complex.modularLambda_def`,
  `PaperLib.Complex.modularLambda_ne_zero`, `PaperLib.Complex.modularLambda_ne_one`,
  `PaperLib.Complex.one_sub_modularLambda_eq`, `PaperLib.Complex.modularLambda_neg_one_div`,
  `PaperLib.Complex.modularLambda_S_smul`, `PaperLib.Complex.modularLambda_I`,
  `PaperLib.Complex.j_mul_modularLambda_sq_mul_one_sub_sq`,
  `PaperLib.Complex.jacobiTheta_pow_24_eq_discriminant`,
  `PaperLib.Complex.mdifferentiable_jacobiTheta₂Null`,
  `PaperLib.Complex.mdifferentiable_jacobiTheta₄`, `PaperLib.Complex.mdifferentiable_modularLambda`:
  modular $\lambda$-function, transformations, special value at $i$, $j$-invariant and discriminant
  relations, and holomorphy on $\mathbb{H}$.
-/

public section

noncomputable section

open Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups Manifold ComplexOrder

namespace PaperLib.Complex

/-! ### Part 1: The Theta Nullvalue $\theta_4$ -/

/-- The level-two Jacobi theta nullvalue $\theta_4(\tau) = \theta(\tau + 1) =
\sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 \tau}$. -/
def jacobiTheta₄ (τ : ℂ) : ℂ := jacobiTheta (τ + 1)

/-- Definitional equation for `PaperLib.Complex.jacobiTheta₄`. -/
lemma jacobiTheta₄_def (τ : ℂ) : jacobiTheta₄ τ = jacobiTheta (τ + 1) := by rfl

private lemma im_add_one_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ + 1).im := by
  simpa using hτ

/-- Euler product expansion of $\theta_4(\tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_4(\tau) = \prod_{m = 0}^{\infty} (1 - e^{2\pi i (m + 1)\tau})
(1 - e^{\pi i (2m + 1)\tau})^2$. -/
theorem jacobiTheta₄_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₄ τ =
      ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) *
        (1 - cexp (π * I * τ) ^ (2 * m + 1)) ^ 2 := by
  rw [jacobiTheta₄_def, Complex.jacobiTheta_eq_tprod (im_add_one_pos hτ)]
  refine tprod_congr fun m ↦ ?_
  have hq : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hs : cexp (π * I * (τ + 1)) = -cexp (π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hodd : (-cexp (π * I * τ)) ^ (2 * m + 1) = -(cexp (π * I * τ) ^ (2 * m + 1)) := by
    rw [pow_add, pow_mul, neg_sq, pow_one]; ring
  rw [hq, hs, hodd, ← sub_eq_add_neg]

/-- Bridge from `PaperLib.Complex.jacobiTheta₄` to `Real.jacobiTheta₄` on the imaginary axis. -/
theorem jacobiTheta₄_I_mul (y : ℝ) : jacobiTheta₄ (I * y) = Real.jacobiTheta₄ y := by
  rw [jacobiTheta₄_def, add_comm, Real.ofReal_jacobiTheta₄]

/-- Nonvanishing of $\theta_4(\tau)$ on the upper half-plane. -/
theorem jacobiTheta₄_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta₄ τ ≠ 0 := by
  rw [jacobiTheta₄_def]
  exact _root_.jacobiTheta_ne_zero (im_add_one_pos hτ)

/-- Strict positivity of $\theta_4(iy)$ for $y > 0$. -/
theorem jacobiTheta₄_I_mul_pos {y : ℝ} (hy : 0 < y) : 0 < jacobiTheta₄ (I * y) := by
  rw [jacobiTheta₄_def, add_comm]
  exact TauCeti.jacobiTheta_one_add_I_mul_pos hy

/-- Shifting $\tau$ by $1$ swaps $\theta_4$ and $\theta$: $\theta_4(\tau + 1) = \theta(\tau)$. -/
theorem jacobiTheta₄_add_one (τ : ℂ) : jacobiTheta₄ (τ + 1) = jacobiTheta τ := by
  rw [jacobiTheta₄_def, add_assoc, one_add_one_eq_two, add_comm, jacobiTheta_two_add]

/-- Periodicity of $\theta_4$ under $\tau \mapsto \tau + 2$. -/
theorem jacobiTheta₄_add_two (τ : ℂ) : jacobiTheta₄ (τ + 2) = jacobiTheta₄ τ := by
  rw [jacobiTheta₄_def, jacobiTheta₄_def, show τ + 2 + 1 = 2 + (τ + 1) by ring,
    jacobiTheta_two_add]

/-- Complex differentiability of $\theta_4$ at every point of the upper half-plane. -/
theorem differentiableAt_jacobiTheta₄ {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ jacobiTheta₄ τ := by
  have hfun : jacobiTheta₄ = fun z ↦ jacobiTheta (z + 1) := funext jacobiTheta₄_def
  rw [hfun]
  exact (differentiableAt_jacobiTheta (im_add_one_pos hτ)).comp τ (differentiableAt_id.add_const 1)

/-- Holomorphy of $\theta_4$ as a function on the upper half-plane $\mathbb{H}$. -/
theorem mdifferentiable_jacobiTheta₄ : MDiff fun τ : ℍ ↦ jacobiTheta₄ τ :=
  fun τ ↦ (differentiableAt_jacobiTheta₄ τ.im_pos).mdifferentiableAt.comp τ τ.mdifferentiable_coe

/-! ### Part 2: The Theta Nullvalue $\theta_2$ -/

/-- The level-two Jacobi theta nullvalue
$\theta_2(\tau) = e^{\pi i \tau / 4} \theta(\tau / 2, \tau) =
\sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau}$. -/
def jacobiTheta₂Null (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

/-- Definitional equation for `PaperLib.Complex.jacobiTheta₂Null`. -/
lemma jacobiTheta₂Null_def (τ : ℂ) :
    jacobiTheta₂Null τ = cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by rfl

private lemma exp_mul_jacobiTheta₂_term_eq (n : ℤ) (τ : ℂ) :
    cexp (π * I * τ / 4) * jacobiTheta₂_term n (τ / 2) τ =
      cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- Series expansion $\theta_2(\tau) = \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau}$. -/
theorem jacobiTheta₂Null_eq_tsum (τ : ℂ) :
    jacobiTheta₂Null τ = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [jacobiTheta₂Null_def]
  rcases lt_or_ge 0 τ.im with hτ | hτ
  · have hsum : Summable (fun n : ℤ ↦ jacobiTheta₂_term n (τ / 2) τ) :=
      (summable_jacobiTheta₂_term_iff (τ / 2) τ).mpr hτ
    rw [jacobiTheta₂, ← hsum.tsum_mul_left (cexp (π * I * τ / 4))]
    exact tsum_congr fun n ↦ exp_mul_jacobiTheta₂_term_eq n τ
  · rw [jacobiTheta₂_undef _ hτ, mul_zero]
    symm
    refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
    have hs' : Summable fun n : ℤ ↦ jacobiTheta₂_term n (τ / 2) τ := by
      refine (hs.mul_left (cexp (-(π * I * τ / 4)))).congr fun n ↦ ?_
      rw [← exp_mul_jacobiTheta₂_term_eq n τ, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
    exact (summable_jacobiTheta₂_term_iff (τ / 2) τ).not.mpr (not_lt.mpr hτ) hs'

private lemma norm_exp_two_pi_I_lt_one_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma tprod_one_sub_mul_one_add_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) ^ 2) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) * (∏' m : ℕ, (1 + q ^ (m + 1))) ^ 2 := by
  have hm_sub : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_add : Multipliable fun m : ℕ ↦ 1 + q ^ (m + 1) := TauCeti.multipliable_one_add_pow hq
  rw [hm_sub.tprod_mul (hm_add.pow 2), hm_add.tprod_pow 2]

private lemma tprod_one_sub_mul_one_sub_odd_sq {q s : ℂ} (hq : ‖q‖ < 1) (hs : ‖s‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1)) * (1 - s ^ (2 * m + 1)) ^ 2) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) * (∏' m : ℕ, (1 - s ^ (2 * m + 1))) ^ 2 := by
  have hm_sub : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_odd : Multipliable fun m : ℕ ↦ 1 - s ^ (2 * m + 1) :=
    TauCeti.multipliable_one_sub_pow_odd hs
  rw [hm_sub.tprod_mul (hm_odd.pow 2), hm_odd.tprod_pow 2]

private lemma tprod_one_sub_mul_one_add_odd_sq {q s : ℂ} (hq : ‖q‖ < 1) (hs : ‖s‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1)) * (1 + s ^ (2 * m + 1)) ^ 2) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) * (∏' m : ℕ, (1 + s ^ (2 * m + 1))) ^ 2 := by
  have hm_sub : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_odd : Multipliable fun m : ℕ ↦ 1 + s ^ (2 * m + 1) :=
    TauCeti.multipliable_one_add_pow_odd hs
  rw [hm_sub.tprod_mul (hm_odd.pow 2), hm_odd.tprod_pow 2]

private lemma tprod_theta2_factor {q s : ℂ} (hq : ‖q‖ < 1) (hs0 : s ≠ 0) (hsq : q = s ^ 2) :
    (∏' m : ℕ, (1 - q ^ (m + 1)) * (1 + s ^ (2 * m + 1) * s) *
        (1 + s ^ (2 * m + 1) * s⁻¹)) =
      2 * ∏' m : ℕ, (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) ^ 2 := by
  have hm_sub : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_add : Multipliable fun m : ℕ ↦ 1 + q ^ (m + 1) := TauCeti.multipliable_one_add_pow hq
  have hp_add0 : HasProd (fun m : ℕ ↦ 1 + q ^ m)
      ((1 + q ^ 0) * ∏' m : ℕ, (1 + q ^ (m + 1))) :=
    (hm_add.hasProd).zero_mul (f := fun m : ℕ ↦ 1 + q ^ m)
  have hm_add0 : Multipliable fun m : ℕ ↦ 1 + q ^ m := hp_add0.multipliable
  have hsplit : (∏' m : ℕ, (1 + q ^ m)) = 2 * ∏' m : ℕ, (1 + q ^ (m + 1)) := by
    rw [hp_add0.tprod_eq, pow_zero, one_add_one_eq_two]
  have hfac : ∀ m : ℕ,
      (1 - q ^ (m + 1)) * (1 + s ^ (2 * m + 1) * s) * (1 + s ^ (2 * m + 1) * s⁻¹) =
        (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) * (1 + q ^ m) := fun m ↦ by
    have h1 : s ^ (2 * m + 1) * s = q ^ (m + 1) := by
      rw [hsq, ← pow_mul]; ring
    have h2 : s ^ (2 * m + 1) * s⁻¹ = q ^ m := by
      rw [hsq, ← pow_mul, pow_add, pow_one, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [h1, h2]
  rw [tprod_congr hfac, (hm_sub.mul hm_add).tprod_mul hm_add0, hm_sub.tprod_mul hm_add, hsplit,
    tprod_one_sub_mul_one_add_sq hq]
  ring

/-- Euler product expansion of $\theta_2(\tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_2(\tau) = 2 e^{\pi i \tau / 4} \prod_{m = 0}^{\infty} (1 - e^{2\pi i (m + 1)\tau})
(1 + e^{2\pi i (m + 1)\tau})^2$. -/
theorem jacobiTheta₂Null_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂Null τ =
      2 * cexp (π * I * τ / 4) *
        ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) *
          (1 + cexp (2 * π * I * τ) ^ (m + 1)) ^ 2 := by
  have hw : cexp (2 * π * I * (τ / 2)) = cexp (π * I * τ) := by congr 1; ring
  rw [jacobiTheta₂Null_def, Complex.jacobiTheta₂_eq_tprod hτ (τ / 2), hw,
    tprod_theta2_factor (norm_exp_two_pi_I_lt_one_of_im_pos hτ) (Complex.exp_ne_zero _)
      (TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ)]
  ring

/-- Nonvanishing of $\theta_2(\tau)$ on the upper half-plane. -/
theorem jacobiTheta₂Null_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta₂Null τ ≠ 0 := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos hτ
  have hne1 : ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq
  have hne2 : ∏' m : ℕ, (1 + cexp (2 * π * I * τ) ^ (m + 1)) ≠ 0 := by
    have h0 : ∀ m : ℕ, 1 - cexp (2 * π * I * τ) ^ (m + 1) * (-1) ≠ 0 := fun m hm ↦ by
      have h1 : ‖cexp (2 * π * I * τ) ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero m)
      have hq1 : cexp (2 * π * I * τ) ^ (m + 1) = -1 := by linear_combination hm
      rw [hq1, norm_neg, norm_one] at h1
      linarith
    simpa only [mul_neg_one, sub_neg_eq_add] using TauCeti.tprod_one_sub_pow_mul_ne_zero hq h0
  rw [jacobiTheta₂Null_eq_tprod hτ, tprod_one_sub_mul_one_add_sq hq]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (mul_ne_zero hne1 (pow_ne_zero 2 hne2))

/-- Real-valued series expression for $\theta_2(iy)$ on the imaginary axis. -/
theorem jacobiTheta₂Null_I_mul (y : ℝ) :
    jacobiTheta₂Null (I * y) =
      ((∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * y) : ℝ) : ℂ) := by
  rw [jacobiTheta₂Null_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination Real.pi * ((n : ℂ) + 1 / 2) ^ 2 * y * I_sq

/-- Strict positivity of $\theta_2(iy)$ for $y > 0$. -/
theorem jacobiTheta₂Null_I_mul_pos {y : ℝ} (hy : 0 < y) : 0 < jacobiTheta₂Null (I * y) := by
  have him : 0 < (I * (y : ℂ)).im := by simpa using hy
  have hsum_c : Summable fun n : ℤ ↦ cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (I * y)) := by
    have h := ((summable_jacobiTheta₂_term_iff ((I * y) / 2) (I * y)).mpr him).mul_left
      (cexp (π * I * (I * y) / 4))
    exact h.congr fun n ↦ exp_mul_jacobiTheta₂_term_eq n (I * y)
  have hsum_r : Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * y) := by
    rw [← Complex.summable_ofReal]
    refine hsum_c.congr fun n ↦ ?_
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination Real.pi * ((n : ℂ) + 1 / 2) ^ 2 * y * I_sq
  rw [jacobiTheta₂Null_I_mul y, Complex.zero_lt_real]
  exact hsum_r.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Behavior of $\theta_2$ under $\tau \mapsto \tau + 1$:
$\theta_2(\tau + 1) = e^{\pi i / 4} \theta_2(\tau)$. -/
theorem jacobiTheta₂Null_add_one (τ : ℂ) :
    jacobiTheta₂Null (τ + 1) = cexp (π * I / 4) * jacobiTheta₂Null τ := by
  rw [jacobiTheta₂Null_def, jacobiTheta₂Null_def, Complex.jacobiTheta₂_add_right_one,
    show (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 = π * I / 4 + π * I * τ / 4 by ring, Complex.exp_add, mul_assoc]

/-- Behavior of $\theta_2$ under $\tau \mapsto \tau + 2$:
$\theta_2(\tau + 2) = i \theta_2(\tau)$. -/
theorem jacobiTheta₂Null_add_two (τ : ℂ) :
    jacobiTheta₂Null (τ + 2) = I * jacobiTheta₂Null τ := by
  rw [show τ + 2 = (τ + 1) + 1 by ring, jacobiTheta₂Null_add_one, jacobiTheta₂Null_add_one,
    ← mul_assoc, ← Complex.exp_add, show π * I / 4 + π * I / 4 = π / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- Complex differentiability of $\theta_2$ at every point of the upper half-plane. -/
theorem differentiableAt_jacobiTheta₂Null {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ jacobiTheta₂Null τ := by
  have hfun : jacobiTheta₂Null = fun z ↦ cexp (π * I * z / 4) * jacobiTheta₂ (z / 2) z :=
    funext jacobiTheta₂Null_def
  rw [hfun]
  have hpair : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) (τ / 2, τ) :=
    (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt
  have hinner : DifferentiableAt ℂ (fun z : ℂ ↦ (z / 2, z)) τ :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ z / 2) τ).prodMk differentiableAt_id
  have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ jacobiTheta₂ (z / 2) z) τ := by
    change DifferentiableAt ℂ
      ((fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) ∘ fun z : ℂ ↦ (z / 2, z)) τ
    exact DifferentiableAt.comp (f := fun z : ℂ ↦ (z / 2, z)) τ hpair hinner
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (π * I * z / 4)) τ).mul hcomp

/-- Holomorphy of $\theta_2$ as a function on the upper half-plane $\mathbb{H}$. -/
theorem mdifferentiable_jacobiTheta₂Null : MDiff fun τ : ℍ ↦ jacobiTheta₂Null τ :=
  fun τ ↦ (differentiableAt_jacobiTheta₂Null τ.im_pos).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

/-! ### Part 3: Siegel Functions, Dedekind Eta, and Jacobi's Quartic Identity -/

/-- Exact ratio $\theta_2(\tau) / \eta(\tau) = -i\,g_{(0, 1/2)}(\tau)$ on $\mathbb{H}$. -/
theorem jacobiTheta₂Null_div_eta (τ : ℍ) :
    jacobiTheta₂Null τ / η τ = -I * TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos τ.im_pos
  have hp0 : ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq
  have hexp : cexp (π * I * τ / 4) = cexp (π * I * τ / 6) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hI2 : (-I : ℂ) * (2 * I) = 2 := by linear_combination -2 * I_sq
  have he0 : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [jacobiTheta₂Null_eq_tprod τ.im_pos, tprod_one_sub_mul_one_add_sq hq,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod τ, hexp,
    TauCeti.ModularForm.siegelFunction_zero_half τ.im_pos]
  calc 2 * (cexp (π * I * τ / 6) * cexp (2 * π * I * τ / 24)) *
          ((∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1))) *
            (∏' m : ℕ, (1 + cexp (2 * π * I * τ) ^ (m + 1))) ^ 2) /
          (cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)))
      = 2 * cexp (π * I * τ / 6) *
          (∏' m : ℕ, (1 + cexp (2 * π * I * τ) ^ (m + 1))) ^ 2 := by
            field_simp [hp0, he0]
    _ = ((-I : ℂ) * (2 * I)) * cexp (π * I * τ / 6) *
          (∏' m : ℕ, (1 + cexp (2 * π * I * τ) ^ (m + 1))) ^ 2 := by rw [hI2]
    _ = -I * (2 * I * cexp (π * I * τ / 6) *
          (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) := by ring

/-- Exact ratio $\theta_4(\tau) / \eta(\tau) = -g_{(1/2, 0)}(\tau)$ on $\mathbb{H}$. -/
theorem jacobiTheta₄_div_eta (τ : ℍ) :
    jacobiTheta₄ τ / η τ = -TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos τ.im_pos
  have hs : ‖cexp (π * I * τ)‖ < 1 := TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one τ.im_pos
  have hp0 : ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq
  have hexp : cexp (-(π * I * τ / 12)) * cexp (2 * π * I * τ / 24) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have he0 : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [jacobiTheta₄_eq_tprod τ.im_pos, tprod_one_sub_mul_one_sub_odd_sq hq hs,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod τ,
    TauCeti.ModularForm.siegelFunction_half_zero τ.im_pos]
  calc (∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1))) *
          (∏' m : ℕ, (1 - cexp (π * I * τ) ^ (2 * m + 1))) ^ 2 /
          (cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)))
      = (cexp (-(π * I * τ / 12)) * cexp (2 * π * I * τ / 24)) *
          (∏' m : ℕ, (1 - cexp (π * I * τ) ^ (2 * m + 1))) ^ 2 /
          cexp (2 * π * I * τ / 24) := by rw [hexp, one_mul]; field_simp [hp0]
    _ = -(-cexp (-(π * I * τ / 12)) *
          (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1))) ^ 2) := by
            field_simp [he0]

/-- Exact ratio $\theta(\tau) / \eta(\tau) = -e^{\pi i / 4} g_{(1/2, 1/2)}(\tau)$ on
$\mathbb{H}$. -/
theorem jacobiTheta_div_eta (τ : ℍ) :
    jacobiTheta (τ : ℂ) / η τ =
      -cexp (π * I / 4) * TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos τ.im_pos
  have hs : ‖cexp (π * I * τ)‖ < 1 := TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one τ.im_pos
  have hp0 : ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq
  have hexp :
      cexp (π * I / 4) * cexp (-(π * I / 4)) * cexp (-(π * I * τ / 12)) *
          cexp (2 * π * I * τ / 24) = 1 := by
    simp only [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have he0 : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.jacobiTheta_eq_tprod τ.im_pos, tprod_one_sub_mul_one_add_odd_sq hq hs,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod τ,
    TauCeti.ModularForm.siegelFunction_half_half τ.im_pos]
  calc (∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1))) *
          (∏' m : ℕ, (1 + cexp (π * I * τ) ^ (2 * m + 1))) ^ 2 /
          (cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)))
      = (cexp (π * I / 4) * cexp (-(π * I / 4)) * cexp (-(π * I * τ / 12)) *
            cexp (2 * π * I * τ / 24)) *
          (∏' m : ℕ, (1 + cexp (π * I * τ) ^ (2 * m + 1))) ^ 2 /
          cexp (2 * π * I * τ / 24) := by rw [hexp, one_mul]; field_simp [hp0]
    _ = -cexp (π * I / 4) *
          (-cexp (-(π * I / 4)) * cexp (-(π * I * τ / 12)) *
            (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2) := by
            field_simp [he0]

/-- Fourth-power link $(\theta_2(\tau) / \eta(\tau))^4 = g_{(0, 1/2)}(\tau)^4$ on $\mathbb{H}$. -/
theorem jacobiTheta₂Null_div_eta_pow_four (τ : ℍ) :
    (jacobiTheta₂Null τ / η τ) ^ 4 =
      TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 := by
  rw [jacobiTheta₂Null_div_eta, mul_pow, neg_pow, I_pow_four]
  norm_num

/-- Fourth-power link $(\theta_4(\tau) / \eta(\tau))^4 = g_{(1/2, 0)}(\tau)^4$ on $\mathbb{H}$. -/
theorem jacobiTheta₄_div_eta_pow_four (τ : ℍ) :
    (jacobiTheta₄ τ / η τ) ^ 4 =
      TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4 := by
  rw [jacobiTheta₄_div_eta, neg_pow]
  norm_num

/-- Fourth-power link $(\theta(\tau) / \eta(\tau))^4 = -g_{(1/2, 1/2)}(\tau)^4$ on $\mathbb{H}$. -/
theorem jacobiTheta_div_eta_pow_four (τ : ℍ) :
    (jacobiTheta τ / η τ) ^ 4 =
      -(TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) := by
  have h4 : (-cexp (π * I / 4)) ^ 4 = -1 := by
    rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, ← Complex.exp_nat_mul,
      show ((4 : ℕ) : ℂ) * (π * I / 4) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [jacobiTheta_div_eta, mul_pow, h4, neg_one_mul]

/-- Nonvanishing of $\theta(\tau)$ on the upper half-plane $\mathbb{H}$. -/
theorem jacobiTheta_ne_zero_uhp (τ : ℍ) : jacobiTheta (τ : ℂ) ≠ 0 :=
  _root_.jacobiTheta_ne_zero τ.im_pos

/-- **Jacobi's quartic identity**: $\theta(\tau)^4 = \theta_2(\tau)^4 + \theta_4(\tau)^4$ on
$\mathbb{H}$. -/
theorem jacobiTheta_pow_four_eq_jacobiTheta₂Null_add_jacobiTheta₄ (τ : ℍ) :
    jacobiTheta (τ : ℂ) ^ 4 = jacobiTheta₂Null (τ : ℂ) ^ 4 + jacobiTheta₄ (τ : ℂ) ^ 4 := by
  have hη : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.im_pos
  have hsum := TauCeti.ModularForm.siegelFunction_pow_four_add_add τ
  rw [← jacobiTheta₂Null_div_eta_pow_four τ, ← jacobiTheta₄_div_eta_pow_four τ,
    ← neg_eq_iff_eq_neg.mpr (jacobiTheta_div_eta_pow_four τ)] at hsum
  have hdiv : (jacobiTheta₂Null τ ^ 4 + jacobiTheta₄ τ ^ 4 - jacobiTheta τ ^ 4) / η τ ^ 4 = 0 := by
    rw [div_pow, div_pow, div_pow] at hsum
    linear_combination hsum
  exact (eq_of_sub_eq_zero ((div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 4 hη))).symm

/-- **Jacobi's triple theta product identity** in $\eta$:
$\theta_2(\tau) \theta(\tau) \theta_4(\tau) = 2 \eta(\tau)^3$ on $\mathbb{H}$. -/
theorem jacobiTheta₂Null_mul_jacobiTheta_mul_jacobiTheta₄ (τ : ℍ) :
    jacobiTheta₂Null τ * jacobiTheta τ * jacobiTheta₄ τ = 2 * η τ ^ 3 := by
  have hη : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.im_pos
  have hprod := TauCeti.ModularForm.siegelFunction_zero_half_mul_half_zero_mul_half_half τ.im_pos
  have h1 := jacobiTheta₂Null_div_eta τ
  have h2 := jacobiTheta₄_div_eta τ
  have h3 := jacobiTheta_div_eta τ
  have he : I * cexp (π * I / 4) * cexp (2 * π * I / 8) = -1 := by
    calc I * cexp (π * I / 4) * cexp (2 * π * I / 8)
        = cexp (π / 2 * I) * cexp (π * I / 4) * cexp (2 * π * I / 8) :=
            congrArg (· * cexp (π * I / 4) * cexp (2 * π * I / 8))
              Complex.exp_pi_div_two_mul_I.symm
      _ = cexp (π * I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            ring
      _ = -1 := Complex.exp_pi_mul_I
  have hdiv : (jacobiTheta₂Null τ * jacobiTheta τ * jacobiTheta₄ τ) / η τ ^ 3 = 2 := by
    calc (jacobiTheta₂Null τ * jacobiTheta τ * jacobiTheta₄ τ) / η τ ^ 3
        = (jacobiTheta₂Null τ / η τ) * (jacobiTheta τ / η τ) * (jacobiTheta₄ τ / η τ) := by
            field_simp [hη]
      _ = (-I * TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ) *
            (-cexp (π * I / 4) * TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ) *
            (-TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ) := by rw [h1, h2, h3]
      _ = (-I * cexp (π * I / 4)) *
            (TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ *
              TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ *
              TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ) := by ring
      _ = (-I * cexp (π * I / 4)) * (2 * cexp (2 * π * I / 8)) := by rw [hprod]
      _ = 2 := by linear_combination -2 * he
  exact (div_eq_iff (pow_ne_zero 3 hη)).mp hdiv

/-- Fourth-power product identity
$\theta_2(\tau)^4 \theta(\tau)^4 \theta_4(\tau)^4 = 16 \eta(\tau)^{12}$ on $\mathbb{H}$. -/
theorem jacobiTheta₂Null_mul_jacobiTheta_mul_jacobiTheta₄_pow_four (τ : ℍ) :
    jacobiTheta₂Null τ ^ 4 * jacobiTheta τ ^ 4 * jacobiTheta₄ τ ^ 4 = 16 * η τ ^ 12 := by
  have h := congrArg (· ^ 4) (jacobiTheta₂Null_mul_jacobiTheta_mul_jacobiTheta₄ τ)
  linear_combination h

/-- Real $S$-inversion on the imaginary axis:
$\theta_4(iy)^4 = y^{-2} \theta_2(i/y)^4$ for $y > 0$. -/
theorem jacobiTheta₄_I_mul_pow_four (y : ℝ) (hy : 0 < y) :
    jacobiTheta₄ (I * y) ^ 4 = ((y : ℂ) ^ (-2 : ℤ)) * jacobiTheta₂Null (I / y) ^ 4 := by
  have hdiv : I / (y : ℂ) = I * ((y⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have h1 : jacobiTheta₄ (I * y) = jacobiTheta₂Null (I / y) / (Real.sqrt y : ℂ) := by
    rw [jacobiTheta₄_def, add_comm, TauCeti.jacobiTheta_one_add_I_mul, hdiv,
      jacobiTheta₂Null_I_mul y⁻¹, Complex.ofReal_div]
    congr 1
    rw [Complex.ofReal_inj, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    congr 1
    field_simp [hy.ne']
    ring
  have hsqrt4 : (Real.sqrt y : ℂ) ^ 4 = (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      Real.sq_sqrt hy.le, Complex.ofReal_pow]
  have hzpow : ((y : ℂ) ^ 2)⁻¹ = (y : ℂ) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two, sq]
  rw [h1, div_pow, hsqrt4, div_eq_mul_inv, hzpow]
  ring

/-! ### Part 4: The Modular Lambda Function -/

/-- The modular lambda function $\lambda(\tau) = (\theta_2(\tau) / \theta(\tau))^4$. -/
def modularLambda (τ : ℂ) : ℂ := (jacobiTheta₂Null τ / jacobiTheta τ) ^ 4

/-- Definitional equation for `PaperLib.Complex.modularLambda`. -/
lemma modularLambda_def (τ : ℂ) :
    modularLambda τ = (jacobiTheta₂Null τ / jacobiTheta τ) ^ 4 := by rfl

/-- Nonvanishing of $\lambda(\tau)$ on the upper half-plane. -/
theorem modularLambda_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : modularLambda τ ≠ 0 := by
  rw [modularLambda_def]
  exact pow_ne_zero 4 (div_ne_zero (jacobiTheta₂Null_ne_zero hτ) (_root_.jacobiTheta_ne_zero hτ))

/-- Complement identity $1 - \lambda(\tau) = (\theta_4(\tau) / \theta(\tau))^4$ on the upper
half-plane. -/
theorem one_sub_modularLambda_eq {τ : ℂ} (hτ : 0 < τ.im) :
    1 - modularLambda τ = (jacobiTheta₄ τ / jacobiTheta τ) ^ 4 := by
  have hθ0 : jacobiTheta τ ≠ 0 := _root_.jacobiTheta_ne_zero hτ
  have hq := jacobiTheta_pow_four_eq_jacobiTheta₂Null_add_jacobiTheta₄ ⟨τ, hτ⟩
  rw [modularLambda_def, div_pow, div_pow, one_sub_div (pow_ne_zero 4 hθ0)]
  exact congrArg (· / jacobiTheta τ ^ 4) (sub_eq_of_eq_add' hq)

/-- $\lambda(\tau) \neq 1$ everywhere on the upper half-plane. -/
theorem modularLambda_ne_one {τ : ℂ} (hτ : 0 < τ.im) : modularLambda τ ≠ 1 := by
  intro h1
  have h := one_sub_modularLambda_eq hτ
  rw [h1, sub_self] at h
  exact (pow_ne_zero 4 (div_ne_zero (jacobiTheta₄_ne_zero hτ) (_root_.jacobiTheta_ne_zero hτ)))
    h.symm

/-- Complex differentiability of $\lambda$ at every point of the upper half-plane. -/
theorem differentiableAt_modularLambda {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ modularLambda τ := by
  have hfun : modularLambda = fun z ↦ (jacobiTheta₂Null z / jacobiTheta z) ^ 4 :=
    funext modularLambda_def
  rw [hfun]
  exact ((differentiableAt_jacobiTheta₂Null hτ).div (differentiableAt_jacobiTheta hτ)
    (_root_.jacobiTheta_ne_zero hτ)).pow 4

/-- Complex differentiability of $\lambda$ on the upper half-plane set $\{z \in \mathbb{C} \mid
\mathrm{Im}\,z > 0\}$. -/
theorem differentiableOn_modularLambda : DifferentiableOn ℂ modularLambda {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_modularLambda hτ).differentiableWithinAt

/-- Holomorphy of $\lambda$ on the upper half-plane $\mathbb{H}$. -/
theorem mdifferentiable_modularLambda : MDiff fun τ : ℍ ↦ modularLambda τ :=
  fun τ ↦ (differentiableAt_modularLambda τ.im_pos).mdifferentiableAt.comp τ τ.mdifferentiable_coe

private lemma modularLambda_eq_neg_siegel_div (τ : ℍ) :
    modularLambda τ =
      -(TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 /
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) := by
  have hη : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.im_pos
  rw [modularLambda_def, div_pow, ← div_div_div_cancel_right₀ (pow_ne_zero 4 hη)
    (jacobiTheta₂Null τ ^ 4) (jacobiTheta τ ^ 4), ← div_pow, ← div_pow,
    jacobiTheta₂Null_div_eta_pow_four τ, jacobiTheta_div_eta_pow_four τ, div_neg]

/-- Transformation of $\lambda$ under $S : \tau \mapsto -1/\tau$:
$\lambda(-1/\tau) = 1 - \lambda(\tau)$ on $\mathbb{H}$. -/
theorem modularLambda_neg_one_div (τ : ℍ) :
    modularLambda (-1 / (τ : ℂ)) = 1 - modularLambda (τ : ℂ) := by
  have hη : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.im_pos
  have hS := modularLambda_eq_neg_siegel_div (ModularGroup.S • τ)
  rw [ModularGroup.coe_S_smul] at hS
  rw [hS, TauCeti.ModularForm.siegelFunction_zero_half_apply_neg_one_div τ.im_pos,
    TauCeti.ModularForm.siegelFunction_half_half_apply_neg_one_div τ.im_pos, mul_pow,
    show (-I : ℂ) ^ 4 = 1 by rw [neg_pow, I_pow_four]; norm_num, one_mul,
    ← jacobiTheta₄_div_eta_pow_four τ, ← neg_eq_iff_eq_neg.mpr (jacobiTheta_div_eta_pow_four τ),
    div_neg, neg_neg, div_pow, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 4 hη),
    ← div_pow, ← one_sub_modularLambda_eq τ.im_pos]

/-- Action of `ModularGroup.S` on $\lambda$:
$\lambda(S \cdot \tau) = 1 - \lambda(\tau)$ on $\mathbb{H}$. -/
theorem modularLambda_S_smul (τ : ℍ) :
    modularLambda ↑(ModularGroup.S • τ) = 1 - modularLambda (τ : ℂ) := by
  rw [ModularGroup.coe_S_smul]
  exact modularLambda_neg_one_div τ

/-- Behavior of $\lambda$ under $\tau \mapsto \tau + 1$:
$\lambda(\tau + 1) = \lambda(\tau) / (\lambda(\tau) - 1)$ on the upper half-plane. -/
theorem modularLambda_add_one {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda (τ + 1) = modularLambda τ / (modularLambda τ - 1) := by
  have hθ : jacobiTheta τ ≠ 0 := _root_.jacobiTheta_ne_zero hτ
  have hθ4 : jacobiTheta₄ τ ≠ 0 := jacobiTheta₄_ne_zero hτ
  have h4 : cexp (π * I / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * (π * I / 4) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [modularLambda_def, jacobiTheta₂Null_add_one, ← jacobiTheta₄_def, div_pow, mul_pow, h4,
    neg_one_mul, modularLambda_def, div_pow]
  have hsub : jacobiTheta₂Null τ ^ 4 / jacobiTheta τ ^ 4 - 1 =
      -(jacobiTheta₄ τ ^ 4 / jacobiTheta τ ^ 4) := by
    have h1 := one_sub_modularLambda_eq hτ
    rw [modularLambda_def, div_pow, div_pow] at h1
    linear_combination -h1
  rw [hsub]
  field_simp [hθ, hθ4]

/-- Periodicity of $\lambda$ under $\tau \mapsto \tau + 2$: $\lambda(\tau + 2) = \lambda(\tau)$. -/
theorem modularLambda_add_two (τ : ℂ) : modularLambda (τ + 2) = modularLambda τ := by
  rw [modularLambda_def, modularLambda_def, jacobiTheta₂Null_add_two, add_comm τ 2,
    jacobiTheta_two_add, div_pow, mul_pow, I_pow_four, one_mul, div_pow]

/-- Invariance of $\lambda$ under $T^2 : \tau \mapsto \tau + 2$ on $\mathbb{H}$. -/
theorem modularLambda_T_sq_smul (τ : ℍ) :
    modularLambda ↑(ModularGroup.T ^ 2 • τ) = modularLambda (τ : ℂ) := by
  have hT2 : ((ModularGroup.T ^ 2 • τ : ℍ) : ℂ) = (τ : ℂ) + 2 := by
    have h2 : ModularGroup.T ^ (2 : ℕ) = ModularGroup.T ^ (2 : ℤ) := rfl
    rw [h2, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  rw [hT2, modularLambda_add_two]

/-- Special value $\lambda(i) = 1 / 2$. -/
@[simp]
theorem modularLambda_I : modularLambda I = 1 / 2 := by
  have h := modularLambda_neg_one_div UpperHalfPlane.I
  have hI : -1 / (UpperHalfPlane.I : ℂ) = I := by
    rw [UpperHalfPlane.coe_I]
    field_simp
    linear_combination -I_sq
  rw [hI, UpperHalfPlane.coe_I] at h
  linear_combination h / 2

/-- **Modular $j$-invariant relation for $\lambda$**:
$256 (\lambda(\tau)^2 - \lambda(\tau) + 1)^3 = j(\tau) \lambda(\tau)^2 (1 - \lambda(\tau))^2$
on $\mathbb{H}$. -/
theorem j_mul_modularLambda_sq_mul_one_sub_sq (τ : ℍ) :
    256 * (modularLambda τ ^ 2 - modularLambda τ + 1) ^ 3 =
      TauCeti.ModularForm.j τ * modularLambda τ ^ 2 * (1 - modularLambda τ) ^ 2 := by
  set A : ℂ := TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4
  set B : ℂ := TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4
  set C : ℂ := TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4
  have hsum : A + B + C = 0 := TauCeti.ModularForm.siegelFunction_pow_four_add_add τ
  have hprod : A * B * C = -16 := TauCeti.ModularForm.siegelFunction_pow_four_mul_mul τ
  have hC0 : C ≠ 0 := fun hC ↦ by rw [hC, mul_zero] at hprod; norm_num at hprod
  have hη : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.im_pos
  have hlam : modularLambda τ = -(A / C) := modularLambda_eq_neg_siegel_div τ
  have h1lam : 1 - modularLambda τ = -(B / C) := by
    rw [one_sub_modularLambda_eq τ.im_pos, div_pow,
      ← div_div_div_cancel_right₀ (pow_ne_zero 4 hη) (jacobiTheta₄ τ ^ 4) (jacobiTheta τ ^ 4),
      ← div_pow, ← div_pow, jacobiTheta₄_div_eta_pow_four τ, jacobiTheta_div_eta_pow_four τ,
      div_neg]
  have hcub : (C ^ 3 + 16) ^ 3 = TauCeti.ModularForm.j τ * C ^ 3 := by
    simpa only [C, ← pow_mul] using
      TauCeti.ModularForm.siegelFunction_half_half_pow_twelve_add_sixteen_pow_three τ
  have hpoly : C ^ 3 * (modularLambda τ ^ 2 - modularLambda τ + 1) = C ^ 3 + 16 := by
    rw [hlam]
    field_simp [hC0]
    linear_combination A * C * hsum - hprod
  have hden : modularLambda τ ^ 2 * (1 - modularLambda τ) ^ 2 * C ^ 6 = 256 := by
    rw [h1lam, hlam]
    field_simp [hC0]
    rw [show A ^ 2 * C ^ 2 * B ^ 2 = (A * B * C) ^ 2 by ring, hprod]
    norm_num
  have hpow9 : C ^ 9 ≠ 0 := pow_ne_zero 9 hC0
  refine mul_right_cancel₀ hpow9 ?_
  calc 256 * (modularLambda τ ^ 2 - modularLambda τ + 1) ^ 3 * C ^ 9
      = 256 * (C ^ 3 * (modularLambda τ ^ 2 - modularLambda τ + 1)) ^ 3 := by ring
    _ = 256 * (C ^ 3 + 16) ^ 3 := by rw [hpoly]
    _ = TauCeti.ModularForm.j τ * C ^ 3 * 256 := by rw [hcub]; ring
    _ = TauCeti.ModularForm.j τ * C ^ 3 *
          (modularLambda τ ^ 2 * (1 - modularLambda τ) ^ 2 * C ^ 6) := by rw [hden]
    _ = TauCeti.ModularForm.j τ * modularLambda τ ^ 2 * (1 - modularLambda τ) ^ 2 * C ^ 9 := by
          ring

/-- **Theta-discriminant identity**:
$\lambda(\tau)^2 (1 - \lambda(\tau))^2 \theta(\tau)^{24} = 256\,\eta(\tau)^{24}$ on $\mathbb{H}$. -/
theorem jacobiTheta_pow_24_eq_discriminant (τ : ℍ) :
    modularLambda τ ^ 2 * (1 - modularLambda τ) ^ 2 * jacobiTheta τ ^ 24 = 256 * η τ ^ 24 := by
  have hθ0 : jacobiTheta (τ : ℂ) ≠ 0 := jacobiTheta_ne_zero_uhp τ
  have hprod := congrArg (· ^ 2) (jacobiTheta₂Null_mul_jacobiTheta_mul_jacobiTheta₄_pow_four τ)
  rw [one_sub_modularLambda_eq τ.im_pos, modularLambda_def]
  field_simp [hθ0]
  linear_combination hprod

end PaperLib.Complex

end
