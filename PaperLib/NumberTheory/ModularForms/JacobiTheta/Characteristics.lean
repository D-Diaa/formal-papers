module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Theta Functions with Half-Integer Characteristics

This module defines the four complex two-variable Jacobi/Mumford theta functions
$\vartheta_{ab}(\tau, z)$ for $(a, b) \in \{0, 1\}^2$ on the upper half-plane
$\mathrm{Im}\,\tau > 0$:
$$\vartheta_{ab}(\tau, z) = \sum_{n \in \mathbb{Z}} \exp\!\left(
  \pi i \left(n + \frac{a}{2}\right)^2 \tau
  + 2\pi i \left(n + \frac{a}{2}\right)\left(z + \frac{b}{2}\right)\right),$$
implemented via Mathlib's `jacobiTheta₂`, and develops their series expansions,
parity, holomorphy, quasi-periodicity, half-period shifts, Jacobi triple product
identities, derivative at $z = 0$, and exact zero loci.

## Main declarations

- `ModularForm.jacobiTheta00`, `ModularForm.jacobiTheta01`,
  `ModularForm.jacobiTheta10`, `ModularForm.jacobiTheta11`: the four theta functions
  with half-integer characteristics, with `_def` unfolding theorems and Mumford series
  expansions `*_eq_tsum`.
- Parity, holomorphy, and shifts: `jacobiTheta00_neg`, `jacobiTheta01_neg`,
  `jacobiTheta10_neg`, `jacobiTheta11_neg`, `jacobiTheta11_zero`,
  `differentiable_jacobiTheta00`, `differentiable_jacobiTheta01`,
  `differentiable_jacobiTheta10`, `differentiable_jacobiTheta11`,
  integer shifts (`*_add_one_right`, `*_add_int`), half-period shifts
  (`*_add_half`, `*_sub_half`), quasi-periodicity (`*_add_tau`, `*_add_int_mul_tau`),
  and half-tau shifts (`*_add_half_tau`, `*_sub_half_tau`).
- Jacobi triple product and zero loci: `jacobiTheta11_eq_exp_mul_eta_mul_qTheta`,
  `jacobiTheta00_eq_tprod`, `jacobiTheta01_eq_tprod`, `jacobiTheta10_eq_tprod`,
  `jacobiTheta11_eq_tprod`, `jacobiTheta11_eq_tprod_alt`,
  `hasDerivAt_jacobiTheta11_zero`, exact zero-locus equivalences `*_eq_zero_iff`,
  nonvanishing away from the zero lattice `*_ne_zero`, and theta-nullwerte
  nonvanishing at $z = 0$ (`*_zero_ne_zero`).
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped Real ModularForm

namespace ModularForm

/-! ### 1. Definitions and Mumford Series Expansions -/

/-- Jacobi/Mumford theta function $\vartheta_{00}(\tau, z) = \theta(z, \tau)$. -/
def jacobiTheta00 (τ z : ℂ) : ℂ := jacobiTheta₂ z τ

/-- Jacobi/Mumford theta function $\vartheta_{01}(\tau, z) = \theta(z + 1/2, \tau)$. -/
def jacobiTheta01 (τ z : ℂ) : ℂ := jacobiTheta₂ (z + 1 / 2) τ

/-- Jacobi/Mumford theta function
$\vartheta_{10}(\tau, z) = e^{\pi i \tau / 4 + \pi i z} \theta(z + \tau / 2, \tau)$. -/
def jacobiTheta10 (τ z : ℂ) : ℂ :=
  cexp (π * I * τ / 4 + π * I * z) * jacobiTheta₂ (z + τ / 2) τ

/-- Jacobi/Mumford theta function
$\vartheta_{11}(\tau, z) = e^{\pi i \tau / 4 + \pi i (z + 1/2)}
\theta(z + \tau / 2 + 1/2, \tau)$. -/
def jacobiTheta11 (τ z : ℂ) : ℂ :=
  cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * jacobiTheta₂ (z + τ / 2 + 1 / 2) τ

/-- Definitional unfolding of `ModularForm.jacobiTheta00`. -/
theorem jacobiTheta00_def (τ z : ℂ) : jacobiTheta00 τ z = jacobiTheta₂ z τ := rfl

/-- Definitional unfolding of `ModularForm.jacobiTheta01`. -/
theorem jacobiTheta01_def (τ z : ℂ) : jacobiTheta01 τ z = jacobiTheta₂ (z + 1 / 2) τ := rfl

/-- Definitional unfolding of `ModularForm.jacobiTheta10`. -/
theorem jacobiTheta10_def (τ z : ℂ) :
    jacobiTheta10 τ z = cexp (π * I * τ / 4 + π * I * z) * jacobiTheta₂ (z + τ / 2) τ := rfl

/-- Definitional unfolding of `ModularForm.jacobiTheta11`. -/
theorem jacobiTheta11_def (τ z : ℂ) :
    jacobiTheta11 τ z =
      cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * jacobiTheta₂ (z + τ / 2 + 1 / 2) τ := rfl

private lemma cexp_pi_mul_I_div_two : cexp (π * I / 2) = I := by
  rw [show (π * I / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp

private lemma cexp_neg_pi_mul_I_div_two : cexp (-π * I / 2) = -I := by
  rw [show (-π * I / 2 : ℂ) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp

private lemma cexp_neg_pi_mul_I : cexp (-π * I) = -1 := by
  rw [show (-π * I : ℂ) = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
    inv_one]

private lemma cexp_pi_mul_I_mul_int (n : ℤ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [mul_comm (π * I : ℂ) (n : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma im_ofReal_mul_pos {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((c : ℂ) * τ).im := by
  rw [im_ofReal_mul]
  exact mul_pos hc hτ

private lemma cexp_mul_jacobiTheta₂_eq_tsum (a z τ : ℂ) :
    cexp a * jacobiTheta₂ z τ =
      ∑' n : ℤ, cexp (a + 2 * π * I * n * z + π * I * n ^ 2 * τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [jacobiTheta₂_undef z hτ, mul_zero]
    symm
    apply tsum_eq_zero_of_not_summable
    intro hs
    have hs' := hs.mul_left (cexp (-a))
    have hterm :
        (fun n : ℤ ↦ cexp (-a) * cexp (a + 2 * π * I * n * z + π * I * n ^ 2 * τ)) =
          fun n ↦ jacobiTheta₂_term n z τ := by
      ext n; rw [← Complex.exp_add, jacobiTheta₂_term]; congr 1; ring
    rw [hterm, summable_jacobiTheta₂_term_iff] at hs'
    linarith
  · rw [← (hasSum_jacobiTheta₂_term z hτ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1; ring

/-- Mumford series expansion of $\vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_eq_tsum (τ z : ℂ) :
    jacobiTheta00 τ z = ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * π * I * n * z) := by
  rw [jacobiTheta00_def, ← one_mul (jacobiTheta₂ z τ), ← Complex.exp_zero,
    cexp_mul_jacobiTheta₂_eq_tsum]
  exact tsum_congr fun n ↦ congrArg cexp (by ring)

/-- Mumford series expansion of $\vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_eq_tsum (τ z : ℂ) :
    jacobiTheta01 τ z =
      ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ + 2 * π * I * n * (z + 1 / 2)) := by
  rw [jacobiTheta01_def, ← one_mul (jacobiTheta₂ _ τ), ← Complex.exp_zero,
    cexp_mul_jacobiTheta₂_eq_tsum]
  exact tsum_congr fun n ↦ congrArg cexp (by ring)

/-- Mumford series expansion of $\vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_eq_tsum (τ z : ℂ) :
    jacobiTheta10 τ z =
      ∑' n : ℤ,
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * z) := by
  rw [jacobiTheta10_def, cexp_mul_jacobiTheta₂_eq_tsum]
  exact tsum_congr fun n ↦ congrArg cexp (by ring)

/-- Mumford series expansion of $\vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_eq_tsum (τ z : ℂ) :
    jacobiTheta11 τ z =
      ∑' n : ℤ,
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
  rw [jacobiTheta11_def, cexp_mul_jacobiTheta₂_eq_tsum]
  exact tsum_congr fun n ↦ congrArg cexp (by ring)

/-! ### 2. Parity, Holomorphy, Periodicity, and Half-Period Shifts in `z` -/

/-- $\vartheta_{00}(\tau, z)$ is even in $z$. -/
@[simp]
theorem jacobiTheta00_neg (τ z : ℂ) : jacobiTheta00 τ (-z) = jacobiTheta00 τ z := by
  simp [jacobiTheta00_def]

/-- $\vartheta_{01}(\tau, z)$ is even in $z$. -/
@[simp]
theorem jacobiTheta01_neg (τ z : ℂ) : jacobiTheta01 τ (-z) = jacobiTheta01 τ z := by
  rw [jacobiTheta01_def, jacobiTheta01_def, ← jacobiTheta₂_neg_left (-z + 1 / 2) τ,
    show -(-z + 1 / 2) = z - 1 / 2 by ring, ← jacobiTheta₂_add_left (z - 1 / 2) τ,
    show z - 1 / 2 + 1 = z + 1 / 2 by ring]

/-- $\vartheta_{10}(\tau, z)$ is even in $z$. -/
@[simp]
theorem jacobiTheta10_neg (τ z : ℂ) : jacobiTheta10 τ (-z) = jacobiTheta10 τ z := by
  rw [jacobiTheta10_def, jacobiTheta10_def, ← jacobiTheta₂_neg_left (-z + τ / 2) τ,
    show -(-z + τ / 2) = z - τ / 2 by ring]
  have hshift : jacobiTheta₂ (z + τ / 2) τ =
      cexp (-2 * π * I * z) * jacobiTheta₂ (z - τ / 2) τ := by
    rw [show z + τ / 2 = (z - τ / 2) + τ by ring, jacobiTheta₂_add_left']
    congr 2; ring
  rw [hshift, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- $\vartheta_{11}(\tau, z)$ is odd in $z$. -/
@[simp]
theorem jacobiTheta11_neg (τ z : ℂ) : jacobiTheta11 τ (-z) = -jacobiTheta11 τ z := by
  rw [jacobiTheta11_def, jacobiTheta11_def, ← jacobiTheta₂_neg_left (-z + τ / 2 + 1 / 2) τ,
    show -(-z + τ / 2 + 1 / 2) = z - τ / 2 - 1 / 2 by ring]
  have hshift : jacobiTheta₂ (z + τ / 2 + 1 / 2) τ =
      -cexp (-2 * π * I * z) * jacobiTheta₂ (z - τ / 2 - 1 / 2) τ := by
    rw [show z + τ / 2 + 1 / 2 = (z - τ / 2 - 1 / 2) + τ + 1 by ring, jacobiTheta₂_add_left,
      jacobiTheta₂_add_left', show -π * I * (τ + 2 * (z - τ / 2 - 1 / 2)) =
        -2 * π * I * z + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hshift, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- $\vartheta_{11}(\tau, 0) = 0$. -/
@[simp]
theorem jacobiTheta11_zero (τ : ℂ) : jacobiTheta11 τ 0 = 0 := by
  have h := jacobiTheta11_neg τ 0
  rw [neg_zero] at h
  exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * jacobiTheta11 τ 0 = 0)).resolve_left
    two_ne_zero

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{00}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta00 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta00 τ) := fun z ↦ by
  change DifferentiableAt ℂ (fun x ↦ jacobiTheta₂ x τ) z
  exact differentiableAt_jacobiTheta₂_fst z hτ

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{01}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta01 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta01 τ) := fun z ↦
  (differentiableAt_jacobiTheta₂_fst (z + 1 / 2) hτ).comp z
    (differentiableAt_id.add (differentiableAt_const _))

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{10}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta10 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta10 τ) := fun z ↦
  ((differentiableAt_const _ |>.add (differentiableAt_id.const_mul _)).cexp).mul
    ((differentiableAt_jacobiTheta₂_fst (z + τ / 2) hτ).comp z
      (differentiableAt_id.add (differentiableAt_const _)))

/-- For fixed $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \mapsto \vartheta_{11}(\tau, z)$ is entire. -/
theorem differentiable_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiTheta11 τ) := fun z ↦
  ((differentiableAt_const _ |>.add
    ((differentiableAt_id.add (differentiableAt_const _)).const_mul _)).cexp).mul
    ((differentiableAt_jacobiTheta₂_fst (z + τ / 2 + 1 / 2) hτ).comp z
      ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _)))

/-- Periodicity in $z$: $\vartheta_{00}(\tau, z + 1) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_add_one_right (τ z : ℂ) : jacobiTheta00 τ (z + 1) = jacobiTheta00 τ z := by
  rw [jacobiTheta00_def, jacobiTheta00_def, jacobiTheta₂_add_left]

/-- Periodicity in $z$: $\vartheta_{01}(\tau, z + 1) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_add_one_right (τ z : ℂ) : jacobiTheta01 τ (z + 1) = jacobiTheta01 τ z := by
  rw [jacobiTheta01_def, jacobiTheta01_def, add_right_comm, jacobiTheta₂_add_left]

/-- Anti-periodicity in $z$: $\vartheta_{10}(\tau, z + 1) = -\vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_one_right (τ z : ℂ) : jacobiTheta10 τ (z + 1) = -jacobiTheta10 τ z := by
  rw [jacobiTheta10_def, jacobiTheta10_def, add_right_comm, jacobiTheta₂_add_left,
    show π * I * τ / 4 + π * I * (z + 1) = (π * I * τ / 4 + π * I * z) + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Anti-periodicity in $z$: $\vartheta_{11}(\tau, z + 1) = -\vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_one_right (τ z : ℂ) : jacobiTheta11 τ (z + 1) = -jacobiTheta11 τ z := by
  rw [jacobiTheta11_def, jacobiTheta11_def,
    show z + 1 + τ / 2 + 1 / 2 = (z + τ / 2 + 1 / 2) + 1 by ring, jacobiTheta₂_add_left,
    show π * I * τ / 4 + π * I * (z + 1 + 1 / 2) =
      (π * I * τ / 4 + π * I * (z + 1 / 2)) + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma theta_add_int_of_antiperiodic {f : ℂ → ℂ} (s : ℂ) (hs : s ≠ 0)
    (hstep : ∀ w, f (w + 1) = s * f w) (n : ℤ) (z : ℂ) : f (z + n) = s ^ n * f z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℂ) + 1) = (z + k) + 1 by ring, hstep, ih, zpow_add₀ hs, zpow_one]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := hstep (z + (-(k : ℂ) - 1))
    rw [show z + (-(k : ℂ) - 1) + 1 = z + (-(k : ℂ)) by ring, ih] at h
    have hpow : s ^ (-k : ℤ) = s * s ^ (-k - 1 : ℤ) := by rw [← zpow_one_add₀ hs]; congr 1; ring
    rw [hpow, mul_assoc] at h
    exact (mul_left_cancel₀ hs h).symm

/-- Integer shift in $z$: $\vartheta_{00}(\tau, z + n) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta00 τ (z + n) = jacobiTheta00 τ z := by
  simpa using theta_add_int_of_antiperiodic 1 one_ne_zero
    (fun w ↦ by simpa using jacobiTheta00_add_one_right τ w) n z

/-- Integer shift in $z$: $\vartheta_{01}(\tau, z + n) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta01 τ (z + n) = jacobiTheta01 τ z := by
  simpa using theta_add_int_of_antiperiodic 1 one_ne_zero
    (fun w ↦ by simpa using jacobiTheta01_add_one_right τ w) n z

/-- Integer shift in $z$: $\vartheta_{10}(\tau, z + n) = (-1)^n \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta10 τ (z + n) = (-1 : ℂ) ^ n * jacobiTheta10 τ z :=
  theta_add_int_of_antiperiodic (-1) (by norm_num)
    (fun w ↦ by simpa using jacobiTheta10_add_one_right τ w) n z

/-- Integer shift in $z$: $\vartheta_{11}(\tau, z + n) = (-1)^n \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_int (τ z : ℂ) (n : ℤ) :
    jacobiTheta11 τ (z + n) = (-1 : ℂ) ^ n * jacobiTheta11 τ z :=
  theta_add_int_of_antiperiodic (-1) (by norm_num)
    (fun w ↦ by simpa using jacobiTheta11_add_one_right τ w) n z

/-- Half-period shift: $\vartheta_{00}(\tau, z + 1/2) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta00_add_half (τ z : ℂ) : jacobiTheta00 τ (z + 1 / 2) = jacobiTheta01 τ z := rfl

/-- Half-period shift: $\vartheta_{01}(\tau, z + 1/2) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta01_add_half (τ z : ℂ) : jacobiTheta01 τ (z + 1 / 2) = jacobiTheta00 τ z := by
  rw [jacobiTheta01_def, jacobiTheta00_def, show z + 1 / 2 + 1 / 2 = z + 1 by ring,
    jacobiTheta₂_add_left]

/-- Half-period shift: $\vartheta_{10}(\tau, z + 1/2) = \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta10_add_half (τ z : ℂ) : jacobiTheta10 τ (z + 1 / 2) = jacobiTheta11 τ z := by
  rw [jacobiTheta10_def, jacobiTheta11_def, add_right_comm]

/-- Half-period shift: $\vartheta_{11}(\tau, z + 1/2) = -\vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta11_add_half (τ z : ℂ) : jacobiTheta11 τ (z + 1 / 2) = -jacobiTheta10 τ z := by
  rw [jacobiTheta11_def, jacobiTheta10_def,
    show z + 1 / 2 + τ / 2 + 1 / 2 = (z + τ / 2) + 1 by ring, jacobiTheta₂_add_left,
    show π * I * τ / 4 + π * I * (z + 1 / 2 + 1 / 2) =
      (π * I * τ / 4 + π * I * z) + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Half-period shift: $\vartheta_{00}(\tau, z - 1/2) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta00_sub_half (τ z : ℂ) : jacobiTheta00 τ (z - 1 / 2) = jacobiTheta01 τ z := by
  simpa using (jacobiTheta01_add_half τ (z - 1 / 2)).symm

/-- Half-period shift: $\vartheta_{01}(\tau, z - 1/2) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta01_sub_half (τ z : ℂ) : jacobiTheta01 τ (z - 1 / 2) = jacobiTheta00 τ z := by
  simpa using (jacobiTheta00_add_half τ (z - 1 / 2)).symm

/-- Half-period shift: $\vartheta_{10}(\tau, z - 1/2) = -\vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta10_sub_half (τ z : ℂ) : jacobiTheta10 τ (z - 1 / 2) = -jacobiTheta11 τ z := by
  have h := jacobiTheta11_add_half τ (z - 1 / 2)
  rw [sub_add_cancel] at h
  rw [← neg_inj, h, neg_neg]

/-- Half-period shift: $\vartheta_{11}(\tau, z - 1/2) = \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta11_sub_half (τ z : ℂ) : jacobiTheta11 τ (z - 1 / 2) = jacobiTheta10 τ z := by
  simpa using (jacobiTheta10_add_half τ (z - 1 / 2)).symm

/-- Quasi-periodicity:
$\vartheta_{00}(\tau, z + \tau) = e^{-\pi i \tau - 2\pi i z} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_add_tau (τ z : ℂ) :
    jacobiTheta00 τ (z + τ) = cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_def, jacobiTheta00_def, jacobiTheta₂_add_left']
  congr 2; ring

/-- Quasi-periodicity:
$\vartheta_{01}(\tau, z + \tau) = -e^{-\pi i \tau - 2\pi i z} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_add_tau (τ z : ℂ) :
    jacobiTheta01 τ (z + τ) = -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta01 τ z := by
  rw [jacobiTheta01_def, jacobiTheta01_def, add_right_comm, jacobiTheta₂_add_left',
    show -π * I * (τ + 2 * (z + 1 / 2)) = (-π * I * τ - 2 * π * I * z) + (-π * I) by ring,
    Complex.exp_add, cexp_neg_pi_mul_I]
  ring

/-- Quasi-periodicity:
$\vartheta_{10}(\tau, z + \tau) = e^{-\pi i \tau - 2\pi i z} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_tau (τ z : ℂ) :
    jacobiTheta10 τ (z + τ) = cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta10 τ z := by
  rw [jacobiTheta10_def, jacobiTheta10_def, add_right_comm, jacobiTheta₂_add_left',
    ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 2; rw [← Complex.exp_add]; congr 1; ring

/-- Quasi-periodicity:
$\vartheta_{11}(\tau, z + \tau) = -e^{-\pi i \tau - 2\pi i z} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_tau (τ z : ℂ) :
    jacobiTheta11 τ (z + τ) = -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta11 τ z := by
  rw [jacobiTheta11_def, jacobiTheta11_def,
    show z + τ + τ / 2 + 1 / 2 = (z + τ / 2 + 1 / 2) + τ by ring, jacobiTheta₂_add_left',
    ← mul_assoc, ← Complex.exp_add,
    show (π * I * τ / 4 + π * I * (z + τ + 1 / 2)) + -π * I * (τ + 2 * (z + τ / 2 + 1 / 2)) =
      (-π * I) + (-π * I * τ - 2 * π * I * z) + (π * I * τ / 4 + π * I * (z + 1 / 2)) by ring,
    Complex.exp_add, Complex.exp_add, cexp_neg_pi_mul_I]
  ring

private lemma theta_add_int_mul_tau {f : ℂ → ℂ} (τ s : ℂ) (hs : s ≠ 0)
    (hstep : ∀ w, f (w + τ) = s * cexp (-π * I * τ - 2 * π * I * w) * f w)
    (n : ℤ) (z : ℂ) :
    f (z + n * τ) = s ^ n * cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * f z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℂ) + 1) * τ = (z + k * τ) + τ by ring, hstep, ih, zpow_add₀ hs, zpow_one]
    have he :
        cexp (-π * I * τ - 2 * π * I * (z + k * τ)) *
            cexp (-π * I * (k : ℂ) ^ 2 * τ - 2 * π * I * k * z) =
          cexp (-π * I * ((k : ℂ) + 1) ^ 2 * τ - 2 * π * I * ((k : ℂ) + 1) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      _ = (s ^ (k : ℤ) * s) * (cexp (-π * I * τ - 2 * π * I * (z + k * τ)) *
            cexp (-π * I * (k : ℂ) ^ 2 * τ - 2 * π * I * k * z)) * f z := by ring
      _ = s ^ (k : ℤ) * s *
            cexp (-π * I * ((k : ℂ) + 1) ^ 2 * τ - 2 * π * I * ((k : ℂ) + 1) * z) * f z := by
          rw [he]
  | pred k ih =>
    push_cast at ih ⊢
    have h := hstep (z + (-(k : ℂ) - 1) * τ)
    rw [show z + (-(k : ℂ) - 1) * τ + τ = z + (-(k : ℂ)) * τ by ring, ih] at h
    have hs' : s ^ (-k : ℤ) = s * s ^ (-k - 1 : ℤ) := by rw [← zpow_one_add₀ hs]; congr 1; ring
    have he :
        cexp (-π * I * (-(k : ℂ)) ^ 2 * τ - 2 * π * I * (-(k : ℂ)) * z) =
          cexp (-π * I * τ - 2 * π * I * (z + (-(k : ℂ) - 1) * τ)) *
            cexp (-π * I * (-(k : ℂ) - 1) ^ 2 * τ - 2 * π * I * (-(k : ℂ) - 1) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hs', he] at h
    have hne : s * cexp (-π * I * τ - 2 * π * I * (z + (-(k : ℂ) - 1) * τ)) ≠ 0 :=
      mul_ne_zero hs (Complex.exp_ne_zero _)
    refine (mul_left_cancel₀ hne ?_).symm
    calc
      _ = (s * s ^ (-k - 1 : ℤ)) *
            (cexp (-π * I * τ - 2 * π * I * (z + (-(k : ℂ) - 1) * τ)) *
              cexp (-π * I * (-(k : ℂ) - 1) ^ 2 * τ - 2 * π * I * (-(k : ℂ) - 1) * z)) *
            f z := by ring
      _ = _ := h

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{00}$. -/
theorem jacobiTheta00_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta00 τ (z + n * τ) =
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta00 τ z := by
  simpa using theta_add_int_mul_tau τ 1 one_ne_zero
    (fun w ↦ by simpa using jacobiTheta00_add_tau τ w) n z

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{01}$. -/
theorem jacobiTheta01_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta01 τ (z + n * τ) = (-1 : ℂ) ^ n *
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta01 τ z :=
  theta_add_int_mul_tau τ (-1) (by norm_num) (fun w ↦ by simpa using jacobiTheta01_add_tau τ w) n z

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{10}$. -/
theorem jacobiTheta10_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta10 τ (z + n * τ) =
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta10 τ z := by
  simpa using theta_add_int_mul_tau τ 1 one_ne_zero
    (fun w ↦ by simpa using jacobiTheta10_add_tau τ w) n z

/-- Quasi-periodicity under $z \mapsto z + n \tau$ for $\vartheta_{11}$. -/
theorem jacobiTheta11_add_int_mul_tau (τ z : ℂ) (n : ℤ) :
    jacobiTheta11 τ (z + n * τ) = (-1 : ℂ) ^ n *
      cexp (-π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * n * z) * jacobiTheta11 τ z :=
  theta_add_int_mul_tau τ (-1) (by norm_num) (fun w ↦ by simpa using jacobiTheta11_add_tau τ w) n z

/-- Half-tau shift:
$\vartheta_{00}(\tau, z + \tau/2) = e^{-\pi i \tau / 4 - \pi i z} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta00_add_half_tau (τ z : ℂ) :
    jacobiTheta00 τ (z + τ / 2) = cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta10 τ z := by
  rw [jacobiTheta00_def, jacobiTheta10_def, ← mul_assoc, ← Complex.exp_add,
    show (-π * I * τ / 4 - π * I * z) + (π * I * τ / 4 + π * I * z) = 0 by ring,
    Complex.exp_zero, one_mul]

/-- Half-tau shift:
$\vartheta_{01}(\tau, z + \tau/2) = -i e^{-\pi i \tau / 4 - \pi i z} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta01_add_half_tau (τ z : ℂ) :
    jacobiTheta01 τ (z + τ / 2) =
      -I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta11 τ z := by
  rw [jacobiTheta01_def, jacobiTheta11_def, add_right_comm]
  have hexp :
      -I * cexp (-π * I * τ / 4 - π * I * z) * cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) =
        1 := by
    calc
      _ = -I * (cexp (-π * I * τ / 4 - π * I * z) *
            cexp (π * I * τ / 4 + π * I * (z + 1 / 2))) := by ring
      _ = -I * cexp (π * I / 2) := by rw [← Complex.exp_add]; congr 2; ring
      _ = -I * I := by rw [cexp_pi_mul_I_div_two]
      _ = 1 := by linear_combination -I_sq
  linear_combination -jacobiTheta₂ (z + 1 / 2 + τ / 2) τ * hexp

/-- Half-tau shift:
$\vartheta_{10}(\tau, z + \tau/2) = e^{-\pi i \tau / 4 - \pi i z} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta10_add_half_tau (τ z : ℂ) :
    jacobiTheta10 τ (z + τ / 2) = cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta00 τ z := by
  rw [jacobiTheta10_def, jacobiTheta00_def, show z + τ / 2 + τ / 2 = z + τ by ring,
    jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Half-tau shift:
$\vartheta_{11}(\tau, z + \tau/2) = -i e^{-\pi i \tau / 4 - \pi i z} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta11_add_half_tau (τ z : ℂ) :
    jacobiTheta11 τ (z + τ / 2) =
      -I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta01 τ z := by
  rw [jacobiTheta11_def, jacobiTheta01_def,
    show z + τ / 2 + τ / 2 + 1 / 2 = (z + 1 / 2) + τ by ring, jacobiTheta₂_add_left',
    ← mul_assoc, ← Complex.exp_add,
    show π * I * τ / 4 + π * I * (z + τ / 2 + 1 / 2) + -π * I * (τ + 2 * (z + 1 / 2)) =
      (-π * I / 2) + (-π * I * τ / 4 - π * I * z) by ring,
    Complex.exp_add, cexp_neg_pi_mul_I_div_two]

/-- Negative half-tau shift:
$\vartheta_{00}(\tau, z - \tau/2) = e^{-\pi i \tau / 4 + \pi i z} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta00_sub_half_tau (τ z : ℂ) :
    jacobiTheta00 τ (z - τ / 2) = cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta10 τ z := by
  have h := jacobiTheta00_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta00_neg, jacobiTheta10_neg] at h
  convert h using 3; ring

/-- Negative half-tau shift:
$\vartheta_{01}(\tau, z - \tau/2) = i e^{-\pi i \tau / 4 + \pi i z} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta01_sub_half_tau (τ z : ℂ) :
    jacobiTheta01 τ (z - τ / 2) =
      I * cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta11 τ z := by
  have h := jacobiTheta01_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta01_neg, jacobiTheta11_neg] at h
  rw [h, show -π * I * τ / 4 - π * I * -z = -π * I * τ / 4 + π * I * z by ring]; ring

/-- Negative half-tau shift:
$\vartheta_{10}(\tau, z - \tau/2) = e^{-\pi i \tau / 4 + \pi i z} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta10_sub_half_tau (τ z : ℂ) :
    jacobiTheta10 τ (z - τ / 2) = cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta00 τ z := by
  have h := jacobiTheta10_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta10_neg, jacobiTheta00_neg] at h
  convert h using 3; ring

/-- Negative half-tau shift:
$\vartheta_{11}(\tau, z - \tau/2) = i e^{-\pi i \tau / 4 + \pi i z} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta11_sub_half_tau (τ z : ℂ) :
    jacobiTheta11 τ (z - τ / 2) =
      I * cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta01 τ z := by
  have h := jacobiTheta11_add_half_tau τ (-z)
  rw [show -z + τ / 2 = -(z - τ / 2) by ring, jacobiTheta11_neg, jacobiTheta01_neg] at h
  rw [show jacobiTheta11 τ (z - τ / 2) = -(-jacobiTheta11 τ (z - τ / 2)) by ring, h,
    show -π * I * τ / 4 - π * I * -z = -π * I * τ / 4 + π * I * z by ring]; ring

/-! ### 3. Jacobi Triple Product, Derivative at Zero, and Zero Loci -/

private lemma multipliable_one_sub_pow_one {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
  simpa using TauCeti.multipliable_one_sub_pow_mul hq 1

private lemma multipliable_one_add_odd_sq {q s : ℂ} (hq : ‖q‖ < 1) (hq_sq : q = s ^ 2)
    (hs0 : s ≠ 0) (w : ℂ) : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * w := by
  refine (TauCeti.multipliable_one_sub_pow_mul hq (-s⁻¹ * w)).congr fun n ↦ ?_
  rw [hq_sq, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
  field_simp [hs0]; ring

private lemma qTheta_neg_mul_eq_tprod {q s w : ℂ} (hq : ‖q‖ < 1) (hq_sq : q = s ^ 2)
    (hs0 : s ≠ 0) :
    TauCeti.qTheta q (-(s * w)) =
      (∏' n : ℕ, (1 + s ^ (2 * n + 1) * w)) *
        (∏' n : ℕ, (1 + s ^ (2 * n + 1) * w⁻¹)) := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * (n + 1) + 1) * w := by
    refine (TauCeti.multipliable_one_sub_pow_mul hq (-(s * w))).congr fun n ↦ ?_
    rw [hq_sq, ← pow_mul]; ring
  have h1 :
      (1 - -(s * w)) * ∏' n : ℕ, (1 - q ^ (n + 1) * -(s * w)) =
        ∏' n : ℕ, (1 + s ^ (2 * n + 1) * w) := by
    symm
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * w) hm1]
    refine (congrArg₂ (· * ·) (by ring) (tprod_congr fun n ↦ ?_)).symm
    rw [hq_sq, ← pow_mul]; ring
  have h2 :
      ∏' n : ℕ, (1 - q ^ (n + 1) * (-(s * w))⁻¹) =
        ∏' n : ℕ, (1 + s ^ (2 * n + 1) * w⁻¹) := by
    refine tprod_congr fun n ↦ ?_
    rw [hq_sq, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [hs0]; ring
  rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq, ← mul_assoc, h1, h2]

private noncomputable def tripleProd11 (τ z : ℂ) : ℂ :=
  -I * cexp (π * I * τ / 6 - π * I * z) * η τ *
    TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))

private noncomputable def tripleProd00 (τ z : ℂ) : ℂ :=
  (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
    (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z))) *
    (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹))

private lemma jacobiTheta11_eq_neg_I_mul_exp_mul_jacobiTheta₂ (τ z : ℂ) :
    jacobiTheta11 τ z =
      -I * cexp (π * I * τ / 4 - π * I * z) * jacobiTheta₂ (z - (1 + τ) / 2) τ := by
  have hper : jacobiTheta₂ (z + τ / 2 + 1 / 2) τ =
      -cexp (-2 * π * I * z) * jacobiTheta₂ (z - (1 + τ) / 2) τ := by
    rw [show z + τ / 2 + 1 / 2 = (z - (1 + τ) / 2) + τ + 1 by ring, jacobiTheta₂_add_left,
      jacobiTheta₂_add_left', show -π * I * (τ + 2 * (z - (1 + τ) / 2)) =
        π * I + (-2 * π * I * z) by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hexp : cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * (-cexp (-2 * π * I * z)) =
      -I * cexp (π * I * τ / 4 - π * I * z) := by
    calc
      _ = -(cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * cexp (-2 * π * I * z)) := by ring
      _ = -cexp ((π * I / 2) + (π * I * τ / 4 - π * I * z)) := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = -I * cexp (π * I * τ / 4 - π * I * z) := by
          rw [Complex.exp_add, cexp_pi_mul_I_div_two]; ring
  rw [jacobiTheta11_def, hper, ← mul_assoc, hexp]

private lemma tripleProd00_eq_shifted_tripleProd11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    tripleProd00 τ z =
      cexp (π * I * τ / 4 + π * I * z) * tripleProd11 τ (z + τ / 2 - 1 / 2) := by
  have hs0 : cexp (π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hq : cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 :=
    TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have harg_q :
      cexp (2 * π * I * (z + τ / 2 - 1 / 2)) = -(cexp (π * I * τ) * cexp (2 * π * I * z)) := by
    rw [show 2 * π * I * (z + τ / 2 - 1 / 2) = (-π * I) + (π * I * τ + 2 * π * I * z) by ring,
      Complex.exp_add, cexp_neg_pi_mul_I, Complex.exp_add]; ring
  have hpref :
      cexp (π * I * τ / 4 + π * I * z) *
          (-I * cexp (π * I * τ / 6 - π * I * (z + τ / 2 - 1 / 2)) * η τ) =
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
    have hexp :
        cexp (π * I * τ / 4 + π * I * z) *
            cexp (π * I * τ / 6 - π * I * (z + τ / 2 - 1 / 2)) * cexp (2 * π * I * τ / 24) = I := by
      rw [← Complex.exp_add, ← Complex.exp_add, show π * I * τ / 4 + π * I * z +
          (π * I * τ / 6 - π * I * (z + τ / 2 - 1 / 2)) + 2 * π * I * τ / 24 =
          π * I / 2 by ring, cexp_pi_mul_I_div_two]
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
    calc
      _ = (-I * (cexp (π * I * τ / 4 + π * I * z) *
            cexp (π * I * τ / 6 - π * I * (z + τ / 2 - 1 / 2)) * cexp (2 * π * I * τ / 24))) *
            ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by ring
      _ = _ := by rw [hexp, show (-I * I : ℂ) = 1 by linear_combination -I_sq, one_mul]
  rw [tripleProd11, ← mul_assoc, hpref, harg_q, qTheta_neg_mul_eq_tprod hq_norm hq hs0,
    ← mul_assoc, tripleProd00]

private lemma exists_tripleRatio_eq {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ z, jacobiTheta11 τ z = c * tripleProd11 τ z) ∧
      (∀ z, jacobiTheta00 τ z = c * tripleProd00 τ z) := by
  obtain ⟨c₀, hc₀, hprop⟩ := exists_jacobiTheta₂_eq_mul_qTheta hτ
  have heta : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  set c : ℂ := c₀ * cexp (π * I * τ / 12) * (η τ)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hc₀ (Complex.exp_ne_zero _)) (inv_ne_zero heta)
  have h11 : ∀ z : ℂ, jacobiTheta11 τ z = c * tripleProd11 τ z := fun z ↦ by
    have h1 : cexp (π * I * τ / 4 - π * I * z) =
        cexp (π * I * τ / 12) * cexp (π * I * τ / 6 - π * I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [c]
    rw [jacobiTheta11_eq_neg_I_mul_exp_mul_jacobiTheta₂, hprop z, tripleProd11, h1]
    field_simp [heta]
  have h00 : ∀ z : ℂ, jacobiTheta00 τ z = c * tripleProd00 τ z := fun z ↦ by
    rw [tripleProd00_eq_shifted_tripleProd11 hτ, mul_left_comm, ← h11, jacobiTheta11_sub_half,
      jacobiTheta10_add_half_tau, ← mul_assoc, ← Complex.exp_add,
      show (π * I * τ / 4 + π * I * z) + (-π * I * τ / 4 - π * I * z) = 0 by ring,
      Complex.exp_zero, one_mul]
  exact ⟨c, hc, h11, h00⟩

private lemma jacobiTheta00_quarter {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta00 τ (1 / 4) = jacobiTheta01 (4 * τ) 0 := by
  have hsum : Summable (jacobiTheta₂_term · (1 / 4) τ) :=
    (summable_jacobiTheta₂_term_iff _ _).2 hτ
  have h4τ : 0 < (4 * τ).im := im_ofReal_mul_pos (by norm_num) hτ
  rw [jacobiTheta00_def, jacobiTheta₂, TauCeti.tsum_int_eq_sum_fin_tsum hsum 2, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  have heven : (∑' q : ℤ, jacobiTheta₂_term (q * 2) (1 / 4) τ) = jacobiTheta01 (4 * τ) 0 := by
    rw [jacobiTheta01_def, zero_add, ← (hasSum_jacobiTheta₂_term (1 / 2) h4τ).tsum_eq]
    exact tsum_congr fun q ↦ by simp only [jacobiTheta₂_term]; congr 1; push_cast; ring
  have hodd : (∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) (1 / 4) τ) = 0 := by
    let swap : ℤ ≃ ℤ := ⟨fun q ↦ -q - 1, fun q ↦ -q - 1, fun _ ↦ by ring, fun _ ↦ by ring⟩
    have hneg :
        (∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) (1 / 4) τ) =
          -(∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) (1 / 4) τ) := by
      conv_lhs => rw [← swap.tsum_eq]
      rw [← tsum_neg]
      refine tsum_congr fun q ↦ ?_
      simp only [swap, Equiv.coe_fn_mk, jacobiTheta₂_term]
      have harg :
          2 * π * I * (((-q - 1) * 2 + 1 : ℤ) : ℂ) * (1 / 4) +
              π * I * (((-q - 1) * 2 + 1 : ℤ) : ℂ) ^ 2 * τ =
            (2 * π * I * ((q * 2 + 1 : ℤ) : ℂ) * (1 / 4) +
              π * I * ((q * 2 + 1 : ℤ) : ℂ) ^ 2 * τ) +
              π * I * ((-(2 * q + 1) : ℤ) : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_add, cexp_pi_mul_I_mul_int (-(2 * q + 1)),
        show (-(2 * q + 1) : ℤ) = (-2 : ℤ) * q + (-1 : ℤ) by ring,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
        show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_neg_one]
      ring
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) (1 / 4) τ) = 0)).resolve_left two_ne_zero
  rw [heven, hodd, add_zero]

private lemma tripleProd00_quarter_eq {τ : ℂ} (hτ : 0 < τ.im) :
    tripleProd00 τ (1 / 4) = tripleProd00 (4 * τ) (1 / 2) ∧
      tripleProd00 (4 * τ) (1 / 2) ≠ 0 := by
  set s : ℂ := cexp (π * I * τ)
  set q : ℂ := cexp (2 * π * I * τ)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hq : q = s ^ 2 := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ
  have hq_norm : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq2_norm : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm two_ne_zero
  have h4q : cexp (2 * π * I * (4 * τ)) = q ^ 4 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h4s : cexp (π * I * (4 * τ)) = q ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h14 : cexp (2 * π * I * (1 / 4 : ℂ)) = I := by
    rw [show 2 * π * I * (1 / 4 : ℂ) = π * I / 2 by ring, cexp_pi_mul_I_div_two]
  have h12 : cexp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have hpair :
      (∏' n : ℕ, (1 + s ^ (2 * n + 1) * I)) * (∏' n : ℕ, (1 + s ^ (2 * n + 1) * I⁻¹)) =
        ∏' n : ℕ, (1 + q ^ (2 * n + 1)) := by
    rw [← (multipliable_one_add_odd_sq hq_norm hq hs0 I).tprod_mul
      (multipliable_one_add_odd_sq hq_norm hq hs0 I⁻¹)]
    refine tprod_congr fun n ↦ ?_
    rw [inv_I, hq, ← pow_mul, show s ^ (2 * (2 * n + 1)) = (s ^ (2 * n + 1)) ^ 2 by ring]
    linear_combination -s ^ (2 * n + 1) * I_sq * s ^ (2 * n + 1)
  have hlhs :
      tripleProd00 τ (1 / 4) =
        (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) ^ 2 := by
    rw [tripleProd00, mul_assoc, h14]
    change (∏' n : ℕ, (1 - q ^ (n + 1))) *
        ((∏' n : ℕ, (1 + s ^ (2 * n + 1) * I)) * (∏' n : ℕ, (1 + s ^ (2 * n + 1) * I⁻¹))) = _
    rw [hpair, TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq_norm,
      mul_right_comm _ (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))),
      TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq_norm,
      TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq2_norm]
    simp_rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num]; ring
  have hrhs :
      tripleProd00 (4 * τ) (1 / 2) =
        (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) ^ 2 := by
    rw [tripleProd00, h4q, h4s, h12, inv_neg, inv_one]
    simp_rw [show ∀ n : ℕ, 1 + (q ^ 2) ^ (2 * n + 1) * (-1) = 1 - (q ^ 2) ^ (2 * n + 1) from
      fun _ ↦ by ring, sq]; ring
  have hne :
      (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) ^ 2 ≠ 0 :=
    mul_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm (by norm_num)))
      (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_odd_ne_zero hq2_norm))
  exact ⟨hlhs.trans hrhs.symm, hrhs ▸ hne⟩

private lemma tripleRatio_eq_one {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ c : ℂ, (∀ z, jacobiTheta00 τ z = c * tripleProd00 τ z) → c = 1 := by
  have hconst_four :
      ∀ {σ : ℂ} (hσ : 0 < σ.im) (c₁ c₂ : ℂ),
        (∀ z, jacobiTheta00 σ z = c₁ * tripleProd00 σ z) →
        (∀ z, jacobiTheta00 (4 * σ) z = c₂ * tripleProd00 (4 * σ) z) → c₁ = c₂ := by
    intro σ hσ c₁ c₂ hc₁ hc₂
    obtain ⟨heq, hne⟩ := tripleProd00_quarter_eq hσ
    have h1 := hc₁ (1 / 4)
    rw [jacobiTheta00_quarter hσ, ← jacobiTheta00_add_half, zero_add, hc₂ (1 / 2), ← heq] at h1
    rw [heq] at h1; exact mul_right_cancel₀ hne h1.symm
  let R : ℂ → ℂ := fun σ ↦ if hσ : 0 < σ.im then (exists_tripleRatio_eq hσ).choose else 0
  have hR_spec : ∀ {σ : ℂ} (hσ : 0 < σ.im),
      ∀ z, jacobiTheta00 σ z = R σ * tripleProd00 σ z := fun hσ ↦ by
    simpa [R, hσ] using (exists_tripleRatio_eq hσ).choose_spec.2.2
  have h4im : ∀ k : ℕ, 0 < ((4 : ℂ) ^ k * τ).im := fun k ↦ by
    rw [show (4 : ℂ) ^ k = (((4 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl]
    exact im_ofReal_mul_pos (by positivity) hτ
  have hR_pow : ∀ k : ℕ, R ((4 : ℂ) ^ k * τ) = R τ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h4 : (4 : ℂ) ^ (k + 1) * τ = 4 * ((4 : ℂ) ^ k * τ) := by ring
      rw [h4, ← ih]
      exact (hconst_four (h4im k) _ _ (hR_spec (h4im k))
        (hR_spec (by rw [← h4]; exact h4im (k + 1)))).symm
  have hR_eq : ∀ c, (∀ z, jacobiTheta00 τ z = c * tripleProd00 τ z) → c = R τ := fun c hc ↦ by
    have h4 : 0 < (4 * τ).im := im_ofReal_mul_pos (by norm_num) hτ
    exact (hconst_four hτ c (R (4 * τ)) hc (hR_spec h4)).trans
      (hconst_four hτ (R τ) (R (4 * τ)) (hR_spec hτ) (hR_spec h4)).symm
  have him_tend : Tendsto (fun k : ℕ ↦ ((4 : ℂ) ^ k * τ).im) atTop atTop := by
    refine ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).atTop_mul_const
      hτ).congr fun k ↦ ?_
    rw [show (4 : ℂ) ^ k = (((4 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul]
  have htheta_tend : Tendsto (fun k : ℕ ↦ jacobiTheta00 ((4 : ℂ) ^ k * τ) 0) atTop (𝓝 1) :=
    (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp (tendsto_comap_iff.mpr him_tend)).congr
      fun k ↦ by simp only [Function.comp_apply, jacobiTheta_eq_jacobiTheta₂, jacobiTheta00_def]
  have hs_tend : Tendsto (fun k : ℕ ↦ cexp (π * I * ((4 : ℂ) ^ k * τ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Complex.norm_exp, show ∀ k : ℕ, (π * I * ((4 : ℂ) ^ k * τ)).re =
      -π * ((4 : ℂ) ^ k * τ).im from fun k ↦ by simp [mul_re]]
    exact Real.tendsto_exp_atBot.comp (him_tend.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have hq_tend : Tendsto (fun k : ℕ ↦ cexp (2 * π * I * ((4 : ℂ) ^ k * τ))) atTop (𝓝 0) := by
    simpa only [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq, zero_pow two_ne_zero] using
      hs_tend.pow 2
  have hprod_tend : Tendsto (fun k : ℕ ↦ tripleProd00 ((4 : ℂ) ^ k * τ) 0) atTop (𝓝 1) := by
    have hp1 : Tendsto (fun k : ℕ ↦
        ∏' n : ℕ, (1 - cexp (2 * π * I * ((4 : ℂ) ^ k * τ)) ^ (n + 1))) atTop (𝓝 1) := by
      simpa using TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq_tend
        (by simpa using hq_tend)
    have hp2 : Tendsto (fun k : ℕ ↦
        ∏' n : ℕ, (1 + cexp (π * I * ((4 : ℂ) ^ k * τ)) ^ (2 * n + 1))) atTop (𝓝 1) := by
      have hcomp := (TauCeti.hasDerivAt_tprod_one_sub_pow_odd (𝕜 := ℂ)).continuousAt.tendsto.comp
        (by simpa using hs_tend.neg :
          Tendsto (fun k : ℕ ↦ -cexp (π * I * ((4 : ℂ) ^ k * τ))) atTop (𝓝 0))
      simp only [Function.comp_def, zero_pow (Nat.succ_ne_zero _), sub_zero, tprod_one] at hcomp
      exact hcomp.congr fun k ↦ tprod_congr fun n ↦ TauCeti.one_sub_neg_pow_odd _ n
    simp_rw [show ∀ k : ℕ, tripleProd00 ((4 : ℂ) ^ k * τ) 0 =
        (∏' n : ℕ, (1 - cexp (2 * π * I * ((4 : ℂ) ^ k * τ)) ^ (n + 1))) *
          (∏' n : ℕ, (1 + cexp (π * I * ((4 : ℂ) ^ k * τ)) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 + cexp (π * I * ((4 : ℂ) ^ k * τ)) ^ (2 * n + 1))) from
      fun k ↦ by simp [tripleProd00]]
    simpa only [mul_one] using (hp1.mul hp2).mul hp2
  have hR_tend := tendsto_const_nhds (x := R τ) |>.mul hprod_tend
  simp_rw [show ∀ k : ℕ, R τ * tripleProd00 ((4 : ℂ) ^ k * τ) 0 =
      jacobiTheta00 ((4 : ℂ) ^ k * τ) 0 from fun k ↦ by rw [← hR_pow k, ← hR_spec (h4im k) 0]]
    at hR_tend
  have hR1 : R τ = 1 := by simpa only [mul_one] using tendsto_nhds_unique hR_tend htheta_tend
  exact fun c hc ↦ (hR_eq c hc).trans hR1

/-- **Jacobi triple product formula for $\vartheta_{11}$** in terms of Dedekind's $\eta$ and
`TauCeti.qTheta`. -/
theorem jacobiTheta11_eq_exp_mul_eta_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z =
      -I * cexp (π * I * τ / 6 - π * I * z) * η τ *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  obtain ⟨c, _, h11, h00⟩ := exists_tripleRatio_eq hτ
  have hc1 : c = 1 := tripleRatio_eq_one hτ c h00
  simpa [hc1, tripleProd11] using h11 z

/-- **Jacobi triple product formula for $\vartheta_{00}$**. -/
theorem jacobiTheta00_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z =
      ∏' n : ℕ,
        (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
          (1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z)) *
          (1 + cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  obtain ⟨c, _, _, h00⟩ := exists_tripleRatio_eq hτ
  have htp := h00 z
  rw [tripleRatio_eq_one hτ c h00, one_mul, tripleProd00] at htp
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ
  have hs0 : cexp (π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hm0 := multipliable_one_sub_pow_one hq_norm
  have hm1 := multipliable_one_add_odd_sq hq_norm hq hs0 (cexp (2 * π * I * z))
  have hm2 := multipliable_one_add_odd_sq hq_norm hq hs0 (cexp (2 * π * I * z))⁻¹
  rw [htp, ← hm0.tprod_mul hm1, ← (hm0.mul hm1).tprod_mul hm2]

/-- **Jacobi triple product formula for $\vartheta_{01}$**. -/
theorem jacobiTheta01_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 τ z =
      ∏' n : ℕ,
        (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
          (1 - cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z)) *
          (1 - cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  rw [← jacobiTheta00_add_half, jacobiTheta00_eq_tprod hτ]
  have harg : cexp (2 * π * I * (z + 1 / 2)) = -cexp (2 * π * I * z) := by
    rw [show 2 * π * I * (z + 1 / 2) = 2 * π * I * z + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one]
  refine tprod_congr fun n ↦ ?_
  rw [harg, inv_neg]; ring

/-- **Jacobi triple product formula for $\vartheta_{11}$** as a single infinite product. -/
theorem jacobiTheta11_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z =
      -I * cexp (π * I * τ / 4 - π * I * z) * (1 - cexp (2 * π * I * z)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
            (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hm0 := multipliable_one_sub_pow_one hq_norm
  have hm12 := TauCeti.multipliable_qTheta hq_norm (cexp (2 * π * I * z))
  rw [jacobiTheta11_eq_exp_mul_eta_mul_qTheta hτ, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    TauCeti.qTheta_def]
  have hexp :
      -I * cexp (π * I * τ / 6 - π * I * z) * cexp (2 * π * I * τ / 24) =
        -I * cexp (π * I * τ / 4 - π * I * z) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  calc
    _ = (-I * cexp (π * I * τ / 6 - π * I * z) * cexp (2 * π * I * τ / 24)) *
          (1 - cexp (2 * π * I * z)) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
            ∏' n : ℕ,
              (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
                (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹)) := by ring
    _ = _ := by
        rw [hexp, ← hm0.tprod_mul hm12]
        congr 1; exact tprod_congr fun n ↦ by ring

/-- **Jacobi triple product formula for $\vartheta_{10}$** as a single infinite product. -/
theorem jacobiTheta10_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z =
      cexp (π * I * τ / 4 - π * I * z) * (1 + cexp (2 * π * I * z)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 + cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
            (1 + cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  rw [← jacobiTheta11_sub_half, jacobiTheta11_eq_tprod hτ]
  have h1 :
      -I * cexp (π * I * τ / 4 - π * I * (z - 1 / 2)) = cexp (π * I * τ / 4 - π * I * z) := by
    rw [show π * I * τ / 4 - π * I * (z - 1 / 2) =
        (π * I * τ / 4 - π * I * z) + π * I / 2 by ring,
      Complex.exp_add, cexp_pi_mul_I_div_two]
    calc
      _ = (-I * I) * cexp (π * I * τ / 4 - π * I * z) := by ring
      _ = _ := by linear_combination -cexp (π * I * τ / 4 - π * I * z) * I_sq
  have h2 : cexp (2 * π * I * (z - 1 / 2)) = -cexp (2 * π * I * z) := by
    rw [show 2 * π * I * (z - 1 / 2) = 2 * π * I * z + (-π * I) by ring,
      Complex.exp_add, cexp_neg_pi_mul_I]; ring
  rw [h1, h2]
  congr 1
  · ring
  · exact tprod_congr fun n ↦ by rw [inv_neg]; ring

/-- **Trigonometric Jacobi triple product formula for $\vartheta_{11}$**. -/
theorem jacobiTheta11_eq_tprod_alt {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z =
      -2 * Complex.sin (π * z) * cexp (π * I * τ / 4) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 - 2 * cexp (2 * π * I * τ) ^ (n + 1) * Complex.cos (2 * π * z) +
              cexp (2 * π * I * τ) ^ (2 * (n + 1))) := by
  rw [jacobiTheta11_eq_tprod hτ]
  have hsin_def (u : ℂ) : Complex.sin u = (cexp (-u * I) - cexp (u * I)) * I / 2 := rfl
  have hcos_def (u : ℂ) : Complex.cos u = (cexp (u * I) + cexp (-u * I)) / 2 := rfl
  have hsin :
      -I * cexp (π * I * τ / 4 - π * I * z) * (1 - cexp (2 * π * I * z)) =
        -2 * Complex.sin (π * z) * cexp (π * I * τ / 4) := by
    rw [hsin_def, sub_eq_add_neg, Complex.exp_add,
      show -(π * z) * I = -(π * I * z) by ring, show (π * z) * I = π * I * z by ring,
      Complex.exp_neg, show cexp (2 * π * I * z) = cexp (π * I * z) ^ 2 by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    field_simp [Complex.exp_ne_zero (π * I * z)]
  have hcos :
      (∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
            (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹)) =
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
            (1 - 2 * cexp (2 * π * I * τ) ^ (n + 1) * Complex.cos (2 * π * z) +
              cexp (2 * π * I * τ) ^ (2 * (n + 1))) := by
    refine tprod_congr fun n ↦ ?_
    rw [hcos_def, show (2 * π * z) * I = 2 * π * I * z by ring,
      show -(2 * π * z) * I = -(2 * π * I * z) by ring, Complex.exp_neg,
      show 2 * (n + 1) = (n + 1) + (n + 1) by ring, pow_add]
    field_simp [Complex.exp_ne_zero (2 * π * I * z)]; ring
  rw [hsin, hcos]

/-- Derivative of $z \mapsto \vartheta_{11}(\tau, z)$ at $z = 0$:
$\vartheta_{11}'(\tau, 0) = -2\pi \eta(\tau)^3$. -/
theorem hasDerivAt_jacobiTheta11_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta11 τ) (-2 * π * η τ ^ 3) 0 := by
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hlin : HasDerivAt (fun z : ℂ ↦ π * I * τ / 6 - π * I * z) (-π * I) 0 := by
    simpa only [mul_one, id_eq, neg_mul] using
      ((hasDerivAt_id (0 : ℂ)).const_mul (π * I)).const_sub (π * I * τ / 6)
  have h1 : HasDerivAt (fun z : ℂ ↦ -I * cexp (π * I * τ / 6 - π * I * z) * η τ)
      (-I * (cexp (π * I * τ / 6 - π * I * 0) * (-π * I)) * η τ) 0 :=
    ((hlin.cexp).const_mul (-I)).mul_const (η τ)
  have hmul := (h1.mul (TauCeti.hasDerivAt_qTheta_exp_zero hq_norm)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ jacobiTheta11_eq_exp_mul_eta_mul_qTheta hτ z)
  refine hmul.congr_deriv ?_
  simp only [mul_zero, Complex.exp_zero, TauCeti.qTheta_one, mul_zero, zero_add, sub_zero]
  have heta :
      ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) = cexp (-(2 * π * I * τ / 24)) * η τ := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  rw [heta, mul_pow, ← Complex.exp_nat_mul]
  have hexp : cexp (π * I * τ / 6) * cexp (((2 : ℕ) : ℂ) * -(2 * π * I * τ / 24)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have hI : (-I * η τ) * (-(2 * π * I) * η τ ^ 2) = -2 * π * η τ ^ 3 := by
    linear_combination 2 * π * η τ ^ 3 * I_sq
  calc
    _ = (cexp (π * I * τ / 6) * cexp (((2 : ℕ) : ℂ) * -(2 * π * I * τ / 24))) *
          ((-I * η τ) * (-(2 * π * I) * η τ ^ 2)) := by ring
    _ = -2 * π * η τ ^ 3 := by rw [hexp, one_mul, hI]

/-- Exact zero locus of $\vartheta_{00}$:
$\vartheta_{00}(\tau, z) = 0 \iff z + (1 + \tau)/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta00_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z = 0 ↔
      z + (1 + τ) / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta00_def, jacobiTheta₂_eq_zero_iff hτ]

/-- Exact zero locus of $\vartheta_{01}$:
$\vartheta_{01}(\tau, z) = 0 \iff z + \tau/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta01_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 τ z = 0 ↔ z + τ / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta01_def, jacobiTheta₂_eq_zero_iff hτ,
    show z + 1 / 2 + (1 + τ) / 2 = (z + τ / 2) + 1 by ring]
  exact (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice.add_mem_iff_left
    (UpperHalfPlane.periodPair_ω₂ ⟨τ, hτ⟩ ▸ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₂_mem_lattice)

/-- Exact zero locus of $\vartheta_{10}$:
$\vartheta_{10}(\tau, z) = 0 \iff z + 1/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta10_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z = 0 ↔ z + 1 / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [jacobiTheta10_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    jacobiTheta₂_eq_zero_iff hτ, show z + τ / 2 + (1 + τ) / 2 = (z + 1 / 2) + τ by ring]
  exact (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice.add_mem_iff_left (by
    simpa [UpperHalfPlane.periodPair_ω₁] using (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₁_mem_lattice)

/-- Exact zero locus of $\vartheta_{11}$:
$\vartheta_{11}(\tau, z) = 0 \iff z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta11_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 τ z = 0 ↔ z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [← jacobiTheta10_add_half, jacobiTheta10_eq_zero_iff hτ,
    show z + 1 / 2 + 1 / 2 = z + 1 by ring]
  exact (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice.add_mem_iff_left
    (UpperHalfPlane.periodPair_ω₂ ⟨τ, hτ⟩ ▸ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₂_mem_lattice)

/-- Nonvanishing of $\vartheta_{00}(\tau, z)$ off $(1+\tau)/2 + (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem jacobiTheta00_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z + (1 + τ) / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta00 τ z ≠ 0 := (jacobiTheta00_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{01}(\tau, z)$ off $\tau/2 + (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem jacobiTheta01_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z + τ / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta01 τ z ≠ 0 := (jacobiTheta01_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{10}(\tau, z)$ off $1/2 + (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem jacobiTheta10_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z + 1 / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta10 τ z ≠ 0 := (jacobiTheta10_eq_zero_iff hτ z).not.mpr hz

/-- Nonvanishing of $\vartheta_{11}(\tau, z)$ off $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta11_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    jacobiTheta11 τ z ≠ 0 := (jacobiTheta11_eq_zero_iff hτ z).not.mpr hz

private lemma half_combo_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((a : ℂ) * τ + (b : ℂ)) / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  have hzero := UpperHalfPlane.intCast_comp_eq_zero_of_div_mem_lattice_periodPair
    (N := 2) (b := ![a, b]) (z := ⟨τ, hτ⟩) (by simpa using hmem)
  rcases hab with ha0 | hb0
  · have h := congrFun hzero 0
    rcases ha with rfl | rfl <;> simp_all
  · have h := congrFun hzero 1
    rcases hb with rfl | rfl <;> simp_all

/-- Nonvanishing of $\vartheta_{00}(\tau, 0) \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta00_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta00 τ 0 ≠ 0 := by
  rw [jacobiTheta00_def]; exact jacobiTheta₂_zero_ne_zero hτ

/-- Nonvanishing of $\vartheta_{01}(\tau, 0) \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta01_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta01 τ 0 ≠ 0 :=
  jacobiTheta01_ne_zero hτ <| by
    simpa using half_combo_notMem_lattice hτ 1 0 (Or.inl one_ne_zero) (Or.inr rfl) (Or.inl rfl)

/-- Nonvanishing of $\vartheta_{10}(\tau, 0) \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta10_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta10 τ 0 ≠ 0 :=
  jacobiTheta10_ne_zero hτ <| by
    simpa using half_combo_notMem_lattice hτ 0 1 (Or.inr one_ne_zero) (Or.inl rfl) (Or.inr rfl)

end ModularForm

end
