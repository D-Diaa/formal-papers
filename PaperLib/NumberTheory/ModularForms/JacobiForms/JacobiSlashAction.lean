module

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiTheta
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.SlashActions

import all PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Modular and Elliptic Slash Actions on the Jacobi Domain

This module formalizes the complex exponential kernel $e(w) = \exp(2\pi i w)$, the integer-weight
modular slash operator $\varphi \mid_{k, m} \gamma$ for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$,
and the lattice elliptic slash operator $\varphi \mid_m [\lambda, \mu]$ for
$(\lambda, \mu) \in \mathbb{Z}^2$ acting on two-variable functions
$\varphi : \mathbb{H} \to \mathbb{C} \to \mathbb{C}$, following Eichler and Zagier, *The Theory of
Jacobi Forms* (1985), Chapter I, §1, equations (1)–(6) and Theorem 1.1.

Because the weight $k \in \mathbb{Z}$ is an integer, the automorphic factor $(c\tau + d)^{-k}$ uses
integer powers (`zpow`), so multiplicativity $(w_1 w_2)^{-k} = w_1^{-k} w_2^{-k}$ holds
unconditionally across $\mathbb{C}$ with zero branch-cut restrictions. We establish the exact
$\mathrm{SL}_2(\mathbb{Z})$ right-action cocycle law, the abelian $\mathbb{Z}^2$ lattice-action law,
the modular–elliptic semidirect intertwining identity, equivalence with the transformation laws of
`TauCeti.IsWeakJacobiForm`, elliptic parity $\varphi(\tau, -z) = (-1)^k \varphi(\tau, z)$ and
odd-weight vanishing at $z = 0$, origin specialization $\tau \mapsto \varphi(\tau, 0)$ into
$M_k(\mathrm{SL}_2(\mathbb{Z}))$, concrete witnesses from the Eichler–Zagier generators
$\varphi_{0, 1}$ and $\varphi_{-2, 1}$, and sharpness counterexamples at
$S T \in \mathrm{SL}_2(\mathbb{Z})$.

## Main declarations

- `JacobiForm.jacobiExp`: the normalized complex exponential $e(w) = \exp(2\pi i w)$, together with
  `JacobiForm.jacobiExp_zero`, `JacobiForm.jacobiExp_add`, `JacobiForm.jacobiExp_sub`,
  `JacobiForm.jacobiExp_neg`, `JacobiForm.jacobiExp_intCast`, `JacobiForm.jacobiExp_natCast`,
  `JacobiForm.jacobiExp_add_intCast`, `JacobiForm.jacobiExp_ne_zero`, and
  `JacobiForm.norm_jacobiExp_ofReal`
- `JacobiForm.modularSlash`, `JacobiForm.ellipticSlash`: the modular and elliptic slash operators on
  `ℍ → ℂ → ℂ`, together with $\mathbb{C}$-linearity and bigraded multiplicativity
  `JacobiForm.modularSlash_graded_mul`, `JacobiForm.modularSlash_zero_index_mul`, and
  `JacobiForm.ellipticSlash_graded_mul`
- `JacobiForm.modularSlash_one`, `JacobiForm.modularSlash_mul`, `JacobiForm.ellipticSlash_zero`,
  `JacobiForm.ellipticSlash_comp`, `JacobiForm.modularSlash_ellipticSlash_intertwine`: full right
  action cocycle and modular–elliptic intertwining theorems
- `JacobiForm.IsJacobiSlashInvariant`, `JacobiForm.isWeakJacobiForm_iff_isJacobiSlashInvariant`,
  `JacobiForm.IsJacobiSlashInvariant.neg_z`,
  `JacobiForm.IsJacobiSlashInvariant.eval_zero_eq_zero_of_odd`: Jacobi slash invariance, equivalence
  with `TauCeti.IsWeakJacobiForm`, elliptic parity, and odd-weight origin vanishing
- `JacobiForm.evalAtZero`, `JacobiForm.IsJacobiSlashInvariant.evalAtZero_smul`,
  `JacobiForm.evalAtZeroModularForm`: specialization at $z = 0$ and lift of weak Jacobi forms to
  level-$1$ modular forms $M_k(\mathrm{SL}_2(\mathbb{Z}))$
- `JacobiForm.modularSlash_not_left_mul_ST`, `JacobiForm.modularSlash_sign_flip_not_intertwine_ST`:
  sharpness counterexamples at $S T \in \mathrm{SL}_2(\mathbb{Z})$ for index $m = 1$
-/

@[expose] public noncomputable section

open Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Real

namespace JacobiForm

/-! ### 1. Normalized Complex Exponential Kernel `jacobiExp` -/

/-- The normalized complex exponential $e(w) = \exp(2\pi i w)$ (`\label{def:jacobi-exp}`). -/
def jacobiExp (w : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

/-- Explicit unfolding of `jacobiExp` (`\label{def:jacobi-exp}`). -/
theorem jacobiExp_def (w : ℂ) :
    jacobiExp w = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) :=
  rfl

/-- `jacobiExp` evaluates to `1` at `0` (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_zero : jacobiExp 0 = 1 := by
  simp [jacobiExp]

/-- `jacobiExp` converts addition to multiplication (`\label{lem:jacobi-exp-properties}`). -/
theorem jacobiExp_add (w₁ w₂ : ℂ) :
    jacobiExp (w₁ + w₂) = jacobiExp w₁ * jacobiExp w₂ := by
  simp only [jacobiExp, ← Complex.exp_add]
  congr 1
  ring

/-- `jacobiExp` converts subtraction to division (`\label{lem:jacobi-exp-properties}`). -/
theorem jacobiExp_sub (w₁ w₂ : ℂ) :
    jacobiExp (w₁ - w₂) = jacobiExp w₁ / jacobiExp w₂ := by
  simp only [jacobiExp, ← Complex.exp_sub]
  congr 1
  ring

/-- `jacobiExp` converts negation to inversion (`\label{lem:jacobi-exp-properties}`). -/
theorem jacobiExp_neg (w : ℂ) :
    jacobiExp (-w) = (jacobiExp w)⁻¹ := by
  simp only [jacobiExp, ← Complex.exp_neg]
  congr 1
  ring

/-- `jacobiExp` vanishes nowhere on `ℂ` (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_ne_zero (w : ℂ) : jacobiExp w ≠ 0 :=
  Complex.exp_ne_zero _

/-- `jacobiExp` is trivial on integer arguments (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_intCast (n : ℤ) : jacobiExp (n : ℂ) = 1 := by
  rw [jacobiExp]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- `jacobiExp` is trivial on natural-number arguments (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_natCast (n : ℕ) : jacobiExp (n : ℂ) = 1 := by
  simpa using jacobiExp_intCast (n : ℤ)

/-- `jacobiExp 1 = 1` (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_one : jacobiExp 1 = 1 := by
  simpa using jacobiExp_intCast 1

/-- Right `ℤ`-periodicity of `jacobiExp` (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_add_intCast (w : ℂ) (n : ℤ) :
    jacobiExp (w + (n : ℂ)) = jacobiExp w := by
  rw [jacobiExp_add, jacobiExp_intCast, mul_one]

/-- Left `ℤ`-periodicity of `jacobiExp` (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem jacobiExp_intCast_add (n : ℤ) (w : ℂ) :
    jacobiExp ((n : ℂ) + w) = jacobiExp w := by
  rw [jacobiExp_add, jacobiExp_intCast, one_mul]

/-- `jacobiExp` takes values on the unit circle along `ℝ` (`\label{lem:jacobi-exp-properties}`). -/
@[simp] theorem norm_jacobiExp_ofReal (x : ℝ) : ‖jacobiExp (x : ℂ)‖ = 1 := by
  rw [jacobiExp]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- `jacobiExp` is entire on `ℂ` (`\label{lem:jacobi-exp-properties}`). -/
theorem differentiable_jacobiExp : Differentiable ℂ jacobiExp := by
  unfold jacobiExp
  fun_prop

/-! ### 2. Modular and Elliptic Slash Operators -/

private lemma denom_eq_entry (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma sl_denom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) ≠ 0 := by
  rw [← denom_eq_entry]
  exact UpperHalfPlane.denom_ne_zero γ τ

private lemma sl2z_det_complex (γ : SL(2, ℤ)) :
    (γ.1 0 0 : ℂ) * (γ.1 1 1 : ℂ) - (γ.1 0 1 : ℂ) * (γ.1 1 0 : ℂ) = 1 := by
  have h : γ.1.det = 1 := γ.2
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma sl_smul_coe (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) /
        ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply γ τ

/-- The weight-$k$, index-$m$ modular Jacobi slash operator $\varphi \mid_{k, m} \gamma$ on
`ℍ → ℂ → ℂ` for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, following Eichler–Zagier Ch. I §1 eq. (1)
(`\label{def:jacobi-slash-operators}`). -/
def modularSlash (k m : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : ℍ → ℂ → ℂ) : ℍ → ℂ → ℂ :=
  fun τ z ↦
    ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ (-k) *
      jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 /
        ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) *
      φ (γ • τ) (z / ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)))

/-- Pointwise evaluation of `modularSlash` (`\label{def:jacobi-slash-operators}`). -/
theorem modularSlash_apply (k m : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    modularSlash k m γ φ τ z =
      ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ (-k) *
        jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 /
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) *
        φ (γ • τ) (z / ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) :=
  rfl

/-- The index-$m$ elliptic slash operator $\varphi \mid_m [\lambda, \mu]$ on `ℍ → ℂ → ℂ` for
$(\lambda, \mu) \in \mathbb{Z}^2$, following Eichler–Zagier Ch. I §1 eq. (2)
(`\label{def:jacobi-slash-operators}`). -/
def ellipticSlash (m : ℤ) (lam mu : ℤ) (φ : ℍ → ℂ → ℂ) : ℍ → ℂ → ℂ :=
  fun τ z ↦
    jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
      φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))

/-- Pointwise evaluation of `ellipticSlash` (`\label{def:jacobi-slash-operators}`). -/
theorem ellipticSlash_apply (m : ℤ) (lam mu : ℤ) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    ellipticSlash m lam mu φ τ z =
      jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) :=
  rfl

/-- Evaluation of `modularSlash` at the inversion generator $S = \begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$ (`\label{def:jacobi-slash-operators}`). -/
theorem modularSlash_S_apply (k m : ℤ) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    modularSlash k m ModularGroup.S φ τ z =
      (τ : ℂ) ^ (-k) * jacobiExp (-(m : ℂ) * z ^ 2 / (τ : ℂ)) *
        φ (ModularGroup.S • τ) (z / (τ : ℂ)) := by
  simp [modularSlash, ModularGroup.S]

/-- Evaluation of `modularSlash` at the translation generator $T = \begin{pmatrix} 1 & 1 \\ 0 & 1
\end{pmatrix}$ (`\label{def:jacobi-slash-operators}`). -/
theorem modularSlash_T_apply (k m : ℤ) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    modularSlash k m ModularGroup.T φ τ z = φ (ModularGroup.T • τ) z := by
  simp [modularSlash, ModularGroup.T]

private lemma neg_one_smul_uhp (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.one_apply_ne h10,
    neg_zero, map_neg, map_one, map_zero, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero]
  ring

/-- Evaluation of `modularSlash` at $-I_2 \in \mathrm{SL}_2(\mathbb{Z})$
(`\label{def:jacobi-slash-operators}`). -/
theorem modularSlash_neg_one_apply (k m : ℤ) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    modularSlash k m (-1 : SL(2, ℤ)) φ τ z = (-1 : ℂ) ^ k * φ τ (-z) := by
  rw [modularSlash_apply, neg_one_smul_uhp]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h10, neg_zero, Int.cast_zero,
    Int.cast_neg, Int.cast_one, zero_mul, zero_add, mul_zero, jacobiExp_zero, mul_one, div_neg,
    div_one]
  congr 1
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- `modularSlash` preserves `0` (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem modularSlash_zero (k m : ℤ) (γ : SL(2, ℤ)) :
    modularSlash k m γ 0 = 0 := by
  ext τ z
  simp [modularSlash]

/-- `modularSlash` distributes over pointwise addition (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem modularSlash_add (k m : ℤ) (γ : SL(2, ℤ)) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    modularSlash k m γ (φ₁ + φ₂) = modularSlash k m γ φ₁ + modularSlash k m γ φ₂ := by
  ext τ z
  simp only [modularSlash, Pi.add_apply]
  ring

/-- `modularSlash` commutes with negation (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem modularSlash_neg (k m : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) :
    modularSlash k m γ (-φ) = -modularSlash k m γ φ := by
  ext τ z
  simp only [modularSlash, Pi.neg_apply]
  ring

/-- `modularSlash` distributes over subtraction (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem modularSlash_sub (k m : ℤ) (γ : SL(2, ℤ)) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    modularSlash k m γ (φ₁ - φ₂) = modularSlash k m γ φ₁ - modularSlash k m γ φ₂ := by
  ext τ z
  simp only [modularSlash, Pi.sub_apply]
  ring

/-- `modularSlash` is `ℂ`-linear under scalar multiplication (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem modularSlash_smul (k m : ℤ) (γ : SL(2, ℤ)) (c : ℂ) (φ : ℍ → ℂ → ℂ) :
    modularSlash k m γ (c • φ) = c • modularSlash k m γ φ := by
  ext τ z
  simp only [modularSlash, Pi.smul_apply, smul_eq_mul]
  ring

/-- `ellipticSlash` preserves `0` (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem ellipticSlash_zero_fn (m lam mu : ℤ) :
    ellipticSlash m lam mu 0 = 0 := by
  ext τ z
  simp [ellipticSlash]

/-- `ellipticSlash` distributes over pointwise addition (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem ellipticSlash_add_fn (m lam mu : ℤ) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    ellipticSlash m lam mu (φ₁ + φ₂) =
      ellipticSlash m lam mu φ₁ + ellipticSlash m lam mu φ₂ := by
  ext τ z
  simp only [ellipticSlash, Pi.add_apply]
  ring

/-- `ellipticSlash` commutes with negation (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem ellipticSlash_neg_fn (m lam mu : ℤ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m lam mu (-φ) = -ellipticSlash m lam mu φ := by
  ext τ z
  simp only [ellipticSlash, Pi.neg_apply]
  ring

/-- `ellipticSlash` distributes over subtraction (`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem ellipticSlash_sub_fn (m lam mu : ℤ) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    ellipticSlash m lam mu (φ₁ - φ₂) =
      ellipticSlash m lam mu φ₁ - ellipticSlash m lam mu φ₂ := by
  ext τ z
  simp only [ellipticSlash, Pi.sub_apply]
  ring

/-- `ellipticSlash` is `ℂ`-linear under scalar multiplication
(`\label{lem:jacobi-slash-graded}`). -/
@[simp] theorem ellipticSlash_smul (m lam mu : ℤ) (c : ℂ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m lam mu (c • φ) = c • ellipticSlash m lam mu φ := by
  ext τ z
  simp only [ellipticSlash, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bigraded product rule for `modularSlash` across weights and indices
(`\label{lem:jacobi-slash-graded}`). -/
theorem modularSlash_graded_mul (k₁ k₂ m₁ m₂ : ℤ) (γ : SL(2, ℤ)) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    modularSlash (k₁ + k₂) (m₁ + m₂) γ (φ₁ * φ₂) =
      modularSlash k₁ m₁ γ φ₁ * modularSlash k₂ m₂ γ φ₂ := by
  ext τ z
  simp only [modularSlash_apply, Pi.mul_apply]
  set J : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
  have hJ : J ≠ 0 := sl_denom_ne_zero γ τ
  have hpow : J ^ (-(k₁ + k₂)) = J ^ (-k₁) * J ^ (-k₂) := by
    rw [neg_add, zpow_add₀ hJ]
  have hexp :
      jacobiExp (-((m₁ + m₂ : ℤ) : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) =
        jacobiExp (-(m₁ : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
          jacobiExp (-(m₂ : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) := by
    rw [← jacobiExp_add]
    congr 1
    push_cast
    ring
  rw [hpow, hexp]
  ring

/-- Zero-index specialization of the bigraded `modularSlash` product rule
(`\label{lem:jacobi-slash-graded}`). -/
theorem modularSlash_zero_index_mul (k₁ k₂ m : ℤ) (γ : SL(2, ℤ)) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    modularSlash (k₁ + k₂) m γ (φ₁ * φ₂) =
      modularSlash k₁ 0 γ φ₁ * modularSlash k₂ m γ φ₂ := by
  simpa using modularSlash_graded_mul k₁ k₂ 0 m γ φ₁ φ₂

/-- Graded product rule for `ellipticSlash` across indices (`\label{lem:jacobi-slash-graded}`). -/
theorem ellipticSlash_graded_mul (m₁ m₂ lam mu : ℤ) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    ellipticSlash (m₁ + m₂) lam mu (φ₁ * φ₂) =
      ellipticSlash m₁ lam mu φ₁ * ellipticSlash m₂ lam mu φ₂ := by
  ext τ z
  simp only [ellipticSlash_apply, Pi.mul_apply]
  have hexp :
      jacobiExp (((m₁ + m₂ : ℤ) : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) =
        jacobiExp ((m₁ : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
          jacobiExp ((m₂ : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by
    rw [← jacobiExp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-! ### 3. Right-Action Cocycle and Modular–Elliptic Intertwining -/

private lemma sl_denom_mul (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) :
    (((γ₁ * γ₂).1 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂).1 1 1 : ℂ)) =
      ((γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ)) *
        ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ)) := by
  have h10 : ((γ₁ * γ₂).1 1 0 : ℂ) =
      (γ₁.1 1 0 : ℂ) * (γ₂.1 0 0 : ℂ) + (γ₁.1 1 1 : ℂ) * (γ₂.1 1 0 : ℂ) := by
    have h : (γ₁ * γ₂).1 1 0 = γ₁.1 1 0 * γ₂.1 0 0 + γ₁.1 1 1 * γ₂.1 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have h11 : ((γ₁ * γ₂).1 1 1 : ℂ) =
      (γ₁.1 1 0 : ℂ) * (γ₂.1 0 1 : ℂ) + (γ₁.1 1 1 : ℂ) * (γ₂.1 1 1 : ℂ) := by
    have h : (γ₁ * γ₂).1 1 1 = γ₁.1 1 0 * γ₂.1 0 1 + γ₁.1 1 1 * γ₂.1 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have hden₂ : (γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ) ≠ 0 := sl_denom_ne_zero γ₂ τ
  rw [h10, h11, sl_smul_coe]
  field_simp [hden₂]
  ring

private lemma jacobi_exp_cocycle (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    ((γ₁.1 1 0 : ℂ) * (z / ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ))) ^ 2 /
        ((γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ))) +
      (γ₂.1 1 0 : ℂ) * z ^ 2 / ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ)) =
    (((γ₁ * γ₂).1 1 0 : ℂ) * z ^ 2) /
      (((γ₁ * γ₂).1 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂).1 1 1 : ℂ)) := by
  have h10 : ((γ₁ * γ₂).1 1 0 : ℂ) =
      (γ₁.1 1 0 : ℂ) * (γ₂.1 0 0 : ℂ) + (γ₁.1 1 1 : ℂ) * (γ₂.1 1 0 : ℂ) := by
    have h : (γ₁ * γ₂).1 1 0 = γ₁.1 1 0 * γ₂.1 0 0 + γ₁.1 1 1 * γ₂.1 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have hdet₂ : (γ₂.1 0 0 : ℂ) * (γ₂.1 1 1 : ℂ) - (γ₂.1 0 1 : ℂ) * (γ₂.1 1 0 : ℂ) = 1 :=
    sl2z_det_complex γ₂
  have hden₂ : (γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ) ≠ 0 := sl_denom_ne_zero γ₂ τ
  have hden₁ : (γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ) ≠ 0 :=
    sl_denom_ne_zero γ₁ (γ₂ • τ)
  have hd1d2 :
      ((γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ)) *
          ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ)) =
        (γ₁.1 1 0 : ℂ) * ((γ₂.1 0 0 : ℂ) * (τ : ℂ) + (γ₂.1 0 1 : ℂ)) +
          (γ₁.1 1 1 : ℂ) * ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ)) := by
    rw [sl_smul_coe, add_mul, mul_div_assoc', div_mul_cancel₀ _ hden₂]
  rw [sl_denom_mul γ₁ γ₂ τ]
  field_simp [hden₁, hden₂]
  rw [h10]
  linear_combination (γ₂.1 1 0 : ℂ) * z ^ 2 * hd1d2 - (γ₁.1 1 0 : ℂ) * z ^ 2 * hdet₂

/-- Identity law $\varphi \mid_{k, m} I_2 = \varphi$ (`\label{thm:jacobi-modular-slash-action}`). -/
@[simp] theorem modularSlash_one (k m : ℤ) (φ : ℍ → ℂ → ℂ) :
    modularSlash k m 1 φ = φ := by
  ext τ z
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [modularSlash, Matrix.one_apply_ne h10]

/-- Right $\mathrm{SL}_2(\mathbb{Z})$-action cocycle law
$\varphi \mid_{k, m} (\gamma_1 \gamma_2) = (\varphi \mid_{k, m} \gamma_1) \mid_{k, m} \gamma_2$
for all integer weights $k \in \mathbb{Z}$ and indices $m \in \mathbb{Z}$, following
Eichler–Zagier Ch. I §1 eq. (3) (`\label{thm:jacobi-modular-slash-action}`). -/
theorem modularSlash_mul (k m : ℤ) (γ₁ γ₂ : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) :
    modularSlash k m (γ₁ * γ₂) φ = modularSlash k m γ₂ (modularSlash k m γ₁ φ) := by
  ext τ z
  simp only [modularSlash_apply]
  have hcoc := sl_denom_mul γ₁ γ₂ τ
  have hpow :
      (((γ₁ * γ₂).1 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂).1 1 1 : ℂ)) ^ (-k) =
        ((γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ)) ^ (-k) *
          ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ)) ^ (-k) := by
    rw [hcoc, mul_zpow]
  have harg :
      z / (((γ₁ * γ₂).1 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂).1 1 1 : ℂ)) =
        (z / ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ))) /
          ((γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ)) := by
    rw [hcoc, div_div, mul_comm]
  have hexp :
      jacobiExp (-(m : ℂ) * ((γ₁ * γ₂).1 1 0 : ℂ) * z ^ 2 /
          (((γ₁ * γ₂).1 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂).1 1 1 : ℂ))) =
        jacobiExp (-(m : ℂ) * (γ₂.1 1 0 : ℂ) * z ^ 2 /
            ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ))) *
          jacobiExp (-(m : ℂ) * (γ₁.1 1 0 : ℂ) *
              (z / ((γ₂.1 1 0 : ℂ) * (τ : ℂ) + (γ₂.1 1 1 : ℂ))) ^ 2 /
            ((γ₁.1 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁.1 1 1 : ℂ))) := by
    rw [← jacobiExp_add]
    congr 1
    have h := congrArg (fun t : ℂ ↦ -(m : ℂ) * t) (jacobi_exp_cocycle γ₁ γ₂ τ z).symm
    linear_combination h
  rw [mul_smul, hpow, harg, hexp]
  ring

/-- Right-inverse cancellation $(\varphi \mid_{k, m} \gamma) \mid_{k, m} \gamma^{-1} = \varphi$
(`\label{thm:jacobi-modular-slash-action}`). -/
@[simp] theorem modularSlash_inv_cancel (k m : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) :
    modularSlash k m γ⁻¹ (modularSlash k m γ φ) = φ := by
  rw [← modularSlash_mul, mul_inv_cancel, modularSlash_one]

/-- Zero-shift identity $\varphi \mid_m [0, 0] = \varphi$
(`\label{thm:jacobi-elliptic-slash-action}`). -/
@[simp] theorem ellipticSlash_zero (m : ℤ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m 0 0 φ = φ := by
  ext τ z
  simp [ellipticSlash]

/-- Abelian $\mathbb{Z}^2$ lattice-action law
$\varphi \mid_m [\lambda_1 + \lambda_2, \mu_1 + \mu_2] =
(\varphi \mid_m [\lambda_1, \mu_1]) \mid_m [\lambda_2, \mu_2]$, following Eichler–Zagier Ch. I §1
eq. (5) (`\label{thm:jacobi-elliptic-slash-action}`). -/
theorem ellipticSlash_comp (m lam₁ mu₁ lam₂ mu₂ : ℤ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m (lam₁ + lam₂) (mu₁ + mu₂) φ =
      ellipticSlash m lam₂ mu₂ (ellipticSlash m lam₁ mu₁ φ) := by
  ext τ z
  simp only [ellipticSlash_apply]
  have hshift :
      z + ((lam₁ + lam₂ : ℤ) : ℂ) * (τ : ℂ) + ((mu₁ + mu₂ : ℤ) : ℂ) =
        (z + (lam₂ : ℂ) * (τ : ℂ) + (mu₂ : ℂ)) + (lam₁ : ℂ) * (τ : ℂ) + (mu₁ : ℂ) := by
    push_cast
    ring
  have hexp :
      jacobiExp ((m : ℂ) * ((lam₂ : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam₂ : ℂ) * z)) *
          jacobiExp ((m : ℂ) * ((lam₁ : ℂ) ^ 2 * (τ : ℂ) +
            2 * (lam₁ : ℂ) * (z + (lam₂ : ℂ) * (τ : ℂ) + (mu₂ : ℂ)))) =
        jacobiExp ((m : ℂ) * (((lam₁ + lam₂ : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
          2 * ((lam₁ + lam₂ : ℤ) : ℂ) * z)) := by
    rw [← jacobiExp_add]
    have harg :
        (m : ℂ) * ((lam₂ : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam₂ : ℂ) * z) +
            (m : ℂ) * ((lam₁ : ℂ) ^ 2 * (τ : ℂ) +
              2 * (lam₁ : ℂ) * (z + (lam₂ : ℂ) * (τ : ℂ) + (mu₂ : ℂ))) =
          (m : ℂ) * (((lam₁ + lam₂ : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
            2 * ((lam₁ + lam₂ : ℤ) : ℂ) * z) + ((2 * m * lam₁ * mu₂ : ℤ) : ℂ) := by
      push_cast
      ring
    rw [harg, jacobiExp_add_intCast]
  rw [hshift, ← mul_assoc, hexp]

/-- Commutativity of elliptic lattice shifts (`\label{thm:jacobi-elliptic-slash-action}`). -/
theorem ellipticSlash_comm (m lam₁ mu₁ lam₂ mu₂ : ℤ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m lam₂ mu₂ (ellipticSlash m lam₁ mu₁ φ) =
      ellipticSlash m lam₁ mu₁ (ellipticSlash m lam₂ mu₂ φ) := by
  rw [← ellipticSlash_comp, ← ellipticSlash_comp, add_comm lam₁ lam₂, add_comm mu₁ mu₂]

/-- Cancellation of opposite elliptic lattice shifts
(`\label{thm:jacobi-elliptic-slash-action}`). -/
@[simp] theorem ellipticSlash_neg_cancel (m lam mu : ℤ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m (-lam) (-mu) (ellipticSlash m lam mu φ) = φ := by
  rw [← ellipticSlash_comp, add_neg_cancel, add_neg_cancel, ellipticSlash_zero]

/-- Modular–elliptic semidirect intertwining identity (Eichler–Zagier Ch. I §1 eq. (4)):
for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $(\lambda', \mu') \in \mathbb{Z}^2$, setting
$(\lambda, \mu) = (\lambda', \mu') \gamma = (\lambda' \gamma_{0, 0} + \mu' \gamma_{1, 0},
\lambda' \gamma_{0, 1} + \mu' \gamma_{1, 1})$, one has
$(\varphi \mid_{k, m} \gamma) \mid_m [\lambda, \mu] =
(\varphi \mid_m [\lambda', \mu']) \mid_{k, m} \gamma$
(`\label{thm:jacobi-slash-intertwine}`). -/
theorem modularSlash_ellipticSlash_intertwine (k m : ℤ) (γ : SL(2, ℤ)) (lam' mu' : ℤ)
    (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m (lam' * γ.1 0 0 + mu' * γ.1 1 0) (lam' * γ.1 0 1 + mu' * γ.1 1 1)
        (modularSlash k m γ φ) =
      modularSlash k m γ (ellipticSlash m lam' mu' φ) := by
  ext τ z
  set lam : ℤ := lam' * γ.1 0 0 + mu' * γ.1 1 0
  set mu : ℤ := lam' * γ.1 0 1 + mu' * γ.1 1 1
  set J : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
  have hJ : J ≠ 0 := sl_denom_ne_zero γ τ
  have hdet : (γ.1 0 0 : ℂ) * (γ.1 1 1 : ℂ) - (γ.1 0 1 : ℂ) * (γ.1 1 0 : ℂ) = 1 :=
    sl2z_det_complex γ
  have hlam : (lam : ℂ) = (lam' : ℂ) * (γ.1 0 0 : ℂ) + (mu' : ℂ) * (γ.1 1 0 : ℂ) := by
    simp [lam]
  have hmu : (mu : ℂ) = (lam' : ℂ) * (γ.1 0 1 : ℂ) + (mu' : ℂ) * (γ.1 1 1 : ℂ) := by
    simp [mu]
  simp only [ellipticSlash_apply, modularSlash_apply]
  have harg :
      z / J + (lam' : ℂ) * ((γ • τ : ℍ) : ℂ) + (mu' : ℂ) =
        (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) / J := by
    rw [sl_smul_coe]
    change z / J + (lam' : ℂ) * (((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) / J) + (mu' : ℂ) =
      (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) / J
    field_simp [hJ]
    rw [hlam, hmu]
    ring
  have hexp :
      jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
          jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) ^ 2 / J) =
        jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
          jacobiExp ((m : ℂ) * ((lam' : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) +
            2 * (lam' : ℂ) * (z / J))) := by
    rw [← jacobiExp_add, ← jacobiExp_add]
    have hdiff :
        (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) +
            (-(m : ℂ) * (γ.1 1 0 : ℂ) * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) ^ 2 / J) =
          (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J +
              (m : ℂ) * ((lam' : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) + 2 * (lam' : ℂ) * (z / J))) +
            ((m * (lam' * mu' - lam * mu) : ℤ) : ℂ) := by
      rw [sl_smul_coe]
      change (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) +
          (-(m : ℂ) * (γ.1 1 0 : ℂ) * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) ^ 2 / J) =
        (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J +
            (m : ℂ) * ((lam' : ℂ) ^ 2 * (((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) / J) +
              2 * (lam' : ℂ) * (z / J))) +
          ((m * (lam' * mu' - lam * mu) : ℤ) : ℂ)
      field_simp [hJ]
      push_cast
      have hJ_def : J = (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) := rfl
      rw [hJ_def, hlam, hmu]
      linear_combination
        (m : ℂ) * (lam' : ℂ) *
          (2 * z + ((lam' : ℂ) * (γ.1 0 0 : ℂ) + (mu' : ℂ) * (γ.1 1 0 : ℂ)) * (τ : ℂ) +
            ((lam' : ℂ) * (γ.1 0 1 : ℂ) + (mu' : ℂ) * (γ.1 1 1 : ℂ))) * hdet
    rw [hdiff, jacobiExp_add_intCast]
  rw [harg]
  change jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
      (J ^ (-k) * jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) *
        (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) ^ 2 / J) *
        φ (γ • τ) ((z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) / J)) =
    J ^ (-k) * jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
      (jacobiExp ((m : ℂ) * ((lam' : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) + 2 * (lam' : ℂ) * (z / J))) *
        φ (γ • τ) ((z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) / J))
  linear_combination J ^ (-k) * φ (γ • τ) ((z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) / J) * hexp

/-! ### 4. Slash Invariance, Weak Jacobi Equivalence, Parity, and Origin Specialization -/

/-- Combined modular and elliptic slash invariance of weight $k \in \mathbb{Z}$ and index
$m \in \mathbb{N}$ on `ℍ → ℂ → ℂ` (`\label{def:jacobi-slash-invariance}`). -/
def IsJacobiSlashInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) : Prop :=
  (∀ γ : SL(2, ℤ), modularSlash k (m : ℤ) γ φ = φ) ∧
    (∀ lam mu : ℤ, ellipticSlash (m : ℤ) lam mu φ = φ)

/-- Defining equivalence for `IsJacobiSlashInvariant` (`\label{def:jacobi-slash-invariance}`). -/
@[simp] theorem isJacobiSlashInvariant_iff (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsJacobiSlashInvariant k m φ ↔
      (∀ γ : SL(2, ℤ), modularSlash k (m : ℤ) γ φ = φ) ∧
        (∀ lam mu : ℤ, ellipticSlash (m : ℤ) lam mu φ = φ) :=
  Iff.rfl

/-- Origin specialization $\mathrm{ev}_0(\varphi)(\tau) = \varphi(\tau, 0)$ restricting a Jacobi
function along $z = 0$ (`\label{def:jacobi-slash-invariance}`). -/
def evalAtZero (φ : ℍ → ℂ → ℂ) (τ : ℍ) : ℂ :=
  φ τ 0

/-- Pointwise evaluation of `evalAtZero` (`\label{def:jacobi-slash-invariance}`). -/
theorem evalAtZero_apply (φ : ℍ → ℂ → ℂ) (τ : ℍ) :
    evalAtZero φ τ = φ τ 0 :=
  rfl

/-- `evalAtZero` maps `0` to `0` (`\label{def:jacobi-slash-invariance}`). -/
@[simp] theorem evalAtZero_zero : evalAtZero 0 = 0 :=
  rfl

/-- `evalAtZero` on a constant two-variable function (`\label{def:jacobi-slash-invariance}`). -/
@[simp] theorem evalAtZero_const (a : ℂ) :
    evalAtZero (fun _ _ ↦ a) = fun _ ↦ a :=
  rfl

/-- `evalAtZero` commutes with addition (`\label{def:jacobi-slash-invariance}`). -/
@[simp] theorem evalAtZero_add (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    evalAtZero (φ₁ + φ₂) = evalAtZero φ₁ + evalAtZero φ₂ :=
  rfl

/-- `evalAtZero` commutes with scalar multiplication (`\label{def:jacobi-slash-invariance}`). -/
@[simp] theorem evalAtZero_smul_fn (c : ℂ) (φ : ℍ → ℂ → ℂ) :
    evalAtZero (c • φ) = c • evalAtZero φ :=
  rfl

/-- `evalAtZero` is multiplicative (`\label{def:jacobi-slash-invariance}`). -/
@[simp] theorem evalAtZero_mul (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    evalAtZero (φ₁ * φ₂) = evalAtZero φ₁ * evalAtZero φ₂ :=
  rfl

/-- The zero function is Jacobi slash-invariant for all $(k, m)$
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem isJacobiSlashInvariant_zero (k : ℤ) (m : ℕ) :
    IsJacobiSlashInvariant k m 0 :=
  ⟨fun γ ↦ modularSlash_zero k (m : ℤ) γ, fun lam mu ↦ ellipticSlash_zero_fn (m : ℤ) lam mu⟩

/-- Constant functions are Jacobi slash-invariant of weight $0$ and index $0$
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem isJacobiSlashInvariant_const (a : ℂ) :
    IsJacobiSlashInvariant 0 0 (fun _ _ ↦ a) := by
  refine ⟨fun γ ↦ ?_, fun lam mu ↦ ?_⟩
  · ext τ z
    simp [modularSlash]
  · ext τ z
    simp [ellipticSlash]

/-- Closure of `IsJacobiSlashInvariant` under addition
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem IsJacobiSlashInvariant.add {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiSlashInvariant k m φ₁) (h₂ : IsJacobiSlashInvariant k m φ₂) :
    IsJacobiSlashInvariant k m (φ₁ + φ₂) :=
  ⟨fun γ ↦ by rw [modularSlash_add, h₁.1 γ, h₂.1 γ],
    fun lam mu ↦ by rw [ellipticSlash_add_fn, h₁.2 lam mu, h₂.2 lam mu]⟩

/-- Closure of `IsJacobiSlashInvariant` under negation
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem IsJacobiSlashInvariant.neg {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) :
    IsJacobiSlashInvariant k m (-φ) :=
  ⟨fun γ ↦ by rw [modularSlash_neg, h.1 γ],
    fun lam mu ↦ by rw [ellipticSlash_neg_fn, h.2 lam mu]⟩

/-- Closure of `IsJacobiSlashInvariant` under subtraction
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem IsJacobiSlashInvariant.sub {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiSlashInvariant k m φ₁) (h₂ : IsJacobiSlashInvariant k m φ₂) :
    IsJacobiSlashInvariant k m (φ₁ - φ₂) :=
  ⟨fun γ ↦ by rw [modularSlash_sub, h₁.1 γ, h₂.1 γ],
    fun lam mu ↦ by rw [ellipticSlash_sub_fn, h₁.2 lam mu, h₂.2 lam mu]⟩

/-- Closure of `IsJacobiSlashInvariant` under complex scalar multiplication
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem IsJacobiSlashInvariant.smul {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (c : ℂ) :
    IsJacobiSlashInvariant k m (c • φ) :=
  ⟨fun γ ↦ by rw [modularSlash_smul, h.1 γ],
    fun lam mu ↦ by rw [ellipticSlash_smul, h.2 lam mu]⟩

/-- Bigraded multiplicativity of `IsJacobiSlashInvariant`
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem IsJacobiSlashInvariant.mul {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiSlashInvariant k₁ m₁ φ₁) (h₂ : IsJacobiSlashInvariant k₂ m₂ φ₂) :
    IsJacobiSlashInvariant (k₁ + k₂) (m₁ + m₂) (φ₁ * φ₂) := by
  refine ⟨fun γ ↦ ?_, fun lam mu ↦ ?_⟩
  · rw [Nat.cast_add, modularSlash_graded_mul, h₁.1 γ, h₂.1 γ]
  · rw [Nat.cast_add, ellipticSlash_graded_mul, h₁.2 lam mu, h₂.2 lam mu]

/-- Pointwise characterization of modular slash invariance $\varphi \mid_{k, m} \gamma = \varphi$
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem modularSlash_eq_self_iff (k m : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) :
    modularSlash k m γ φ = φ ↔
      ∀ (τ : ℍ) (z : ℂ),
        φ (γ • τ) (z / ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) =
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 /
              ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) * φ τ z := by
  constructor
  · intro h τ z
    have hτz := congrFun (congrFun h τ) z
    rw [modularSlash_apply] at hτz
    set J : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
    have hJ : J ≠ 0 := sl_denom_ne_zero γ τ
    have hpow : J ^ k * J ^ (-k) = 1 := by
      rw [← zpow_add₀ hJ, add_neg_cancel, zpow_zero]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
          jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) = 1 := by
      rw [jacobiExp_def, ← Complex.exp_add]
      have h0 :
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J +
            2 * (Real.pi : ℂ) * Complex.I * (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    calc φ (γ • τ) (z / J)
        = (J ^ k * J ^ (-k)) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
              jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J)) *
            φ (γ • τ) (z / J) := by
          rw [hpow, hexp, one_mul, one_mul]
      _ = J ^ k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
            (J ^ (-k) * jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
              φ (γ • τ) (z / J)) := by
          ring
      _ = J ^ k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
            φ τ z := by
          rw [hτz]
  · intro h
    ext τ z
    rw [modularSlash_apply, h τ z]
    set J : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
    have hJ : J ≠ 0 := sl_denom_ne_zero γ τ
    have hpow : J ^ (-k) * J ^ k = 1 := by
      rw [← zpow_add₀ hJ, neg_add_cancel, zpow_zero]
    have hexp :
        jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) =
          1 := by
      rw [jacobiExp_def, ← Complex.exp_add]
      have h0 :
          2 * (Real.pi : ℂ) * Complex.I * (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) +
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    calc J ^ (-k) * jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
          (J ^ k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
            φ τ z)
        = (J ^ (-k) * J ^ k) *
            (jacobiExp (-(m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / J)) *
            φ τ z := by
          ring
      _ = φ τ z := by
          rw [hpow, hexp, one_mul, one_mul]

/-- Pointwise characterization of elliptic slash invariance
$\varphi \mid_m [\lambda, \mu] = \varphi$ (`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem ellipticSlash_eq_self_iff (m lam mu : ℤ) (φ : ℍ → ℂ → ℂ) :
    ellipticSlash m lam mu φ = φ ↔
      ∀ (τ : ℍ) (z : ℂ),
        φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z := by
  constructor
  · intro h τ z
    have hτz := congrFun (congrFun h τ) z
    rw [ellipticSlash_apply] at hτz
    have hexp :
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
          jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) = 1 := by
      rw [jacobiExp_def, ← Complex.exp_add]
      have h0 :
          -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    calc φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))
        = (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
            jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))) *
            φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) := by
          rw [hexp, one_mul]
      _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
            (jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
              φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))) := by
          ring
      _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z := by
          rw [hτz]
  · intro h
    ext τ z
    rw [ellipticSlash_apply, h τ z]
    have hexp :
        jacobiExp ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) = 1 := by
      rw [jacobiExp_def, ← Complex.exp_add]
      have h0 :
          2 * (Real.pi : ℂ) * Complex.I *
              ((m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) +
            -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    rw [← mul_assoc, hexp, one_mul]

/-- Equivalence between `IsJacobiSlashInvariant k m φ` and the pointwise modular and elliptic
transformation identities (`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem isJacobiSlashInvariant_iff_transforms (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsJacobiSlashInvariant k m φ ↔
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ),
        φ (γ • τ) (z / ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) =
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 /
              ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) * φ τ z) ∧
      (∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
        φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z) := by
  rw [isJacobiSlashInvariant_iff]
  refine and_congr ?_ ?_
  · refine forall_congr' fun γ ↦ ?_
    simpa using modularSlash_eq_self_iff k (m : ℤ) γ φ
  · refine forall_congr' fun lam ↦ forall_congr' fun mu ↦ ?_
    simpa using ellipticSlash_eq_self_iff (m : ℤ) lam mu φ

/-- Exact equivalence of `TauCeti.IsWeakJacobiForm k m φ` with holomorphicity,
`IsJacobiSlashInvariant k m φ`, and existence of a convergent weak Jacobi expansion
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem isWeakJacobiForm_iff_isJacobiSlashInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    TauCeti.IsWeakJacobiForm k m φ ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z)
        {τ : ℂ | 0 < τ.im}) ∧
      (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧
      IsJacobiSlashInvariant k m φ ∧
      (∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion φ c) := by
  rw [isJacobiSlashInvariant_iff_transforms]
  constructor
  · rintro ⟨hτ, hz, hmod, hell, hexp⟩
    exact ⟨hτ, hz, ⟨hmod, hell⟩, hexp⟩
  · rintro ⟨hτ, hz, ⟨hmod, hell⟩, hexp⟩
    exact ⟨hτ, hz, hmod, hell, hexp⟩

/-- Every weak Jacobi form of weight $k$ and index $m$ satisfies `IsJacobiSlashInvariant k m`
(`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem IsJacobiSlashInvariant.of_isWeakJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) :
    IsJacobiSlashInvariant k m φ :=
  ((isWeakJacobiForm_iff_isJacobiSlashInvariant k m φ).mp h).2.2.1

/-- The Eichler–Zagier generator $\varphi_{0, 1}$ (`TauCeti.jacobiPhiZero`) is Jacobi
slash-invariant of weight $0$ and index $1$ (`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem isJacobiSlashInvariant_jacobiPhiZero :
    IsJacobiSlashInvariant 0 1 TauCeti.jacobiPhiZero := by
  have hwk : TauCeti.IsWeakJacobiForm 0 1 TauCeti.jacobiPhiZero :=
    (TauCeti.isWeakJacobiForm_zero_iff 1 TauCeti.jacobiPhiZero).mpr
      TauCeti.isWeakJacobiFormZero_jacobiPhiZero
  exact IsJacobiSlashInvariant.of_isWeakJacobiForm hwk

/-- The Eichler–Zagier generator $\varphi_{-2, 1}$ (`TauCeti.jacobiPhiNegTwo`) is Jacobi
slash-invariant of weight $-2$ and index $1$ (`\label{prop:jacobi-slash-equiv-witnesses}`). -/
theorem isJacobiSlashInvariant_jacobiPhiNegTwo :
    IsJacobiSlashInvariant (-2) 1 TauCeti.jacobiPhiNegTwo := by
  rw [isJacobiSlashInvariant_iff_transforms]
  exact ⟨TauCeti.jacobiPhiNegTwo_mod, TauCeti.jacobiPhiNegTwo_elliptic⟩

/-- Elliptic parity identity $\varphi(\tau, -z) = (-1)^k \varphi(\tau, z)$ from $-I_2 \in
\mathrm{SL}_2(\mathbb{Z})$, following Eichler–Zagier Ch. I §1 eq. (6)
(`\label{thm:jacobi-parity-origin}`). -/
theorem IsJacobiSlashInvariant.neg_z {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (τ : ℍ) (z : ℂ) :
    φ τ (-z) = (-1 : ℂ) ^ k * φ τ z := by
  have hinv := congrFun (congrFun (h.1 (-1 : SL(2, ℤ))) τ) z
  rw [modularSlash_neg_one_apply] at hinv
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_zpow]
    norm_num
  calc φ τ (-z)
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * φ τ (-z) := by
        rw [hsq, one_mul]
    _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * φ τ (-z)) := by
        ring
    _ = (-1 : ℂ) ^ k * φ τ z := by
        rw [hinv]

/-- Even-weight Jacobi slash-invariant functions are even in $z$
(`\label{thm:jacobi-parity-origin}`). -/
theorem IsJacobiSlashInvariant.even_z {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (hk : Even k) (τ : ℍ) (z : ℂ) :
    φ τ (-z) = φ τ z := by
  rw [h.neg_z τ z, hk.neg_one_zpow, one_mul]

/-- Odd-weight Jacobi slash-invariant functions are odd in $z$
(`\label{thm:jacobi-parity-origin}`). -/
theorem IsJacobiSlashInvariant.odd_z {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (hk : Odd k) (τ : ℍ) (z : ℂ) :
    φ τ (-z) = -φ τ z := by
  rw [h.neg_z τ z, hk.neg_one_zpow, neg_one_mul]

/-- Every odd-weight Jacobi slash-invariant function vanishes identically along $z = 0$
(`\label{thm:jacobi-parity-origin}`). -/
theorem IsJacobiSlashInvariant.eval_zero_eq_zero_of_odd {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (hk : Odd k) (τ : ℍ) :
    φ τ 0 = 0 := by
  have hodd := h.odd_z hk τ 0
  rw [neg_zero] at hodd
  linear_combination hodd / 2

/-- `evalAtZero` intertwines `modularSlash k m γ` with the classical weight-$k$ modular slash
operator `∣[k] γ` (`\label{thm:jacobi-parity-origin}`). -/
theorem evalAtZero_modularSlash (k m : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) :
    evalAtZero (modularSlash k m γ φ) = (evalAtZero φ) ∣[k] γ := by
  ext τ
  rw [evalAtZero_apply, modularSlash_apply, ModularForm.SL_slash_apply, evalAtZero_apply,
    denom_eq_entry]
  simp only [sq, mul_zero, zero_div, jacobiExp_zero, mul_one]
  ring

/-- If $\varphi$ is Jacobi slash-invariant of weight $k$ and index $m$, then `evalAtZero φ` is
weight-$k$ slash-invariant under $\mathrm{SL}_2(\mathbb{Z})$
(`\label{thm:jacobi-parity-origin}`). -/
theorem IsJacobiSlashInvariant.evalAtZero_slash_eq {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (γ : SL(2, ℤ)) :
    (evalAtZero φ) ∣[k] γ = evalAtZero φ := by
  rw [← evalAtZero_modularSlash k (m : ℤ) γ φ, h.1 γ]

/-- Classical weight-$k$ $\mathrm{SL}_2(\mathbb{Z})$ automorphy of $\tau \mapsto \varphi(\tau, 0)$
(Eichler–Zagier Theorem 1.1, `\label{thm:jacobi-parity-origin}`). -/
theorem IsJacobiSlashInvariant.evalAtZero_smul {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiSlashInvariant k m φ) (γ : SL(2, ℤ)) (τ : ℍ) :
    evalAtZero φ (γ • τ) =
      ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k * evalAtZero φ τ := by
  have hslash := congrFun (h.evalAtZero_slash_eq γ) τ
  exact (ModularForm.slash_action_eq'_iff k (evalAtZero φ) γ τ).mp hslash

/-- Holomorphicity on $\mathbb{H}$ of `evalAtZero φ` for any weak Jacobi form $\varphi$
(`\label{thm:jacobi-parity-origin}`). -/
theorem evalAtZero_mdifferentiable_of_isWeakJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (evalAtZero φ) := by
  have hiff := (isWeakJacobiForm_iff_isJacobiSlashInvariant k m φ).mp h
  exact UpperHalfPlane.mdifferentiable_iff.mpr (hiff.1 0)

/-- Boundedness at $i\infty$ of `evalAtZero φ` for any weak Jacobi form $\varphi$
(`\label{thm:jacobi-parity-origin}`). -/
theorem evalAtZero_isBoundedAtImInfty_of_isWeakJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) :
    UpperHalfPlane.IsBoundedAtImInfty (evalAtZero φ) := by
  have hiff := (isWeakJacobiForm_iff_isJacobiSlashInvariant k m φ).mp h
  obtain ⟨coeff, hcoeff⟩ := hiff.2.2.2
  obtain ⟨f, _, hq⟩ := (TauCeti.isWeakJacobiExpansion_iff φ coeff).mp hcoeff
  have hq0 : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ f n 0 • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n)
        (evalAtZero φ τ) := by
    intro τ
    simpa [smul_eq_mul, evalAtZero_apply] using hq τ 0
  have htend : Tendsto (evalAtZero φ) UpperHalfPlane.atImInfty (𝓝 (f 0 0)) :=
    UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos hq0
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : {τ : ℍ | ‖evalAtZero φ τ‖ < ‖f 0 0‖ + 1} ∈ UpperHalfPlane.atImInfty :=
    htend.norm.eventually (gt_mem_nhds (by linarith [norm_nonneg (f 0 0)]))
  rw [UpperHalfPlane.atImInfty_mem] at hev
  obtain ⟨A, hA⟩ := hev
  exact ⟨‖f 0 0‖ + 1, A, fun τ hτ ↦ (hA τ hτ).le⟩

/-- Origin specialization lifts any holomorphic weak Jacobi form of weight $k$ and index $m$ to a
level-$1$ holomorphic modular form in $M_k(\mathrm{SL}_2(\mathbb{Z}))$
(Eichler–Zagier Theorem 1.1, `\label{thm:jacobi-parity-origin}`). -/
def evalAtZeroModularForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) :
    ModularForm (CongruenceSubgroup.Gamma 1) k where
  toFun := evalAtZero φ
  slash_action_eq' := fun γ hγ ↦ by
    rw [CongruenceSubgroup.Gamma_one_coe_eq_SL] at hγ
    obtain ⟨γ', rfl⟩ := hγ
    exact (IsJacobiSlashInvariant.of_isWeakJacobiForm h).evalAtZero_slash_eq γ'
  holo' := evalAtZero_mdifferentiable_of_isWeakJacobiForm h
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [CongruenceSubgroup.Gamma_one_coe_eq_SL] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hslash : (evalAtZero φ) ∣[k] γ = evalAtZero φ :=
      (IsJacobiSlashInvariant.of_isWeakJacobiForm h).evalAtZero_slash_eq γ
    rw [hslash]
    exact evalAtZero_isBoundedAtImInfty_of_isWeakJacobiForm h

/-- Coercion of `evalAtZeroModularForm h` to `ℍ → ℂ` is `evalAtZero φ`
(`\label{thm:jacobi-parity-origin}`). -/
@[simp] theorem coe_evalAtZeroModularForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) :
    (evalAtZeroModularForm h : ℍ → ℂ) = evalAtZero φ :=
  rfl

/-- Pointwise evaluation of `evalAtZeroModularForm h` (`\label{thm:jacobi-parity-origin}`). -/
theorem evalAtZeroModularForm_apply {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) (τ : ℍ) :
    evalAtZeroModularForm h τ = φ τ 0 :=
  rfl

/-- `evalAtZeroModularForm h` vanishes identically whenever the weight $k$ is odd
(`\label{thm:jacobi-parity-origin}`). -/
theorem evalAtZeroModularForm_eq_zero_of_odd {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) (hk : Odd k) :
    evalAtZeroModularForm h = 0 := by
  ext τ
  exact (IsJacobiSlashInvariant.of_isWeakJacobiForm h).eval_zero_eq_zero_of_odd hk τ

/-- Concrete witness: `evalAtZero` vanishes identically on $\varphi_{-2, 1}$
(`\label{thm:jacobi-parity-origin}`). -/
@[simp] theorem evalAtZero_jacobiPhiNegTwo :
    evalAtZero TauCeti.jacobiPhiNegTwo = 0 := by
  ext τ
  exact TauCeti.jacobiPhiNegTwo_zero τ

/-- Concrete witness: `evalAtZero` evaluates identically to `12` on $\varphi_{0, 1}$
(`\label{thm:jacobi-parity-origin}`). -/
@[simp] theorem evalAtZero_jacobiPhiZero :
    evalAtZero TauCeti.jacobiPhiZero = fun _ ↦ 12 := by
  ext τ
  exact TauCeti.jacobiPhiZero_zero τ

/-! ### 5. Sharpness of Right-Action Order and Exponential Sign at `S * T` -/

private lemma ST_row_one_entries :
    ((ModularGroup.S * ModularGroup.T).1 1 0 = 1) ∧
      ((ModularGroup.S * ModularGroup.T).1 1 1 = 1) := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

/-- Sharpness of right-action composition order at $S T \in \mathrm{SL}_2(\mathbb{Z})$ for $m = 1$:
reversing composition order from $(\varphi \mid_{0, 1} S) \mid_{0, 1} T$ to
$(\varphi \mid_{0, 1} T) \mid_{0, 1} S$ fails associativity on the constant function $1$
(`\label{prop:jacobi-slash-sharpness}`). -/
theorem modularSlash_not_left_mul_ST :
    modularSlash 0 1 (ModularGroup.S * ModularGroup.T) (fun _ _ ↦ 1) ≠
      modularSlash 0 1 ModularGroup.S
        (modularSlash 0 1 ModularGroup.T (fun _ _ ↦ 1)) := by
  intro h
  have hval := congrArg norm (congrFun (congrFun h UpperHalfPlane.I) 1)
  obtain ⟨hST10, hST11⟩ := ST_row_one_entries
  have hT : modularSlash 0 1 ModularGroup.T (fun _ _ ↦ (1 : ℂ)) = fun _ _ ↦ 1 := by
    ext τ z
    rw [modularSlash_T_apply]
  rw [hT, modularSlash_apply, modularSlash_S_apply, hST10, hST11] at hval
  simp only [UpperHalfPlane.coe_I, Int.cast_one, neg_zero, zpow_zero, one_mul, one_pow,
    mul_one] at hval
  have hre_lhs :
      (2 * (Real.pi : ℂ) * Complex.I * (-1 / (Complex.I + 1))).re = -Real.pi := by
    have hdiv : (-1 : ℂ) / (Complex.I + 1) = (-1 + Complex.I) / 2 := by
      have hne : (Complex.I + 1 : ℂ) ≠ 0 := by
        intro hc
        have him := congrArg Complex.im hc
        simp at him
      field_simp [hne]
      linear_combination -Complex.I_sq
    rw [hdiv]
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * ((-1 + Complex.I) / 2) =
        -(Real.pi : ℂ) - (Real.pi : ℂ) * Complex.I := by
      linear_combination (Real.pi : ℂ) * Complex.I_sq
    rw [hmul]
    simp
  have hre_rhs :
      (2 * (Real.pi : ℂ) * Complex.I * (-1 / Complex.I)).re = -2 * Real.pi := by
    have hdiv : (-1 : ℂ) / Complex.I = Complex.I := by
      field_simp [Complex.I_ne_zero]
      exact Complex.I_sq.symm
    rw [hdiv]
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * Complex.I = (-2 * Real.pi : ℝ) := by
      push_cast
      linear_combination 2 * (Real.pi : ℂ) * Complex.I_sq
    rw [hmul, Complex.ofReal_re]
  rw [jacobiExp_def, jacobiExp_def, Complex.norm_exp, Complex.norm_exp, hre_lhs, hre_rhs,
    Real.exp_eq_exp] at hval
  linarith [Real.pi_pos]

/-- Sharpness of the $-m$ sign in `modularSlash` at $S T \in \mathrm{SL}_2(\mathbb{Z})$ for index
$m = 1$: flipping $-m$ to $+m$ in the modular slash exponential (i.e. `modularSlash 0 (-1)`) while
retaining index $m = 1$ in `ellipticSlash` breaks the modular–elliptic intertwining law at
$\gamma = S T$ and $(\lambda', \mu') = (0, 1)$ (`\label{prop:jacobi-slash-sharpness}`). -/
theorem modularSlash_sign_flip_not_intertwine_ST :
    ellipticSlash 1
        (0 * (ModularGroup.S * ModularGroup.T).1 0 0 +
          1 * (ModularGroup.S * ModularGroup.T).1 1 0)
        (0 * (ModularGroup.S * ModularGroup.T).1 0 1 +
          1 * (ModularGroup.S * ModularGroup.T).1 1 1)
        (modularSlash 0 (-1) (ModularGroup.S * ModularGroup.T) (fun _ _ ↦ 1)) ≠
      modularSlash 0 (-1) (ModularGroup.S * ModularGroup.T)
        (ellipticSlash 1 0 1 (fun _ _ ↦ 1)) := by
  intro h
  have hval := congrArg norm (congrFun (congrFun h UpperHalfPlane.I) 0)
  obtain ⟨hST10, hST11⟩ := ST_row_one_entries
  rw [hST10, hST11] at hval
  simp only [zero_mul, one_mul, zero_add] at hval
  rw [ellipticSlash_apply, modularSlash_apply, modularSlash_apply, ellipticSlash_apply,
    hST10, hST11] at hval
  simp only [UpperHalfPlane.coe_I, Int.cast_one, Int.cast_neg, Int.cast_zero, neg_zero, zpow_zero,
    one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, zero_pow two_ne_zero, zero_div,
    jacobiExp_zero, neg_neg, one_pow] at hval
  have hne : (Complex.I + 1 : ℂ) ≠ 0 := by
    intro hc
    have him := congrArg Complex.im hc
    simp at him
  have hsq : (Complex.I + 1) ^ 2 / (Complex.I + 1) = Complex.I + 1 := by
    rw [sq, mul_div_cancel_right₀ _ hne]
  rw [hsq, ← jacobiExp_add] at hval
  have harg : Complex.I + (Complex.I + 1) = 2 * Complex.I + ((1 : ℤ) : ℂ) := by
    push_cast
    ring
  rw [harg, jacobiExp_add_intCast] at hval
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (2 * Complex.I)).re = -4 * Real.pi := by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (2 * Complex.I) = (-4 * Real.pi : ℝ) := by
      push_cast
      linear_combination 4 * (Real.pi : ℂ) * Complex.I_sq
    rw [hmul, Complex.ofReal_re]
  rw [jacobiExp_def, Complex.norm_exp, hre, norm_one] at hval
  have hlt : Real.exp (-4 * Real.pi) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  exact hlt.ne hval

end JacobiForm

end
