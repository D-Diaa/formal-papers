/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hirota Bilinear Differential Operators

Foundational definitions and algebraic-differential identities for Hirota's bilinear differential
operators over a nontrivially normed field `𝕜` (with exponential phase gauge invariance over `ℂ`):

* One-variable Hirota $D$-operator `HirotaBilinear.hirotaD` of arbitrary order $m \in \mathbb{N}$,
  unfolding equations (`hirotaD_def`, `hirotaD_apply`), and explicit low-order formulas for
  $m = 0, 1, 2, 3$ (`hirotaD_zero`, `hirotaD_one`, `hirotaD_two`, `hirotaD_three`).
* Exchange parity (`hirotaD_swap`), odd-order diagonal vanishing (`hirotaD_one_self`,
  `hirotaD_three_self`, `hirotaD_odd_self`), quadratic second-order self-identity
  (`hirotaD_two_self`), constant-argument reductions (`hirotaD_const_one_right`,
  `hirotaD_const_one_left`), and bilinearity (`hirotaD_add_left`, `hirotaD_add_right`,
  `hirotaD_smul_left`, `hirotaD_smul_right`).
* Mixed two-variable Hirota operators `HirotaBilinear.hirotaDMix` ($D_r D_x$) and
  `HirotaBilinear.hirotaDMix12` ($D_r D_x^2$) with exchange symmetry/skew-symmetry
  (`hirotaDMix_swap`, `hirotaDMix12_swap`).
* Rational logarithmic-derivative formulas expressing the first three derivatives of $g / f$ as
  quotients of Hirota bilinear expressions (`deriv_div_eq_hirotaD`,
  `iteratedDeriv_two_div_eq_hirotaD`, `iteratedDeriv_three_div_eq_hirotaD`).
* Exponential phase gauge invariance for $e^{p x + \eta}$ and $e^{c r + p x + \eta}$
  (`hirotaD_one_exp_mul`, `hirotaD_two_exp_mul`, `hirotaD_three_exp_mul`,
  `hirotaDMix_exp_mul`, `hirotaDMix12_exp_mul`).

All results are proved under standard Lean axioms.

## Main declarations

* `HirotaBilinear.hirotaD`, `HirotaBilinear.hirotaD_def`, `HirotaBilinear.hirotaD_apply`
* `HirotaBilinear.hirotaD_zero`, `HirotaBilinear.hirotaD_one`,
  `HirotaBilinear.hirotaD_two`, `HirotaBilinear.hirotaD_three`
* `HirotaBilinear.hirotaD_swap`, `HirotaBilinear.hirotaD_one_self`,
  `HirotaBilinear.hirotaD_three_self`, `HirotaBilinear.hirotaD_odd_self`,
  `HirotaBilinear.hirotaD_two_self`, `HirotaBilinear.hirotaD_const_one_right`,
  `HirotaBilinear.hirotaD_const_one_left`
* `HirotaBilinear.hirotaD_add_left`, `HirotaBilinear.hirotaD_add_right`,
  `HirotaBilinear.hirotaD_smul_left`, `HirotaBilinear.hirotaD_smul_right`
* `HirotaBilinear.hirotaDMix`, `HirotaBilinear.hirotaDMix_def`,
  `HirotaBilinear.hirotaDMix_apply`, `HirotaBilinear.hirotaDMix_swap`
* `HirotaBilinear.hirotaDMix12`, `HirotaBilinear.hirotaDMix12_def`,
  `HirotaBilinear.hirotaDMix12_apply`, `HirotaBilinear.hirotaDMix12_swap`,
  `HirotaBilinear.hirotaDMix12_self`
* `HirotaBilinear.deriv_div_eq_hirotaD`, `HirotaBilinear.iteratedDeriv_two_div_eq_hirotaD`,
  `HirotaBilinear.iteratedDeriv_three_div_eq_hirotaD`
* `HirotaBilinear.hirotaD_one_exp_mul`, `HirotaBilinear.hirotaD_two_exp_mul`,
  `HirotaBilinear.hirotaD_three_exp_mul`, `HirotaBilinear.hirotaDMix_exp_mul`,
  `HirotaBilinear.hirotaDMix12_exp_mul`

## Source correspondence

* Ryogo Hirota, *The Direct Method in Soliton Theory*, Cambridge Tracts in Mathematics 155,
  Cambridge University Press, 2004 (Chapter 1, Sections 1.2–1.4).
* `\label{def:pde-hirota-d}`: `HirotaBilinear.hirotaD`, `HirotaBilinear.hirotaD_def`,
  `HirotaBilinear.hirotaD_apply`.
* `\label{prop:pde-hirota-low-order}`: `HirotaBilinear.hirotaD_zero`, `HirotaBilinear.hirotaD_one`,
  `HirotaBilinear.hirotaD_two`, `HirotaBilinear.hirotaD_three`.
* `\label{prop:pde-hirota-symmetry-bilinear}`: `HirotaBilinear.hirotaD_swap`,
  `HirotaBilinear.hirotaD_one_self`, `HirotaBilinear.hirotaD_three_self`,
  `HirotaBilinear.hirotaD_odd_self`, `HirotaBilinear.hirotaD_two_self`,
  `HirotaBilinear.hirotaD_const_one_right`, `HirotaBilinear.hirotaD_const_one_left`,
  `HirotaBilinear.hirotaD_add_left`, `HirotaBilinear.hirotaD_add_right`,
  `HirotaBilinear.hirotaD_smul_left`, `HirotaBilinear.hirotaD_smul_right`.
* `\label{def:pde-hirota-mixed}`: `HirotaBilinear.hirotaDMix`, `HirotaBilinear.hirotaDMix12`,
  `HirotaBilinear.hirotaDMix_swap`, `HirotaBilinear.hirotaDMix12_swap`,
  `HirotaBilinear.hirotaDMix12_self`.
* `\label{thm:pde-hirota-quotient-derivs}`: `HirotaBilinear.deriv_div_eq_hirotaD`,
  `HirotaBilinear.iteratedDeriv_two_div_eq_hirotaD`,
  `HirotaBilinear.iteratedDeriv_three_div_eq_hirotaD`.
* `\label{thm:pde-hirota-exp-gauge}`: `HirotaBilinear.hirotaD_one_exp_mul`,
  `HirotaBilinear.hirotaD_two_exp_mul`, `HirotaBilinear.hirotaD_three_exp_mul`,
  `HirotaBilinear.hirotaDMix_exp_mul`, `HirotaBilinear.hirotaDMix12_exp_mul`.
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace HirotaBilinear

/-! ### 1. One-Variable Hirota Bilinear Differential Operator -/

section OneVariable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The one-variable Hirota bilinear differential operator $D_x^m f \cdot g$ of order `m : ℕ`
evaluated at `x : 𝕜`:
$$\sum_{j=0}^{m} (-1)^j \binom{m}{j} (\partial^{m - j} f)(x) \, (\partial^j g)(x).$$ -/
@[expose] def hirotaD (m : ℕ) (f g : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  ∑ j ∈ Finset.range (m + 1),
    ((-1 : 𝕜) ^ j) * (Nat.choose m j : 𝕜) * iteratedDeriv (m - j) f x * iteratedDeriv j g x

/-- Unapplied definitional equation for `HirotaBilinear.hirotaD`. -/
theorem hirotaD_def (m : ℕ) (f g : 𝕜 → 𝕜) :
    hirotaD m f g = fun x ↦ ∑ j ∈ Finset.range (m + 1),
      ((-1 : 𝕜) ^ j) * (Nat.choose m j : 𝕜) * iteratedDeriv (m - j) f x * iteratedDeriv j g x :=
  rfl

@[simp, grind =]
theorem hirotaD_apply (m : ℕ) (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD m f g x = ∑ j ∈ Finset.range (m + 1),
      ((-1 : 𝕜) ^ j) * (Nat.choose m j : 𝕜) * iteratedDeriv (m - j) f x * iteratedDeriv j g x :=
  rfl

/-- Zeroth-order Hirota operator: $D_x^0 f \cdot g = f g$. -/
theorem hirotaD_zero (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 0 f g x = f x * g x := by
  simp

/-- First-order Hirota operator: $D_x f \cdot g = f' g - f g'$. -/
theorem hirotaD_one (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 1 f g x = deriv f x * g x - f x * deriv g x := by
  simp only [hirotaD_apply, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
    iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Second-order Hirota operator: $D_x^2 f \cdot g = f'' g - 2 f' g' + f g''$. -/
theorem hirotaD_two (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 2 f g x =
      iteratedDeriv 2 f x * g x - 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x := by
  simp only [hirotaD_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDeriv_zero, iteratedDeriv_one]
  norm_num [Nat.choose]
  ring

/-- Third-order Hirota operator:
$D_x^3 f \cdot g = f''' g - 3 f'' g' + 3 f' g'' - f g'''$. -/
theorem hirotaD_three (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 3 f g x =
      iteratedDeriv 3 f x * g x - 3 * iteratedDeriv 2 f x * deriv g x +
        3 * deriv f x * iteratedDeriv 2 g x - f x * iteratedDeriv 3 g x := by
  simp only [hirotaD_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDeriv_zero, iteratedDeriv_one]
  norm_num [Nat.choose]
  ring

/-! ### 2. Parity, Diagonal Identities, and Bilinearity -/

private lemma neg_one_pow_sub {m j : ℕ} (hj : j ≤ m) :
    (-1 : 𝕜) ^ (m - j) = (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ j := by
  have h1 : (-1 : 𝕜) ^ m = (-1 : 𝕜) ^ (m - j) * (-1 : 𝕜) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h2 : (-1 : 𝕜) ^ j * (-1 : 𝕜) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc
    (-1 : 𝕜) ^ (m - j) = (-1 : 𝕜) ^ (m - j) * ((-1 : 𝕜) ^ j * (-1 : 𝕜) ^ j) := by rw [h2, mul_one]
    _ = ((-1 : 𝕜) ^ (m - j) * (-1 : 𝕜) ^ j) * (-1 : 𝕜) ^ j := by ring
    _ = (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ j := by rw [← h1]

/-- Exchanging the two arguments of `hirotaD m` multiplies the result by `(-1) ^ m`. -/
theorem hirotaD_swap (m : ℕ) (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD m g f x = (-1 : 𝕜) ^ m * hirotaD m f g x := by
  simp only [hirotaD_apply, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  rw [hsub, Nat.sub_sub_self hjm, Nat.choose_symm hjm, neg_one_pow_sub hjm]
  ring

/-- First-order diagonal vanishing: $D_x f \cdot f = 0$. -/
theorem hirotaD_one_self (f : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 1 f f x = 0 := by
  rw [hirotaD_one]
  ring

/-- Third-order diagonal vanishing: $D_x^3 f \cdot f = 0$. -/
theorem hirotaD_three_self (f : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 3 f f x = 0 := by
  rw [hirotaD_three]
  ring

/-- General odd-order diagonal vanishing $D_x^{2k+1} f \cdot f = 0$ when $2 \ne 0$ in `𝕜`. -/
theorem hirotaD_odd_self (h2 : (2 : 𝕜) ≠ 0) (k : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD (2 * k + 1) f f x = 0 := by
  have hswap := hirotaD_swap (2 * k + 1) f f x
  have hp : (-1 : 𝕜) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    simp
  rw [hp] at hswap
  have htwo : (2 : 𝕜) * hirotaD (2 * k + 1) f f x = 0 := by
    linear_combination hswap
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- Second-order diagonal identity: $D_x^2 f \cdot f = 2 (f'' f - (f')^2)$. -/
theorem hirotaD_two_self (f : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD 2 f f x = 2 * (iteratedDeriv 2 f x * f x - deriv f x ^ 2) := by
  rw [hirotaD_two]
  ring

/-- Constant-one right reduction: $D_x^m f \cdot 1 = \partial^m f$. -/
theorem hirotaD_const_one_right (m : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD m f (fun _ ↦ 1) x = iteratedDeriv m f x := by
  simp only [hirotaD_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp [iteratedDeriv_const, hj0]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

/-- Constant-one left reduction: $D_x^m 1 \cdot g = (-1)^m \partial^m g$. -/
theorem hirotaD_const_one_left (m : ℕ) (g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD m (fun _ ↦ 1) g x = (-1 : 𝕜) ^ m * iteratedDeriv m g x := by
  rw [hirotaD_swap, hirotaD_const_one_right]

/-- Additivity of `hirotaD m` in the first argument under $C^m$ regularity at `x`. -/
theorem hirotaD_add_left (m : ℕ) {f₁ f₂ : 𝕜 → 𝕜} (g : 𝕜 → 𝕜) {x : 𝕜}
    (hf₁ : ContDiffAt 𝕜 m f₁ x) (hf₂ : ContDiffAt 𝕜 m f₂ x) :
    hirotaD m (fun y ↦ f₁ y + f₂ y) g x = hirotaD m f₁ g x + hirotaD m f₂ g x := by
  simp only [hirotaD_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : ((m - j : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le m j
  rw [iteratedDeriv_fun_add (hf₁.of_le hle) (hf₂.of_le hle)]
  ring

/-- Additivity of `hirotaD m` in the second argument under $C^m$ regularity at `x`. -/
theorem hirotaD_add_right (m : ℕ) (f : 𝕜 → 𝕜) {g₁ g₂ : 𝕜 → 𝕜} {x : 𝕜}
    (hg₁ : ContDiffAt 𝕜 m g₁ x) (hg₂ : ContDiffAt 𝕜 m g₂ x) :
    hirotaD m f (fun y ↦ g₁ y + g₂ y) x = hirotaD m f g₁ x + hirotaD m f g₂ x := by
  rw [hirotaD_swap, hirotaD_add_left m f hg₁ hg₂, mul_add, ← hirotaD_swap, ← hirotaD_swap]

/-- Scalar homogeneity of `hirotaD m` in the first argument. -/
theorem hirotaD_smul_left (m : ℕ) (c : 𝕜) (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD m (fun y ↦ c * f y) g x = c * hirotaD m f g x := by
  simp only [hirotaD_apply, Finset.mul_sum, iteratedDeriv_const_mul_field]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `hirotaD m` in the second argument. -/
theorem hirotaD_smul_right (m : ℕ) (c : 𝕜) (f g : 𝕜 → 𝕜) (x : 𝕜) :
    hirotaD m f (fun y ↦ c * g y) x = c * hirotaD m f g x := by
  simp only [hirotaD_apply, Finset.mul_sum, iteratedDeriv_const_mul_field]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Mixed Two-Variable Hirota Operators -/

/-- The mixed first-order two-variable Hirota bilinear differential operator
$$D_r D_x f \cdot g = f_{rx} g - f_r g_x - f_x g_r + f g_{rx}$$
evaluated at `(r, x) : 𝕜 × 𝕜`. -/
@[expose] def hirotaDMix (f g : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) : 𝕜 :=
  deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r * g r x -
    deriv (fun r' ↦ f r' x) r * deriv (fun x' ↦ g r x') x -
    deriv (fun x' ↦ f r x') x * deriv (fun r' ↦ g r' x) r +
    f r x * deriv (fun r' ↦ deriv (fun x' ↦ g r' x') x) r

/-- Unapplied definitional equation for `HirotaBilinear.hirotaDMix`. -/
theorem hirotaDMix_def (f g : 𝕜 → 𝕜 → 𝕜) :
    hirotaDMix f g = fun r x ↦
      deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r * g r x -
        deriv (fun r' ↦ f r' x) r * deriv (fun x' ↦ g r x') x -
        deriv (fun x' ↦ f r x') x * deriv (fun r' ↦ g r' x) r +
        f r x * deriv (fun r' ↦ deriv (fun x' ↦ g r' x') x) r :=
  rfl

@[simp, grind =]
theorem hirotaDMix_apply (f g : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) :
    hirotaDMix f g r x =
      deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r * g r x -
        deriv (fun r' ↦ f r' x) r * deriv (fun x' ↦ g r x') x -
        deriv (fun x' ↦ f r x') x * deriv (fun r' ↦ g r' x) r +
        f r x * deriv (fun r' ↦ deriv (fun x' ↦ g r' x') x) r :=
  rfl

/-- Symmetry of the mixed operator $D_r D_x$ under exchanging arguments. -/
theorem hirotaDMix_swap (f g : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) :
    hirotaDMix g f r x = hirotaDMix f g r x := by
  simp only [hirotaDMix_apply]
  ring

/-- The mixed third-order two-variable Hirota bilinear differential operator
$$D_r D_x^2 f \cdot g
  = f_{rxx} g - 2 f_{rx} g_x + f_r g_{xx} - f_{xx} g_r + 2 f_x g_{rx} - f g_{rxx}$$
evaluated at `(r, x) : 𝕜 × 𝕜`. -/
@[expose] def hirotaDMix12 (f g : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) : 𝕜 :=
  deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r * g r x -
    2 * deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r * deriv (fun x' ↦ g r x') x +
    deriv (fun r' ↦ f r' x) r * iteratedDeriv 2 (fun x' ↦ g r x') x -
    iteratedDeriv 2 (fun x' ↦ f r x') x * deriv (fun r' ↦ g r' x) r +
    2 * deriv (fun x' ↦ f r x') x * deriv (fun r' ↦ deriv (fun x' ↦ g r' x') x) r -
    f r x * deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ g r' x') x) r

/-- Unapplied definitional equation for `HirotaBilinear.hirotaDMix12`. -/
theorem hirotaDMix12_def (f g : 𝕜 → 𝕜 → 𝕜) :
    hirotaDMix12 f g = fun r x ↦
      deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r * g r x -
        2 * deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r * deriv (fun x' ↦ g r x') x +
        deriv (fun r' ↦ f r' x) r * iteratedDeriv 2 (fun x' ↦ g r x') x -
        iteratedDeriv 2 (fun x' ↦ f r x') x * deriv (fun r' ↦ g r' x) r +
        2 * deriv (fun x' ↦ f r x') x * deriv (fun r' ↦ deriv (fun x' ↦ g r' x') x) r -
        f r x * deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ g r' x') x) r :=
  rfl

@[simp, grind =]
theorem hirotaDMix12_apply (f g : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) :
    hirotaDMix12 f g r x =
      deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r * g r x -
        2 * deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r * deriv (fun x' ↦ g r x') x +
        deriv (fun r' ↦ f r' x) r * iteratedDeriv 2 (fun x' ↦ g r x') x -
        iteratedDeriv 2 (fun x' ↦ f r x') x * deriv (fun r' ↦ g r' x) r +
        2 * deriv (fun x' ↦ f r x') x * deriv (fun r' ↦ deriv (fun x' ↦ g r' x') x) r -
        f r x * deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ g r' x') x) r :=
  rfl

/-- Skew-symmetry of the mixed operator $D_r D_x^2$ under exchanging arguments. -/
theorem hirotaDMix12_swap (f g : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) :
    hirotaDMix12 g f r x = - hirotaDMix12 f g r x := by
  simp only [hirotaDMix12_apply]
  ring

/-- Diagonal vanishing of $D_r D_x^2 f \cdot f = 0$. -/
theorem hirotaDMix12_self (f : 𝕜 → 𝕜 → 𝕜) (r x : 𝕜) :
    hirotaDMix12 f f r x = 0 := by
  simp only [hirotaDMix12_apply]
  ring

/-! ### 4. Quotient Logarithmic-Derivative Formulas -/

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {m : ℕ} {n : WithTop ℕ∞}
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hmn : (m : WithTop ℕ∞) < n) :
    DifferentiableAt 𝕜 (iteratedDeriv m f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv 𝕜 (Fin m) 𝕜).symm.differentiableAt).comp x
    (hf.differentiableAt_iteratedFDeriv hmn)

private lemma differentiableAt_deriv_of_contDiffAt_two {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 2 f x) :
    DifferentiableAt 𝕜 (deriv f) x := by
  rw [← iteratedDeriv_one]
  exact differentiableAt_iteratedDeriv_of_contDiffAt hf (by decide)

private lemma differentiableAt_iteratedDeriv_two_of_contDiffAt_three {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 3 f x) :
    DifferentiableAt 𝕜 (iteratedDeriv 2 f) x :=
  differentiableAt_iteratedDeriv_of_contDiffAt hf (by decide)

/-- First derivative of a quotient expressed via the first-order Hirota operator:
$(g / f)'(x) = (D_x g \cdot f)(x) / f(x)^2$. -/
theorem deriv_div_eq_hirotaD {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (hf : DifferentiableAt 𝕜 f x) (hfx : f x ≠ 0) :
    deriv (fun y ↦ g y / f y) x = hirotaD 1 g f x / f x ^ 2 := by
  rw [deriv_fun_div hg hf hfx, hirotaD_one]

/-- Second derivative of a quotient expressed via second-order Hirota operators:
$(g / f)''(x) = (D_x^2 g \cdot f)(x) / f(x)^2 - g(x) (D_x^2 f \cdot f)(x) / f(x)^3$. -/
theorem iteratedDeriv_two_div_eq_hirotaD {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 2 g x) (hf : ContDiffAt 𝕜 2 f x) (hfx : f x ≠ 0) :
    iteratedDeriv 2 (fun y ↦ g y / f y) x =
      hirotaD 2 g f x / f x ^ 2 - g x * hirotaD 2 f f x / f x ^ 3 := by
  have hev :
      deriv (fun y ↦ g y / f y) =ᶠ[𝓝 x] fun y ↦ (deriv g y * f y - g y * deriv f y) / f y ^ 2 := by
    filter_upwards [hg.eventually (by decide), hf.eventually (by decide),
      hf.continuousAt.eventually_ne hfx] with y hgy hfy hfy0
    rw [deriv_div_eq_hirotaD (hgy.differentiableAt (by decide))
      (hfy.differentiableAt (by decide)) hfy0, hirotaD_one]
  have h1 : iteratedDeriv 2 (fun y ↦ g y / f y) x =
      deriv (fun y ↦ (deriv g y * f y - g y * deriv f y) / f y ^ 2) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hev.deriv_eq
  have hg0 : DifferentiableAt 𝕜 g x := hg.differentiableAt (by decide)
  have hf0 : DifferentiableAt 𝕜 f x := hf.differentiableAt (by decide)
  have hg1 : DifferentiableAt 𝕜 (deriv g) x := differentiableAt_deriv_of_contDiffAt_two hg
  have hf1 : DifferentiableAt 𝕜 (deriv f) x := differentiableAt_deriv_of_contDiffAt_two hf
  have hnum : DifferentiableAt 𝕜 (fun y ↦ deriv g y * f y - g y * deriv f y) x :=
    (hg1.mul hf0).sub (hg0.mul hf1)
  have hden : DifferentiableAt 𝕜 (fun y ↦ f y ^ 2) x := hf0.pow 2
  have hden0 : f x ^ 2 ≠ 0 := pow_ne_zero 2 hfx
  rw [h1, deriv_fun_div hnum hden hden0, deriv_fun_sub (hg1.fun_mul hf0) (hg0.fun_mul hf1),
    deriv_fun_mul hg1 hf0, deriv_fun_mul hg0 hf1, deriv_fun_pow hf0 2]
  have hg2 : deriv (deriv g) x = iteratedDeriv 2 g x := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)]
  have hf2 : deriv (deriv f) x = iteratedDeriv 2 f x := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)]
  rw [hg2, hf2, hirotaD_two, hirotaD_two_self]
  norm_num
  field_simp [hfx]
  ring

private lemma hasDerivAt_hirotaD_two {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 3 g x) (hf : ContDiffAt 𝕜 3 f x) :
    HasDerivAt (fun y ↦ hirotaD 2 g f y)
      (iteratedDeriv 3 g x * f x - iteratedDeriv 2 g x * deriv f x -
        deriv g x * iteratedDeriv 2 f x + g x * iteratedDeriv 3 f x) x := by
  have hg0 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by decide)).hasDerivAt
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two (hg.of_le (by decide))).hasDerivAt
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two (hf.of_le (by decide))).hasDerivAt
  have hg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (differentiableAt_iteratedDeriv_two_of_contDiffAt_three hg).hasDerivAt
  have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (differentiableAt_iteratedDeriv_two_of_contDiffAt_three hf).hasDerivAt
  have heq : (fun y ↦ hirotaD 2 g f y) = fun y ↦
      iteratedDeriv 2 g y * f y - 2 * deriv g y * deriv f y +
        g y * iteratedDeriv 2 f y := by
    ext y
    exact hirotaD_two g f y
  rw [heq]
  have hcomb := ((hg2.fun_mul hf0).fun_sub ((hg1.const_mul 2).fun_mul hf1)).fun_add
    (hg0.fun_mul hf2)
  convert hcomb using 1
  ring

/-- Third derivative of a quotient expressed via Hirota operators of orders $1, 2, 3$:
$(g / f)'''(x) = (D_x^3 g \cdot f)(x) / f(x)^2
  - 3 (D_x g \cdot f)(x) (D_x^2 f \cdot f)(x) / f(x)^4$. -/
theorem iteratedDeriv_three_div_eq_hirotaD {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 3 g x) (hf : ContDiffAt 𝕜 3 f x) (hfx : f x ≠ 0) :
    iteratedDeriv 3 (fun y ↦ g y / f y) x =
      hirotaD 3 g f x / f x ^ 2 - 3 * hirotaD 1 g f x * hirotaD 2 f f x / f x ^ 4 := by
  have hev : iteratedDeriv 2 (fun y ↦ g y / f y) =ᶠ[𝓝 x]
      fun y ↦ hirotaD 2 g f y / f y ^ 2 - g y * hirotaD 2 f f y / f y ^ 3 := by
    filter_upwards [hg.eventually (by decide), hf.eventually (by decide),
      hf.continuousAt.eventually_ne hfx] with y hgy hfy hfy0
    exact iteratedDeriv_two_div_eq_hirotaD (hgy.of_le (by decide)) (hfy.of_le (by decide)) hfy0
  have hstep : iteratedDeriv 3 (fun y ↦ g y / f y) x =
      deriv (fun y ↦ hirotaD 2 g f y / f y ^ 2 - g y * hirotaD 2 f f y / f y ^ 3) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact hev.deriv_eq
  have hg0 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by decide)).hasDerivAt
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hd_gf := hasDerivAt_hirotaD_two hg hf
  have hd_ff := hasDerivAt_hirotaD_two hf hf
  have hf2 : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * deriv f x) x := by
    convert hf0.fun_pow 2 using 1
    ring
  have hf3 : HasDerivAt (fun y ↦ f y ^ 3) (3 * f x ^ 2 * deriv f x) x := by
    convert hf0.fun_pow 3 using 1
  have hq1 : HasDerivAt (fun y ↦ hirotaD 2 g f y / f y ^ 2)
      (((iteratedDeriv 3 g x * f x - iteratedDeriv 2 g x * deriv f x -
          deriv g x * iteratedDeriv 2 f x + g x * iteratedDeriv 3 f x) * f x ^ 2 -
        hirotaD 2 g f x * (2 * f x * deriv f x)) / (f x ^ 2) ^ 2) x :=
    hd_gf.fun_div hf2 (pow_ne_zero 2 hfx)
  have hq2 : HasDerivAt (fun y ↦ g y * hirotaD 2 f f y / f y ^ 3)
      (((deriv g x * hirotaD 2 f f x +
          g x * (iteratedDeriv 3 f x * f x - iteratedDeriv 2 f x * deriv f x -
            deriv f x * iteratedDeriv 2 f x + f x * iteratedDeriv 3 f x)) * f x ^ 3 -
        g x * hirotaD 2 f f x * (3 * f x ^ 2 * deriv f x)) / (f x ^ 3) ^ 2) x :=
    (hg0.fun_mul hd_ff).fun_div hf3 (pow_ne_zero 3 hfx)
  rw [hstep, (hq1.fun_sub hq2).deriv, hirotaD_one, hirotaD_two, hirotaD_two_self, hirotaD_three]
  field_simp [hfx]
  ring

end OneVariable

/-! ### 5. Exponential Phase Gauge Invariance -/

section ExponentialGauge

private lemma hasDerivAt_cexp_linear (p η x : ℂ) :
    HasDerivAt (fun y ↦ Complex.exp (p * y + η)) (p * Complex.exp (p * x + η)) x := by
  have hlin : HasDerivAt (fun y ↦ p * y + η) p x := by
    simpa using ((hasDerivAt_id x).const_mul p).add_const η
  simpa [mul_comm] using hlin.cexp

private lemma deriv_cexp_mul (p η : ℂ) {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    deriv (fun y ↦ Complex.exp (p * y + η) * f y) x =
      Complex.exp (p * x + η) * (p * f x + deriv f x) := by
  have h := (hasDerivAt_cexp_linear p η x).fun_mul hf.hasDerivAt
  rw [h.deriv]
  ring

private lemma iteratedDeriv_two_cexp_mul (p η : ℂ) {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ 2 f x) :
    iteratedDeriv 2 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      Complex.exp (p * x + η) * (p ^ 2 * f x + 2 * p * deriv f x + iteratedDeriv 2 f x) := by
  have hev : deriv (fun y ↦ Complex.exp (p * y + η) * f y) =ᶠ[𝓝 x]
      fun y ↦ Complex.exp (p * y + η) * (p * f y + deriv f y) := by
    filter_upwards [hf.eventually (by decide)] with y hfy
    exact deriv_cexp_mul p η (hfy.differentiableAt (by decide))
  have hstep : iteratedDeriv 2 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      deriv (fun y ↦ Complex.exp (p * y + η) * (p * f y + deriv f y)) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hev.deriv_eq
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt
  have hinner : HasDerivAt (fun y ↦ p * f y + deriv f y) (p * deriv f x + iteratedDeriv 2 f x) x :=
    (hf0.const_mul p).fun_add hf1
  rw [hstep, ((hasDerivAt_cexp_linear p η x).fun_mul hinner).deriv]
  ring

private lemma iteratedDeriv_three_cexp_mul (p η : ℂ) {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ 3 f x) :
    iteratedDeriv 3 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      Complex.exp (p * x + η) *
        (p ^ 3 * f x + 3 * p ^ 2 * deriv f x + 3 * p * iteratedDeriv 2 f x +
          iteratedDeriv 3 f x) := by
  have hev : iteratedDeriv 2 (fun y ↦ Complex.exp (p * y + η) * f y) =ᶠ[𝓝 x]
      fun y ↦ Complex.exp (p * y + η) *
        (p ^ 2 * f y + 2 * p * deriv f y + iteratedDeriv 2 f y) := by
    filter_upwards [hf.eventually (by decide)] with y hfy
    exact iteratedDeriv_two_cexp_mul p η (hfy.of_le (by decide))
  have hstep : iteratedDeriv 3 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      deriv (fun y ↦ Complex.exp (p * y + η) *
        (p ^ 2 * f y + 2 * p * deriv f y + iteratedDeriv 2 f y)) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact hev.deriv_eq
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two (hf.of_le (by decide))).hasDerivAt
  have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (differentiableAt_iteratedDeriv_two_of_contDiffAt_three hf).hasDerivAt
  have hinner : HasDerivAt (fun y ↦ p ^ 2 * f y + 2 * p * deriv f y + iteratedDeriv 2 f y)
      (p ^ 2 * deriv f x + 2 * p * iteratedDeriv 2 f x + iteratedDeriv 3 f x) x :=
    ((hf0.const_mul (p ^ 2)).fun_add (hf1.const_mul (2 * p))).fun_add hf2
  rw [hstep, ((hasDerivAt_cexp_linear p η x).fun_mul hinner).deriv]
  ring

/-- First-order exponential phase gauge invariance: multiplying both arguments by
$y \mapsto \exp(p y + \eta)$ pulls out $\exp(p x + \eta)^2$. -/
theorem hirotaD_one_exp_mul (p η : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    hirotaD 1 (fun y ↦ Complex.exp (p * y + η) * f y)
      (fun y ↦ Complex.exp (p * y + η) * g y) x =
      Complex.exp (p * x + η) ^ 2 * hirotaD 1 f g x := by
  rw [hirotaD_one, hirotaD_one, deriv_cexp_mul p η hf, deriv_cexp_mul p η hg]
  ring

/-- Second-order exponential phase gauge invariance: multiplying both arguments by
$y \mapsto \exp(p y + \eta)$ pulls out $\exp(p x + \eta)^2$. -/
theorem hirotaD_two_exp_mul (p η : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 2 f x) (hg : ContDiffAt ℂ 2 g x) :
    hirotaD 2 (fun y ↦ Complex.exp (p * y + η) * f y)
      (fun y ↦ Complex.exp (p * y + η) * g y) x =
      Complex.exp (p * x + η) ^ 2 * hirotaD 2 f g x := by
  rw [hirotaD_two, hirotaD_two,
    deriv_cexp_mul p η (hf.differentiableAt (by decide)),
    deriv_cexp_mul p η (hg.differentiableAt (by decide)),
    iteratedDeriv_two_cexp_mul p η hf,
    iteratedDeriv_two_cexp_mul p η hg]
  ring

/-- Third-order exponential phase gauge invariance: multiplying both arguments by
$y \mapsto \exp(p y + \eta)$ pulls out $\exp(p x + \eta)^2$. -/
theorem hirotaD_three_exp_mul (p η : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 3 f x) (hg : ContDiffAt ℂ 3 g x) :
    hirotaD 3 (fun y ↦ Complex.exp (p * y + η) * f y)
      (fun y ↦ Complex.exp (p * y + η) * g y) x =
      Complex.exp (p * x + η) ^ 2 * hirotaD 3 f g x := by
  rw [hirotaD_three, hirotaD_three,
    deriv_cexp_mul p η (hf.differentiableAt (by decide)),
    deriv_cexp_mul p η (hg.differentiableAt (by decide)),
    iteratedDeriv_two_cexp_mul p η (hf.of_le (by decide)),
    iteratedDeriv_two_cexp_mul p η (hg.of_le (by decide)),
    iteratedDeriv_three_cexp_mul p η hf,
    iteratedDeriv_three_cexp_mul p η hg]
  ring

private lemma contDiffAt_slice_x {k : WithTop ℕ∞} {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ k (Function.uncurry f) (r, x)) :
    ContDiffAt ℂ k (fun x' ↦ f r x') x :=
  hf.comp x ((contDiff_const.prodMk contDiff_id).contDiffAt)

private lemma contDiffAt_slice_r {k : WithTop ℕ∞} {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ k (Function.uncurry f) (r, x)) :
    ContDiffAt ℂ k (fun r' ↦ f r' x) r :=
  hf.comp r ((contDiff_id.prodMk contDiff_const).contDiffAt)

private lemma deriv_slice_x_eq_fderiv {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 1 (Function.uncurry f) (r, x)) :
    deriv (fun x' ↦ f r x') x = fderiv ℂ (Function.uncurry f) (r, x) (0, 1) := by
  have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℂ (Function.uncurry f) (r, x)) (r, x) :=
    (hf.differentiableAt (by decide)).hasFDerivAt
  have h2 : HasDerivAt (fun x' : ℂ ↦ (r, x')) ((0 : ℂ), (1 : ℂ)) x :=
    (hasDerivAt_const x r).prodMk (hasDerivAt_id x)
  exact (h1.comp_hasDerivAt x h2).deriv

private lemma differentiableAt_deriv_slice_x {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x)) :
    DifferentiableAt ℂ (fun r' ↦ deriv (fun x' ↦ f r' x') x) r := by
  have hev : (fun r' ↦ deriv (fun x' ↦ f r' x') x) =ᶠ[𝓝 r]
      fun r' ↦ fderiv ℂ (Function.uncurry f) (r', x) (0, 1) := by
    have hcont : ContinuousAt (fun r' : ℂ ↦ (r', x)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with r' hfr'
    exact deriv_slice_x_eq_fderiv (hfr'.of_le (by decide))
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hfderiv : DifferentiableAt ℂ (fderiv ℂ (Function.uncurry f)) (r, x) :=
    (hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hline : DifferentiableAt ℂ (fun r' : ℂ ↦ (r', x)) r :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have happ : Differentiable ℂ (fun L : (ℂ × ℂ) →L[ℂ] ℂ ↦ L (0, 1)) :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).differentiable
  exact (happ (fderiv ℂ (Function.uncurry f) (r, x))).comp r (hfderiv.comp r hline)

private lemma iteratedDeriv_two_slice_x_eq_fderiv {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x)) :
    iteratedDeriv 2 (fun x' ↦ f r x') x =
      (fderiv ℂ (fderiv ℂ (Function.uncurry f)) (r, x) (0, 1)) (0, 1) := by
  have hev : deriv (fun x' ↦ f r x') =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℂ (Function.uncurry f) (r, x') (0, 1) := by
    have hcont : ContinuousAt (fun x' : ℂ ↦ (r, x')) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with x' hfx'
    exact deriv_slice_x_eq_fderiv (hfx'.of_le (by decide))
  have hstep : iteratedDeriv 2 (fun x' ↦ f r x') x =
      deriv (fun x' ↦ fderiv ℂ (Function.uncurry f) (r, x') (0, 1)) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hev.deriv_eq
  have hfderiv : DifferentiableAt ℂ (fderiv ℂ (Function.uncurry f)) (r, x) :=
    (hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hline : HasDerivAt (fun x' : ℂ ↦ (r, x')) ((0 : ℂ), (1 : ℂ)) x :=
    (hasDerivAt_const x r).prodMk (hasDerivAt_id x)
  have happ : HasFDerivAt (fun L : (ℂ × ℂ) →L[ℂ] ℂ ↦ L (0, 1))
      (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ)))
      (fderiv ℂ (Function.uncurry f) (r, x)) :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).hasFDerivAt
  have hcomp := happ.comp_hasDerivAt x (hfderiv.hasFDerivAt.comp_hasDerivAt x hline)
  rw [hstep]
  exact hcomp.deriv

private lemma differentiableAt_iteratedDeriv_two_slice_x {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 3 (Function.uncurry f) (r, x)) :
    DifferentiableAt ℂ (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r := by
  have hev : (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) =ᶠ[𝓝 r]
      fun r' ↦ (fderiv ℂ (fderiv ℂ (Function.uncurry f)) (r', x) (0, 1)) (0, 1) := by
    have hcont : ContinuousAt (fun r' : ℂ ↦ (r', x)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with r' hfr'
    exact iteratedDeriv_two_slice_x_eq_fderiv (hfr'.of_le (by decide))
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hf_fderiv : ContDiffAt ℂ 2 (fderiv ℂ (Function.uncurry f)) (r, x) :=
    hf.fderiv_right (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hf2 : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ (Function.uncurry f))) (r, x) :=
    (hf_fderiv.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hline : DifferentiableAt ℂ (fun r' : ℂ ↦ (r', x)) r :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have happ1 : Differentiable ℂ (fun L : (ℂ × ℂ) →L[ℂ] ((ℂ × ℂ) →L[ℂ] ℂ) ↦ L (0, 1)) :=
    (ContinuousLinearMap.apply ℂ ((ℂ × ℂ) →L[ℂ] ℂ) ((0 : ℂ), (1 : ℂ))).differentiable
  have happ2 : Differentiable ℂ (fun L : (ℂ × ℂ) →L[ℂ] ℂ ↦ L (0, 1)) :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).differentiable
  exact (happ2 _).comp r ((happ1 _).comp r (hf2.comp r hline))

private lemma deriv_r_deriv_x_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x)) :
    deriv (fun r' ↦ deriv (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') x) r =
      Complex.exp (c * r + p * x + η) *
        (c * p * f r x + c * deriv (fun x' ↦ f r x') x +
          p * deriv (fun r' ↦ f r' x) r + deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r) := by
  have hev : (fun r' ↦ deriv (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') x) =ᶠ[𝓝 r]
      fun r' ↦ Complex.exp (c * r' + (p * x + η)) *
        (p * f r' x + deriv (fun x' ↦ f r' x') x) := by
    have hcont : ContinuousAt (fun r' : ℂ ↦ (r', x)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with r' hfr'
    have hslice : DifferentiableAt ℂ (fun x' ↦ f r' x') x :=
      (contDiffAt_slice_x (hfr'.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))).differentiableAt
        (by decide)
    have hrewrite : (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') =
        fun x' ↦ Complex.exp (p * x' + (c * r' + η)) * f r' x' := by
      ext x'
      ring_nf
    rw [hrewrite, deriv_cexp_mul p (c * r' + η) hslice]
    ring_nf
  have hd_r : DifferentiableAt ℂ (fun r' ↦ f r' x) r :=
    (contDiffAt_slice_r hf).differentiableAt (by decide)
  have hd_rx : DifferentiableAt ℂ (fun r' ↦ deriv (fun x' ↦ f r' x') x) r :=
    differentiableAt_deriv_slice_x hf
  have hinner : DifferentiableAt ℂ (fun r' ↦ p * f r' x + deriv (fun x' ↦ f r' x') x) r :=
    (hd_r.const_mul p).fun_add hd_rx
  rw [hev.deriv_eq, deriv_cexp_mul c (p * x + η) hinner,
    deriv_fun_add (hd_r.const_mul p) hd_rx, deriv_const_mul p hd_r]
  have hexp : Complex.exp (c * r + (p * x + η)) = Complex.exp (c * r + p * x + η) := by
    ring_nf
  rw [hexp]
  ring

private lemma deriv_r_iteratedDeriv_two_x_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 3 (Function.uncurry f) (r, x)) :
    deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') x) r =
      Complex.exp (c * r + p * x + η) *
        (c * p ^ 2 * f r x + 2 * c * p * deriv (fun x' ↦ f r x') x +
          c * iteratedDeriv 2 (fun x' ↦ f r x') x +
          p ^ 2 * deriv (fun r' ↦ f r' x) r +
          2 * p * deriv (fun r' ↦ deriv (fun x' ↦ f r' x') x) r +
          deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r) := by
  have hev : (fun r' ↦
        iteratedDeriv 2 (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') x) =ᶠ[𝓝 r]
      fun r' ↦ Complex.exp (c * r' + (p * x + η)) *
        (p ^ 2 * f r' x + 2 * p * deriv (fun x' ↦ f r' x') x +
          iteratedDeriv 2 (fun x' ↦ f r' x') x) := by
    have hcont : ContinuousAt (fun r' : ℂ ↦ (r', x)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with r' hfr'
    have hslice : ContDiffAt ℂ 2 (fun x' ↦ f r' x') x :=
      contDiffAt_slice_x (hfr'.of_le (by decide))
    have hrewrite : (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') =
        fun x' ↦ Complex.exp (p * x' + (c * r' + η)) * f r' x' := by
      ext x'
      ring_nf
    rw [hrewrite, iteratedDeriv_two_cexp_mul p (c * r' + η) hslice]
    ring_nf
  have hd_r : DifferentiableAt ℂ (fun r' ↦ f r' x) r :=
    (contDiffAt_slice_r hf).differentiableAt (by decide)
  have hd_rx : DifferentiableAt ℂ (fun r' ↦ deriv (fun x' ↦ f r' x') x) r :=
    differentiableAt_deriv_slice_x (hf.of_le (by decide))
  have hd_rxx : DifferentiableAt ℂ (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r :=
    differentiableAt_iteratedDeriv_two_slice_x hf
  have hinner : DifferentiableAt ℂ
      (fun r' ↦ p ^ 2 * f r' x + 2 * p * deriv (fun x' ↦ f r' x') x +
        iteratedDeriv 2 (fun x' ↦ f r' x') x) r :=
    ((hd_r.const_mul (p ^ 2)).fun_add (hd_rx.const_mul (2 * p))).fun_add hd_rxx
  rw [hev.deriv_eq, deriv_cexp_mul c (p * x + η) hinner,
    deriv_fun_add ((hd_r.const_mul (p ^ 2)).fun_add (hd_rx.const_mul (2 * p))) hd_rxx,
    deriv_fun_add (hd_r.const_mul (p ^ 2)) (hd_rx.const_mul (2 * p)),
    deriv_const_mul (p ^ 2) hd_r, deriv_const_mul (2 * p) hd_rx]
  have hexp : Complex.exp (c * r + (p * x + η)) = Complex.exp (c * r + p * x + η) := by
    ring_nf
  rw [hexp]
  ring

/-- Exponential phase gauge invariance for the mixed operator $D_r D_x$: multiplying both
arguments by $(r', x') \mapsto \exp(c r' + p x' + \eta)$ pulls out
$\exp(c r + p x + \eta)^2$. -/
theorem hirotaDMix_exp_mul (c p η : ℂ) {f g : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x))
    (hg : ContDiffAt ℂ 2 (Function.uncurry g) (r, x)) :
    hirotaDMix (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x')
      (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * g r' x') r x =
      Complex.exp (c * r + p * x + η) ^ 2 * hirotaDMix f g r x := by
  have hfx : deriv (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') x =
      Complex.exp (c * r + p * x + η) * (p * f r x + deriv (fun x' ↦ f r x') x) := by
    have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') =
        fun x' ↦ Complex.exp (p * x' + (c * r + η)) * f r x' := by ext x'; ring_nf
    rw [hrw, deriv_cexp_mul p (c * r + η) ((contDiffAt_slice_x hf).differentiableAt (by decide))]
    ring_nf
  have hgx : deriv (fun x' ↦ Complex.exp (c * r + p * x' + η) * g r x') x =
      Complex.exp (c * r + p * x + η) * (p * g r x + deriv (fun x' ↦ g r x') x) := by
    have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * g r x') =
        fun x' ↦ Complex.exp (p * x' + (c * r + η)) * g r x' := by ext x'; ring_nf
    rw [hrw, deriv_cexp_mul p (c * r + η) ((contDiffAt_slice_x hg).differentiableAt (by decide))]
    ring_nf
  have hfr : deriv (fun r' ↦ Complex.exp (c * r' + p * x + η) * f r' x) r =
      Complex.exp (c * r + p * x + η) * (c * f r x + deriv (fun r' ↦ f r' x) r) := by
    have hrw : (fun r' ↦ Complex.exp (c * r' + p * x + η) * f r' x) =
        fun r' ↦ Complex.exp (c * r' + (p * x + η)) * f r' x := by ext r'; ring_nf
    rw [hrw, deriv_cexp_mul c (p * x + η) ((contDiffAt_slice_r hf).differentiableAt (by decide))]
    ring_nf
  have hgr : deriv (fun r' ↦ Complex.exp (c * r' + p * x + η) * g r' x) r =
      Complex.exp (c * r + p * x + η) * (c * g r x + deriv (fun r' ↦ g r' x) r) := by
    have hrw : (fun r' ↦ Complex.exp (c * r' + p * x + η) * g r' x) =
        fun r' ↦ Complex.exp (c * r' + (p * x + η)) * g r' x := by ext r'; ring_nf
    rw [hrw, deriv_cexp_mul c (p * x + η) ((contDiffAt_slice_r hg).differentiableAt (by decide))]
    ring_nf
  simp only [hirotaDMix_apply]
  rw [deriv_r_deriv_x_cexp_mul c p η hf, deriv_r_deriv_x_cexp_mul c p η hg,
    hfx, hgx, hfr, hgr]
  ring

/-- Exponential phase gauge invariance for the mixed operator $D_r D_x^2$: multiplying both
arguments by $(r', x') \mapsto \exp(c r' + p x' + \eta)$ pulls out
$\exp(c r + p x + \eta)^2$. -/
theorem hirotaDMix12_exp_mul (c p η : ℂ) {f g : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 3 (Function.uncurry f) (r, x))
    (hg : ContDiffAt ℂ 3 (Function.uncurry g) (r, x)) :
    hirotaDMix12 (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x')
      (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * g r' x') r x =
      Complex.exp (c * r + p * x + η) ^ 2 * hirotaDMix12 f g r x := by
  have hfx : deriv (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') x =
      Complex.exp (c * r + p * x + η) * (p * f r x + deriv (fun x' ↦ f r x') x) := by
    have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') =
        fun x' ↦ Complex.exp (p * x' + (c * r + η)) * f r x' := by ext x'; ring_nf
    rw [hrw, deriv_cexp_mul p (c * r + η) ((contDiffAt_slice_x hf).differentiableAt (by decide))]
    ring_nf
  have hgx : deriv (fun x' ↦ Complex.exp (c * r + p * x' + η) * g r x') x =
      Complex.exp (c * r + p * x + η) * (p * g r x + deriv (fun x' ↦ g r x') x) := by
    have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * g r x') =
        fun x' ↦ Complex.exp (p * x' + (c * r + η)) * g r x' := by ext x'; ring_nf
    rw [hrw, deriv_cexp_mul p (c * r + η) ((contDiffAt_slice_x hg).differentiableAt (by decide))]
    ring_nf
  have hfxx : iteratedDeriv 2 (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') x =
      Complex.exp (c * r + p * x + η) *
        (p ^ 2 * f r x + 2 * p * deriv (fun x' ↦ f r x') x +
          iteratedDeriv 2 (fun x' ↦ f r x') x) := by
    have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') =
        fun x' ↦ Complex.exp (p * x' + (c * r + η)) * f r x' := by ext x'; ring_nf
    rw [hrw, iteratedDeriv_two_cexp_mul p (c * r + η) ((contDiffAt_slice_x hf).of_le (by decide))]
    ring_nf
  have hgxx : iteratedDeriv 2 (fun x' ↦ Complex.exp (c * r + p * x' + η) * g r x') x =
      Complex.exp (c * r + p * x + η) *
        (p ^ 2 * g r x + 2 * p * deriv (fun x' ↦ g r x') x +
          iteratedDeriv 2 (fun x' ↦ g r x') x) := by
    have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * g r x') =
        fun x' ↦ Complex.exp (p * x' + (c * r + η)) * g r x' := by ext x'; ring_nf
    rw [hrw, iteratedDeriv_two_cexp_mul p (c * r + η) ((contDiffAt_slice_x hg).of_le (by decide))]
    ring_nf
  have hfr : deriv (fun r' ↦ Complex.exp (c * r' + p * x + η) * f r' x) r =
      Complex.exp (c * r + p * x + η) * (c * f r x + deriv (fun r' ↦ f r' x) r) := by
    have hrw : (fun r' ↦ Complex.exp (c * r' + p * x + η) * f r' x) =
        fun r' ↦ Complex.exp (c * r' + (p * x + η)) * f r' x := by ext r'; ring_nf
    rw [hrw, deriv_cexp_mul c (p * x + η) ((contDiffAt_slice_r hf).differentiableAt (by decide))]
    ring_nf
  have hgr : deriv (fun r' ↦ Complex.exp (c * r' + p * x + η) * g r' x) r =
      Complex.exp (c * r + p * x + η) * (c * g r x + deriv (fun r' ↦ g r' x) r) := by
    have hrw : (fun r' ↦ Complex.exp (c * r' + p * x + η) * g r' x) =
        fun r' ↦ Complex.exp (c * r' + (p * x + η)) * g r' x := by ext r'; ring_nf
    rw [hrw, deriv_cexp_mul c (p * x + η) ((contDiffAt_slice_r hg).differentiableAt (by decide))]
    ring_nf
  simp only [hirotaDMix12_apply]
  rw [deriv_r_iteratedDeriv_two_x_cexp_mul c p η hf,
    deriv_r_iteratedDeriv_two_x_cexp_mul c p η hg,
    deriv_r_deriv_x_cexp_mul c p η (hf.of_le (by decide)),
    deriv_r_deriv_x_cexp_mul c p η (hg.of_le (by decide)),
    hfx, hgx, hfxx, hgxx, hfr, hgr]
  ring

end ExponentialGauge

end HirotaBilinear
