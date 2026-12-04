/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Ordinary Differential Equations and Initial Value Problems

This module develops the general theory of one-dimensional discrete $\lambda$-ordinary differential
equations ($\lambda$-ODEs) and discrete initial value problems under standard Lean axioms. Given an
initial condition $g : Y \to R$, a derivation scale $\lambda : \mathbb{N} \to Y \to R$, and a
right-hand side $u : \mathbb{N} \to Y \to R \to R$, a function $f : \mathbb{N} \to Y \to R$ solves
the discrete $\lambda$-ODE initial value problem when $f(0, y) = g(y)$ and
$$f(x + 1, y) - f(x, y) = (\lambda(x + 1, y) - \lambda(x, y)) \cdot u(x, y, f(x, y)).$$

We establish existence and uniqueness of solutions, the closed-form product-sum formula for general
one-dimensional linear discrete initial value problems over commutative rings, exact functional
characterizations of the conjunctive, disjunctive, additive-counting, and modular-counting discrete
ODE schemas over the integers, and the jump-point reduction theorem for derivations along the
binary bit-length scale $\ell(x) = \lceil \log_2(x + 1) \rceil$.

## Main definitions

* `PaperLib.DifferenceEquation.forwardDiff`: the forward difference operator
  $\Delta f(x) = f(x + 1) - f(x)$.
* `PaperLib.DifferenceEquation.IsLambdaODE`: solution predicate for the discrete $\lambda$-ODE
  initial value problem.
* `PaperLib.DifferenceEquation.lambdaODESolution`: unique recursive solution of a discrete
  $\lambda$-ODE initial value problem.
* `PaperLib.DifferenceEquation.intSign`: integer threshold sign function returning $1$ on positive
  integers and $0$ otherwise.
* `PaperLib.DifferenceEquation.IsConjunctiveODE`, `PaperLib.DifferenceEquation.IsDisjunctiveODE`,
  `PaperLib.DifferenceEquation.IsCountingODE`, `PaperLib.DifferenceEquation.IsModCountingODE`:
  paradigmatic bounded-search, counting, and modular-counting discrete ODE schemas.
* `PaperLib.DifferenceEquation.natSizeIter`: compressed jump-point recurrence along the binary
  length function `Nat.size`.

## Main results

* `PaperLib.DifferenceEquation.existsUnique_isLambdaODE`: existence and uniqueness of solutions to
  every discrete $\lambda$-ODE initial value problem.
* `PaperLib.DifferenceEquation.linear_ivp_closed_form`: closed-form product-sum formula for linear
  discrete initial value problems over any commutative ring.
* `PaperLib.DifferenceEquation.IsConjunctiveODE.eq_one_iff`,
  `PaperLib.DifferenceEquation.IsDisjunctiveODE.eq_one_iff`,
  `PaperLib.DifferenceEquation.IsCountingODE.eq_add_sum`,
  `PaperLib.DifferenceEquation.IsModCountingODE.eq_mod_sum`: exact bounded-quantifier, counting, and
  modular-counting characterizations of linear discrete ODE schemas.
* `PaperLib.DifferenceEquation.IsLambdaODE.eq_natSizeIter`: every discrete ODE derived along
  `Nat.size` depends only on `x.size` and coincides with the `x.size`-step recurrence evaluated at
  dyadic jump points $2^m - 1$.

## References

* O. Bournez and A. Durand, *A characterization of functions over the integers computable in
  polynomial time using discrete ordinary differential equations*, Computational Complexity **32**
  (2023), Paper No. 7, `doi:10.1007/s00037-023-00240-1`.
* S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Undergraduate Texts in
  Mathematics, Springer, New York, 2005, `ISBN 978-0-387-23059-7`.
-/

public section

namespace PaperLib.DifferenceEquation

section GeneralLambdaODE

universe u v

variable {Y : Type u} {R : Type v}

/-- The forward discrete difference $\Delta f(x) = f(x + 1) - f(x)$ of a sequence
$f : \mathbb{N} \to R$. -/
def forwardDiff [Sub R] (f : ℕ → R) (x : ℕ) : R :=
  f (x + 1) - f x

/-- Telescoping sum of forward differences over `Finset.range x`. -/
theorem sum_forwardDiff_range [AddCommGroup R] (f : ℕ → R) (x : ℕ) :
    ∑ i ∈ Finset.range x, forwardDiff f i = f x - f 0 := by
  induction x with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ x ih =>
    rw [Finset.sum_range_succ, ih]
    unfold forwardDiff
    abel

/-- A function $f : \mathbb{N} \to Y \to R$ solves the discrete $\lambda$-ODE initial value problem
with initial value $g$, scale $\lambda$, and right-hand side $u$ when $f(0, y) = g(y)$ and
$f(x + 1, y) - f(x, y) = (\lambda(x + 1, y) - \lambda(x, y)) \cdot u(x, y, f(x, y))$. -/
structure IsLambdaODE [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R)
    (f : ℕ → Y → R) : Prop where
  /-- Initial condition at $x = 0$. -/
  init : ∀ y, f 0 y = g y
  /-- Discrete $\lambda$-derivative step equation for every $x \in \mathbb{N}$. -/
  step : ∀ x y, f (x + 1) y - f x y = (lam (x + 1) y - lam x y) * u x y (f x y)

/-- Canonical recursive solution of the discrete $\lambda$-ODE initial value problem. -/
def lambdaODESolution [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R) :
    ℕ → Y → R
  | 0, y => g y
  | x + 1, y =>
    lambdaODESolution g lam u x y +
      (lam (x + 1) y - lam x y) * u x y (lambdaODESolution g lam u x y)

@[simp]
theorem lambdaODESolution_zero [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R)
    (y : Y) :
    lambdaODESolution g lam u 0 y = g y := by
  unfold lambdaODESolution
  rfl

@[simp]
theorem lambdaODESolution_succ [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R)
    (x : ℕ) (y : Y) :
    lambdaODESolution g lam u (x + 1) y =
      lambdaODESolution g lam u x y +
        (lam (x + 1) y - lam x y) * u x y (lambdaODESolution g lam u x y) := by
  conv_lhs => unfold lambdaODESolution

/-- `lambdaODESolution g lam u` satisfies `IsLambdaODE g lam u`. -/
theorem isLambdaODE_lambdaODESolution [Ring R] (g : Y → R) (lam : ℕ → Y → R)
    (u : ℕ → Y → R → R) :
    IsLambdaODE g lam u (lambdaODESolution g lam u) where
  init y := lambdaODESolution_zero g lam u y
  step x y := by
    rw [lambdaODESolution_succ]
    exact add_sub_cancel_left _ _

/-- Every solution of `IsLambdaODE g lam u` agrees with `lambdaODESolution g lam u`. -/
theorem IsLambdaODE.eq_lambdaODESolution [Ring R] {g : Y → R} {lam : ℕ → Y → R}
    {u : ℕ → Y → R → R} {f : ℕ → Y → R} (hf : IsLambdaODE g lam u f) :
    f = lambdaODESolution g lam u := by
  funext x y
  induction x with
  | zero => rw [lambdaODESolution_zero]; exact hf.init y
  | succ x ih =>
    have hstep := hf.step x y
    rw [lambdaODESolution_succ, ← ih]
    exact eq_add_of_sub_eq' hstep

/-- Every discrete $\lambda$-ODE initial value problem admits a unique solution. -/
theorem existsUnique_isLambdaODE [Ring R] (g : Y → R) (lam : ℕ → Y → R)
    (u : ℕ → Y → R → R) :
    ∃! f, IsLambdaODE g lam u f :=
  ⟨lambdaODESolution g lam u, isLambdaODE_lambdaODESolution g lam u,
    fun _ hf ↦ hf.eq_lambdaODESolution⟩

/-- Recurrence form $f(x + 1, y) = f(x, y) + (\lambda(x + 1, y) - \lambda(x, y)) u(x, y, f(x, y))$
for a discrete $\lambda$-ODE solution. -/
theorem IsLambdaODE.apply_succ [Ring R] {g : Y → R} {lam : ℕ → Y → R}
    {u : ℕ → Y → R → R} {f : ℕ → Y → R} (hf : IsLambdaODE g lam u f) (x : ℕ) (y : Y) :
    f (x + 1) y = f x y + (lam (x + 1) y - lam x y) * u x y (f x y) :=
  eq_add_of_sub_eq' (hf.step x y)

/-- When $\lambda(x + 1, y) = \lambda(x, y)$, a solution of `IsLambdaODE` does not change from $x$
to $x + 1$. -/
theorem IsLambdaODE.apply_succ_of_lam_eq [Ring R] {g : Y → R} {lam : ℕ → Y → R}
    {u : ℕ → Y → R → R} {f : ℕ → Y → R} (hf : IsLambdaODE g lam u f) {x : ℕ} {y : Y}
    (hlam : lam (x + 1) y = lam x y) :
    f (x + 1) y = f x y := by
  rw [hf.apply_succ, hlam, sub_self, zero_mul, add_zero]

/-- Closed-form product-sum formula for one-dimensional linear discrete initial value problems
$f(x + 1, y) - f(x, y) = a(x, y) f(x, y) + b(x, y)$ with $f(0, y) = g(y)$ over a commutative
ring. -/
theorem linear_ivp_closed_form [CommRing R] {g : Y → R} {a b f : ℕ → Y → R}
    (hinit : ∀ y, f 0 y = g y)
    (hstep : ∀ x y, f (x + 1) y - f x y = a x y * f x y + b x y) (x : ℕ) (y : Y) :
    f x y =
      g y * (∏ t ∈ Finset.range x, (1 + a t y)) +
        ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y := by
  induction x with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Finset.sum_empty, add_zero]
    exact hinit y
  | succ x ih =>
    have hrec : f (x + 1) y = (1 + a x y) * f x y + b x y := by
      have hs := hstep x y
      calc
        f (x + 1) y = f x y + (a x y * f x y + b x y) := eq_add_of_sub_eq' hs
        _ = (1 + a x y) * f x y + b x y := by ring
    rw [hrec, ih, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul]
    have hsum :
        (1 + a x y) * ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y =
          ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) (x + 1), (1 + a t y)) * b u y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hle : u + 1 ≤ x := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
      rw [Finset.prod_Ico_succ_top hle]
      ring
    calc
      (1 + a x y) * (g y * ∏ t ∈ Finset.range x, (1 + a t y) +
            ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y) + b x y
        = g y * ((∏ t ∈ Finset.range x, (1 + a t y)) * (1 + a x y)) +
            (1 + a x y) * ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y +
            b x y := by ring
      _ = g y * ((∏ t ∈ Finset.range x, (1 + a t y)) * (1 + a x y)) +
            (∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) (x + 1), (1 + a t y)) * b u y +
              b x y) := by rw [hsum, add_assoc]

end GeneralLambdaODE

section IntegerSchemas

universe u

variable {Y : Type u}

/-- Integer sign function $\mathrm{sg} : \mathbb{Z} \to \mathbb{Z}$ taking value $1$ when $z > 0$
and $0$ otherwise. -/
def intSign (z : ℤ) : ℤ :=
  if 0 < z then 1 else 0

@[simp]
theorem intSign_zero : intSign 0 = 0 := by
  unfold intSign
  rfl

@[simp]
theorem intSign_one : intSign 1 = 1 := by
  unfold intSign
  rfl

theorem intSign_of_pos {z : ℤ} (hz : 0 < z) : intSign z = 1 := by
  unfold intSign
  simp only [hz, ↓reduceIte]

theorem intSign_of_nonpos {z : ℤ} (hz : z ≤ 0) : intSign z = 0 := by
  unfold intSign
  have hnp : ¬ 0 < z := not_lt.mpr hz
  simp only [hnp, ↓reduceIte]

theorem intSign_nonneg (z : ℤ) : 0 ≤ intSign z := by
  by_cases hz : 0 < z
  · simp only [intSign_of_pos hz, zero_le_one]
  · simp only [intSign_of_nonpos (le_of_not_gt hz), le_refl]

theorem intSign_le_one (z : ℤ) : intSign z ≤ 1 := by
  by_cases hz : 0 < z
  · simp only [intSign_of_pos hz, le_refl]
  · simp only [intSign_of_nonpos (le_of_not_gt hz), zero_le_one]

theorem intSign_eq_zero_or_one (z : ℤ) : intSign z = 0 ∨ intSign z = 1 := by
  by_cases hz : 0 < z
  · exact Or.inr (intSign_of_pos hz)
  · exact Or.inl (intSign_of_nonpos (le_of_not_gt hz))

/-- Conjunctive discrete ODE schema ($\mathrm{ODE}_\wedge$): $f(0, y) = g(y) \in \{0, 1\}$,
$k_1(x, y) \in \{-1, 0\}$, and $f(x + 1, y) - f(x, y) = f(x, y) \cdot k_1(x, y)$. -/
structure IsConjunctiveODE (g : Y → ℕ) (k₁ : ℕ → Y → ℤ) (f : ℕ → Y → ℕ) : Prop where
  /-- Initial value lies in $\{0, 1\}$. -/
  init_le_one : ∀ y, g y ≤ 1
  /-- Coefficient $k_1$ takes values in $\{-1, 0\}$. -/
  coeff_mem : ∀ x y, k₁ x y = -1 ∨ k₁ x y = 0
  /-- Initial condition $f(0, y) = g(y)$. -/
  init : ∀ y, f 0 y = g y
  /-- Conjunctive discrete derivative step. -/
  step : ∀ x y, (f (x + 1) y : ℤ) - (f x y : ℤ) = (f x y : ℤ) * k₁ x y

/-- Every solution of `IsConjunctiveODE` satisfies the recurrence
$(f(x + 1, y) : \mathbb{Z}) = (f(x, y) : \mathbb{Z}) \cdot (1 + k_1(x, y))$. -/
theorem IsConjunctiveODE.step_mul {g : Y → ℕ} {k₁ : ℕ → Y → ℤ} {f : ℕ → Y → ℕ}
    (hf : IsConjunctiveODE g k₁ f) (x : ℕ) (y : Y) :
    (f (x + 1) y : ℤ) = (f x y : ℤ) * (1 + k₁ x y) := by
  have hs := eq_add_of_sub_eq' (hf.step x y)
  linarith

/-- Every solution of `IsConjunctiveODE` takes values in $\{0, 1\}$. -/
theorem IsConjunctiveODE.le_one {g : Y → ℕ} {k₁ : ℕ → Y → ℤ} {f : ℕ → Y → ℕ}
    (hf : IsConjunctiveODE g k₁ f) (x : ℕ) (y : Y) :
    f x y ≤ 1 := by
  induction x with
  | zero => rw [hf.init y]; exact hf.init_le_one y
  | succ x ih =>
    have hmul := hf.step_mul x y
    rcases hf.coeff_mem x y with hk | hk
    · rw [hk] at hmul
      omega
    · rw [hk] at hmul
      omega

/-- Exact universal bounded-search characterization of `IsConjunctiveODE`. -/
theorem IsConjunctiveODE.eq_one_iff {g : Y → ℕ} {k₁ : ℕ → Y → ℤ} {f : ℕ → Y → ℕ}
    (hf : IsConjunctiveODE g k₁ f) (x : ℕ) (y : Y) :
    f x y = 1 ↔ g y = 1 ∧ ∀ i < x, k₁ i y = 0 := by
  induction x with
  | zero =>
    rw [hf.init y]
    exact ⟨fun hg ↦ ⟨hg, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩, fun h ↦ h.1⟩
  | succ x ih =>
    have hmul := hf.step_mul x y
    constructor
    · intro h1
      rw [h1] at hmul
      rcases hf.coeff_mem x y with hk | hk
      · rw [hk] at hmul; omega
      · rw [hk] at hmul
        have hfx : f x y = 1 := by omega
        obtain ⟨hg, hall⟩ := ih.mp hfx
        refine ⟨hg, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · exact hk
    · rintro ⟨hg, hall⟩
      have hfx : f x y = 1 := ih.mpr ⟨hg, fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)⟩
      have hkx : k₁ x y = 0 := hall x (Nat.lt_succ_self x)
      rw [hfx, hkx] at hmul
      omega

/-- Specialization of `IsConjunctiveODE.eq_one_iff` to $g(y) = 1$ and $k_1(x, y) = k(x, y) - 1$ for
$\{0, 1\}$-valued $k$. -/
theorem IsConjunctiveODE.eq_one_iff_forall_eq_one {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hk : ∀ x y, k x y ≤ 1)
    (hf : IsConjunctiveODE (fun _ ↦ 1) (fun x y ↦ (k x y : ℤ) - 1) f) (x : ℕ) (y : Y) :
    f x y = 1 ↔ ∀ i < x, k i y = 1 := by
  rw [hf.eq_one_iff]
  simp only [true_and]
  refine forall₂_congr fun i _ ↦ ?_
  have hki : k i y ≤ 1 := hk i y
  omega

/-- Disjunctive discrete ODE schema ($\mathrm{ODE}_\vee$): $f(0, y) = g(y) \in \{0, 1\}$,
$k_2(x, y) \in \{0, 1\}$, and $f(x + 1, y) - f(x, y) = -f(x, y) \cdot k_2(x, y) + k_2(x, y)$. -/
structure IsDisjunctiveODE (g : Y → ℕ) (k₂ : ℕ → Y → ℕ) (f : ℕ → Y → ℕ) : Prop where
  /-- Initial value lies in $\{0, 1\}$. -/
  init_le_one : ∀ y, g y ≤ 1
  /-- Step input $k_2$ takes values in $\{0, 1\}$. -/
  coeff_le_one : ∀ x y, k₂ x y ≤ 1
  /-- Initial condition $f(0, y) = g(y)$. -/
  init : ∀ y, f 0 y = g y
  /-- Disjunctive discrete derivative step. -/
  step : ∀ x y,
    (f (x + 1) y : ℤ) - (f x y : ℤ) = -(f x y : ℤ) * (k₂ x y : ℤ) + (k₂ x y : ℤ)

/-- Every solution of `IsDisjunctiveODE` takes values in $\{0, 1\}$. -/
theorem IsDisjunctiveODE.le_one {g : Y → ℕ} {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsDisjunctiveODE g k₂ f) (x : ℕ) (y : Y) :
    f x y ≤ 1 := by
  induction x with
  | zero => rw [hf.init y]; exact hf.init_le_one y
  | succ x ih =>
    have hs := hf.step x y
    have hkc : k₂ x y = 0 ∨ k₂ x y = 1 := by have := hf.coeff_le_one x y; omega
    rcases hkc with hk | hk
    · rw [hk] at hs; omega
    · rw [hk] at hs; omega

/-- Exact existential bounded-search characterization of `IsDisjunctiveODE`. -/
theorem IsDisjunctiveODE.eq_one_iff {g : Y → ℕ} {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsDisjunctiveODE g k₂ f) (x : ℕ) (y : Y) :
    f x y = 1 ↔ g y = 1 ∨ ∃ i < x, k₂ i y = 1 := by
  induction x with
  | zero =>
    rw [hf.init y]
    simp only [not_lt_zero, false_and, exists_false, or_false]
  | succ x ih =>
    have hs := hf.step x y
    have hfx := hf.le_one x y
    have hkc : k₂ x y = 0 ∨ k₂ x y = 1 := by have := hf.coeff_le_one x y; omega
    have hnext : f (x + 1) y = 1 ↔ f x y = 1 ∨ k₂ x y = 1 := by
      rcases hkc with hk | hk
      · rw [hk] at hs ⊢; omega
      · rw [hk] at hs ⊢; omega
    rw [hnext, ih]
    constructor
    · rintro ((hg | ⟨i, hi, hki⟩) | hkx)
      · exact Or.inl hg
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hki⟩
      · exact Or.inr ⟨x, Nat.lt_succ_self x, hkx⟩
    · rintro (hg | ⟨i, hi, hki⟩)
      · exact Or.inl (Or.inl hg)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl (Or.inr ⟨i, hlt, hki⟩)
        · exact Or.inr hki

/-- Specialization of `IsDisjunctiveODE.eq_one_iff` when $g(y) = 0$. -/
theorem IsDisjunctiveODE.eq_one_iff_exists_eq_one {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsDisjunctiveODE (fun _ ↦ 0) k₂ f) (x : ℕ) (y : Y) :
    f x y = 1 ↔ ∃ i < x, k₂ i y = 1 := by
  rw [hf.eq_one_iff]
  simp only [zero_ne_one, false_or]

/-- Additive counting discrete ODE schema ($\mathrm{ODE}_\#$): $f(0, y) = g(y) \in \{0, 1\}$,
$k_2(x, y) \in \{0, 1\}$, and $f(x + 1, y) - f(x, y) = k_2(x, y)$. -/
structure IsCountingODE (g : Y → ℕ) (k₂ : ℕ → Y → ℕ) (f : ℕ → Y → ℕ) : Prop where
  /-- Initial value lies in $\{0, 1\}$. -/
  init_le_one : ∀ y, g y ≤ 1
  /-- Step input $k_2$ takes values in $\{0, 1\}$. -/
  coeff_le_one : ∀ x y, k₂ x y ≤ 1
  /-- Initial condition $f(0, y) = g(y)$. -/
  init : ∀ y, f 0 y = g y
  /-- Additive counting discrete derivative step. -/
  step : ∀ x y, (f (x + 1) y : ℤ) - (f x y : ℤ) = (k₂ x y : ℤ)

/-- Every solution of `IsCountingODE` equals $g(y) + \sum_{u < x} k_2(u, y)$. -/
theorem IsCountingODE.eq_add_sum {g : Y → ℕ} {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsCountingODE g k₂ f) (x : ℕ) (y : Y) :
    f x y = g y + ∑ u ∈ Finset.range x, k₂ u y := by
  induction x with
  | zero =>
    simp only [hf.init y, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ x ih =>
    have hs := hf.step x y
    have hstep : f (x + 1) y = f x y + k₂ x y := by omega
    rw [hstep, ih, Finset.sum_range_succ, add_assoc]

/-- Specialization of `IsCountingODE.eq_add_sum` when $g(y) = 0$. -/
theorem IsCountingODE.eq_sum {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsCountingODE (fun _ ↦ 0) k₂ f) (x : ℕ) (y : Y) :
    f x y = ∑ u ∈ Finset.range x, k₂ u y := by
  rw [hf.eq_add_sum, zero_add]

/-- Modulo-$m$ counting discrete ODE schema ($\mathrm{ODE}_{\mathrm{cmod}\text{-}m}$): for $m > 1$,
$f(0, y) = g(y) \in \{0, \dots, m - 1\}$, $k(x, y) \in \{0, 1\}$, and
$f(x + 1, y) - f(x, y) = -m \lfloor (f(x, y) + k(x, y)) / m \rfloor + k(x, y)$. -/
structure IsModCountingODE (m : ℕ) (g : Y → ℕ) (k : ℕ → Y → ℕ) (f : ℕ → Y → ℕ) : Prop where
  /-- Modulus is strictly greater than $1$. -/
  one_lt_mod : 1 < m
  /-- Initial value lies in $\{0, \dots, m - 1\}$. -/
  init_lt_mod : ∀ y, g y < m
  /-- Step input $k$ takes values in $\{0, 1\}$. -/
  coeff_le_one : ∀ x y, k x y ≤ 1
  /-- Initial condition $f(0, y) = g(y)$. -/
  init : ∀ y, f 0 y = g y
  /-- Modulo-$m$ discrete derivative step. -/
  step : ∀ x y,
    (f (x + 1) y : ℤ) - (f x y : ℤ) =
      -(m : ℤ) * (((f x y : ℤ) + (k x y : ℤ)) / (m : ℤ)) + (k x y : ℤ)

/-- Single-step reduction $f(x + 1, y) = (f(x, y) + k(x, y)) \bmod m$ for `IsModCountingODE`. -/
theorem IsModCountingODE.apply_succ_eq_mod {m : ℕ} {g : Y → ℕ} {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsModCountingODE m g k f) (x : ℕ) (y : Y) :
    f (x + 1) y = (f x y + k x y) % m := by
  have hs := hf.step x y
  have hdiv := Int.emod_def ((f x y : ℤ) + (k x y : ℤ)) (m : ℤ)
  have hcast : (((f x y + k x y) % m : ℕ) : ℤ) = ((f x y : ℤ) + (k x y : ℤ)) % (m : ℤ) := by
    push_cast
    rfl
  have heq : (f (x + 1) y : ℤ) = (((f x y + k x y) % m : ℕ) : ℤ) := by linarith
  exact Int.ofNat.inj heq

/-- Every solution of `IsModCountingODE m` takes values strictly below $m$. -/
theorem IsModCountingODE.lt_mod {m : ℕ} {g : Y → ℕ} {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsModCountingODE m g k f) (x : ℕ) (y : Y) :
    f x y < m := by
  induction x with
  | zero => rw [hf.init y]; exact hf.init_lt_mod y
  | succ x _ =>
    rw [hf.apply_succ_eq_mod x y]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt hf.one_lt_mod)

/-- Every solution of `IsModCountingODE m` computes $(g(y) + \sum_{u < x} k(u, y)) \bmod m$. -/
theorem IsModCountingODE.eq_mod_sum {m : ℕ} {g : Y → ℕ} {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsModCountingODE m g k f) (x : ℕ) (y : Y) :
    f x y = (g y + ∑ u ∈ Finset.range x, k u y) % m := by
  induction x with
  | zero =>
    simp only [hf.init y, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (Nat.mod_eq_of_lt (hf.init_lt_mod y)).symm
  | succ x ih =>
    rw [hf.apply_succ_eq_mod x y, ih, Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]

end IntegerSchemas

section BinaryLengthScale

universe u v

variable {Y : Type u} {R : Type v}

/-- For every natural number $x$, either $x + 1 = 2^{\mathrm{size}(x)}$ and
$\mathrm{size}(x + 1) = \mathrm{size}(x) + 1$, or $x + 1 < 2^{\mathrm{size}(x)}$ and
$\mathrm{size}(x + 1) = \mathrm{size}(x)$. -/
theorem natSize_succ_eq (x : ℕ) :
    (x + 1).size = if x + 1 = 2 ^ x.size then x.size + 1 else x.size := by
  have hxlt : x < 2 ^ x.size := Nat.size_le.mp le_rfl
  by_cases hpow : x + 1 = 2 ^ x.size
  · simp only [hpow, ↓reduceIte]
    exact Nat.size_pow
  · simp only [hpow, ↓reduceIte]
    have hlt : x + 1 < 2 ^ x.size := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hxlt) hpow
    exact le_antisymm (Nat.size_le.mpr hlt) (Nat.size_le_size (Nat.le_succ x))

/-- Compressed dyadic jump-point iteration associated with a discrete $\lambda$-ODE along
`Nat.size`: steps occur only at $2^m - 1$ for $0 \le m < \mathrm{size}(x)$. -/
def natSizeIter [Add R] (g : Y → R) (u : ℕ → Y → R → R) : ℕ → Y → R
  | 0, y => g y
  | m + 1, y => natSizeIter g u m y + u (2 ^ m - 1) y (natSizeIter g u m y)

@[simp]
theorem natSizeIter_zero [Add R] (g : Y → R) (u : ℕ → Y → R → R) (y : Y) :
    natSizeIter g u 0 y = g y := by
  unfold natSizeIter
  rfl

@[simp]
theorem natSizeIter_succ [Add R] (g : Y → R) (u : ℕ → Y → R → R) (m : ℕ) (y : Y) :
    natSizeIter g u (m + 1) y =
      natSizeIter g u m y + u (2 ^ m - 1) y (natSizeIter g u m y) := by
  conv_lhs => unfold natSizeIter

/-- Master jump-point reduction theorem: any solution $f$ of a discrete $\lambda$-ODE along the
binary length scale $\lambda(x, y) = \mathrm{size}(x)$ satisfies
$f(x, y) = \mathrm{natSizeIter}\ g\ u\ (\mathrm{size}(x))\ y$ for all $x$ and $y$. -/
theorem IsLambdaODE.eq_natSizeIter [Ring R] {g : Y → R} {u : ℕ → Y → R → R} {f : ℕ → Y → R}
    (hf : IsLambdaODE g (fun x _ ↦ (x.size : R)) u f) (x : ℕ) (y : Y) :
    f x y = natSizeIter g u x.size y := by
  induction x with
  | zero =>
    have hz : (0 : ℕ).size = 0 := Nat.eq_zero_of_le_zero (Nat.size_le.mpr (by decide))
    rw [hz, natSizeIter_zero]
    exact hf.init y
  | succ x ih =>
    have hsz := natSize_succ_eq x
    by_cases hpow : x + 1 = 2 ^ x.size
    · have hsz1 : (x + 1).size = x.size + 1 := by
        rw [hsz]
        simp only [hpow, ↓reduceIte]
      have hx : x = 2 ^ x.size - 1 := by omega
      rw [hf.apply_succ, hsz1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul, ih,
        natSizeIter_succ]
      exact congrArg (natSizeIter g u x.size y + u · y (natSizeIter g u x.size y)) hx
    · have hsz0 : (x + 1).size = x.size := by
        rw [hsz]
        simp only [hpow, ↓reduceIte]
      rw [hf.apply_succ_of_lam_eq (by simp only [hsz0]), ih, hsz0]

/-- Explicit closed form of strict linear length-ODE ($\ell\text{-ODE}_1$)
$\partial f / \partial \ell = f + k$:
$f(x, y) = 2^{\mathrm{size}(x)} g(y) +
  \sum_{m < \mathrm{size}(x)} 2^{\mathrm{size}(x) - 1 - m} k(2^m - 1, y)$. -/
theorem lengthODE1_closed_form {g : Y → ℕ} {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsLambdaODE (fun y ↦ (g y : ℤ)) (fun x _ ↦ (x.size : ℤ))
      (fun x y z ↦ z + (k x y : ℤ)) (fun x y ↦ (f x y : ℤ)))
    (x : ℕ) (y : Y) :
    f x y =
      2 ^ x.size * g y +
        ∑ m ∈ Finset.range x.size, 2 ^ (x.size - 1 - m) * k (2 ^ m - 1) y := by
  have hiter := hf.eq_natSizeIter x y
  suffices hgen : ∀ L : ℕ,
      natSizeIter (fun y ↦ (g y : ℤ)) (fun x y z ↦ z + (k x y : ℤ)) L y =
        ((2 ^ L * g y + ∑ m ∈ Finset.range L, 2 ^ (L - 1 - m) * k (2 ^ m - 1) y : ℕ) : ℤ) by
    rw [hgen x.size] at hiter
    exact Int.ofNat.inj hiter
  intro L
  induction L with
  | zero =>
    simp only [natSizeIter_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ L ihL =>
    rw [natSizeIter_succ, ihL]
    have hsum :
        ∑ m ∈ Finset.range (L + 1), 2 ^ (L - m) * k (2 ^ m - 1) y =
          2 * (∑ m ∈ Finset.range L, 2 ^ (L - 1 - m) * k (2 ^ m - 1) y) + k (2 ^ L - 1) y := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + k (2 ^ L - 1) y) (Finset.sum_congr rfl fun m hm ↦ ?_)
      have hlt : m < L := Finset.mem_range.mp hm
      have hexp : L - m = (L - 1 - m) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsum, pow_succ]
    push_cast
    ring

-- Non-vacuity sanity witnesses (kept unnamed `example` per PaperLib hygiene).
example :
    let f := lambdaODESolution (fun _ : Unit ↦ (1 : ℤ)) (fun x _ ↦ (x : ℤ))
      (fun x _ z ↦ z * (if x = 1 then -1 else 0))
    f 1 () = 1 ∧ f 2 () = 0 := by
  decide

example :
    let f : ℕ → Unit → ℕ := fun x _ ↦ (2 + x) % 3
    IsModCountingODE 3 (fun _ ↦ 2) (fun _ _ ↦ 1) f ∧ f 2 () = 1 := by
  refine ⟨⟨by decide, fun _ ↦ by decide, fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun x _ ↦ ?_⟩, rfl⟩
  omega

end BinaryLengthScale

end PaperLib.DifferenceEquation
