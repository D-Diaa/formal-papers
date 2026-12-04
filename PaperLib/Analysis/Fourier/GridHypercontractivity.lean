/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Analysis and Bernoulli Noise Hypercontractivity on Finite Cyclic Grids

This module develops discrete Fourier analysis on `(Fin n → ZMod s)`, real-valued shift correlation,
and an elementary self-contained proof of $(q', 2)$-hypercontractivity and Bernoulli small-set
expansion over $\mathbb{Z}_s^n$ for all $s \ge 2$, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FourierAnalysis.gridSupport`, `PaperLib.FourierAnalysis.gridWeight`: support and Hamming
  weight `#α` of `α : Fin n → ZMod s`.
- `PaperLib.FourierAnalysis.gridChar`, `PaperLib.FourierAnalysis.gridFourierCoeff`: characters
  `χ_α(x) = ∏ i, ZMod.stdAddChar (α i * x i)` and normalized Fourier coefficients
  `f̂(α) = s⁻ⁿ ∑ x, f(x) · star (χ_α(x))` on `(Fin n → ZMod s) → ℂ`.
- `PaperLib.FourierAnalysis.bernoulliNoiseOp`, `PaperLib.FourierAnalysis.bernoulliNoiseCorr`:
  Bernoulli noise operator and correlation of real-valued functions on `Fin n → ZMod s`.

## Main results

- `PaperLib.FourierAnalysis.gridChar_zero_left`, `PaperLib.FourierAnalysis.gridChar_zero_right`,
  `PaperLib.FourierAnalysis.gridChar_add_left`, `PaperLib.FourierAnalysis.gridChar_add_right`,
  `PaperLib.FourierAnalysis.sum_gridChar`, `PaperLib.FourierAnalysis.fourier_inversion_grid`,
  `PaperLib.FourierAnalysis.parseval_grid`: character orthogonality, Fourier inversion, and
  Parseval's identity on `Fin n → ZMod s`.
- `PaperLib.FourierAnalysis.expect_mul_shift_eq_sum_fourierCoeff_sq`: real-valued shift stability
  `𝔼_{x}[f(x) f(x + y)] = ∑_α ‖f̂(α)‖² χ_α(y)`.
- `PaperLib.FourierAnalysis.bernoulliNoise_hypercontractivity`,
  `PaperLib.FourierAnalysis.bernoulli_small_set_expansion`: $(q', 2)$-hypercontractivity and
  Bernoulli small-set expansion `Pr[x ∈ A ∧ y ∈ A] ≤ δ ^ (2 - 2 / q)` for `s ≥ 2`, `q ≥ 2`, and
  `0 ≤ ρ ≤ (1 / (q - 1)) * (1 / s) ^ (1 - 2 / q)`.

## References

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  doi:10.1017/CBO9781139814782.
- P. Wolff, *Hypercontractivity of simple random variables*, Studia Mathematica **180** (2007),
  no. 3, 219–236, doi:10.4064/sm180-3-3.

## Tags

discrete Fourier analysis, hypercontractivity, small-set expansion, noise stability, cyclic grids
-/

public section

noncomputable section

open Finset Filter
open scoped BigOperators Topology

namespace PaperLib.FourierAnalysis

/-! ### 1. Characters, Orthogonality, Inversion, Parseval, and Noise Stability -/

/-- Coordinate support `{i : Fin n | α i ≠ 0}` of a frequency `α : Fin n → ZMod s`. -/
def gridSupport {s n : ℕ} (α : Fin n → ZMod s) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun i ↦ α i ≠ 0

/-- Hamming weight `#α = |{i : Fin n | α i ≠ 0}|` of `α : Fin n → ZMod s`. -/
def gridWeight {s n : ℕ} (α : Fin n → ZMod s) : ℕ :=
  (gridSupport α).card

@[simp]
theorem mem_gridSupport {s n : ℕ} {α : Fin n → ZMod s} {i : Fin n} :
    i ∈ gridSupport α ↔ α i ≠ 0 := by
  classical simp [gridSupport]

@[simp]
theorem gridWeight_zero {s n : ℕ} : gridWeight (0 : Fin n → ZMod s) = 0 := by
  classical simp [gridWeight, gridSupport]

/-- `gridWeight α` equals `(gridSupport α).card`. -/
theorem gridWeight_eq_card_gridSupport {s n : ℕ} (α : Fin n → ZMod s) :
    gridWeight α = (gridSupport α).card := by
  unfold gridWeight; rfl

/-- `gridWeight α` equals the cardinality of `{i : Fin n | α i ≠ 0}`. -/
theorem gridWeight_eq_card_filter {s n : ℕ} (α : Fin n → ZMod s) :
    gridWeight α = (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card := by
  unfold gridWeight gridSupport
  congr 1

/-- Product character `χ_α(x) = ∏ i : Fin n, ZMod.stdAddChar (α i * x i)` on `Fin n → ZMod s`. -/
def gridChar {s n : ℕ} [NeZero s] (α x : Fin n → ZMod s) : ℂ :=
  ∏ i : Fin n, ZMod.stdAddChar (α i * x i)

/-- Product expansion of `gridChar α x` over `i : Fin n`. -/
theorem gridChar_eq_prod {s n : ℕ} [NeZero s] (α x : Fin n → ZMod s) :
    gridChar α x = ∏ i : Fin n, ZMod.stdAddChar (α i * x i) := by
  unfold gridChar; rfl

/-- Normalized Fourier coefficient `f̂(α) = s⁻ⁿ ∑ x, f(x) · star (χ_α(x))`. -/
def gridFourierCoeff {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℂ)
    (α : Fin n → ZMod s) : ℂ :=
  (1 / ((s : ℂ) ^ n)) * ∑ x : Fin n → ZMod s, f x * star (gridChar α x)

/-- Sum expansion of `gridFourierCoeff f α` over `x : Fin n → ZMod s`. -/
theorem gridFourierCoeff_eq_sum {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℂ)
    (α : Fin n → ZMod s) :
    gridFourierCoeff f α =
      (1 / ((s : ℂ) ^ n)) * ∑ x : Fin n → ZMod s, f x * star (gridChar α x) := by
  unfold gridFourierCoeff; rfl

@[simp]
theorem gridChar_zero_left {s n : ℕ} [NeZero s] (x : Fin n → ZMod s) :
    gridChar 0 x = 1 := by
  simp [gridChar]

@[simp]
theorem gridChar_zero_right {s n : ℕ} [NeZero s] (α : Fin n → ZMod s) :
    gridChar α 0 = 1 := by
  simp [gridChar]

/-- Additivity of `gridChar` in the frequency argument: `χ_{α + β}(x) = χ_α(x) * χ_β(x)`. -/
theorem gridChar_add_left {s n : ℕ} [NeZero s] (α β x : Fin n → ZMod s) :
    gridChar (α + β) x = gridChar α x * gridChar β x := by
  unfold gridChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [add_mul, AddChar.map_add_eq_mul]

/-- Additivity of `gridChar` in the spatial argument: `χ_α(x + y) = χ_α(x) * χ_α(y)`. -/
theorem gridChar_add_right {s n : ℕ} [NeZero s] (α x y : Fin n → ZMod s) :
    gridChar α (x + y) = gridChar α x * gridChar α y := by
  unfold gridChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [mul_add, AddChar.map_add_eq_mul]

/-- Symmetry of `gridChar`: `χ_α(x) = χ_x(α)`. -/
theorem gridChar_comm {s n : ℕ} [NeZero s] (α x : Fin n → ZMod s) :
    gridChar α x = gridChar x α := by
  unfold gridChar
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- Complex conjugation negates the argument of `ZMod.stdAddChar`. -/
private lemma star_stdAddChar {s : ℕ} [NeZero s] (z : ZMod s) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  have hinv : ZMod.toCircle (-z) = (ZMod.toCircle z)⁻¹ := by
    apply mul_left_cancel (a := ZMod.toCircle z)
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_inv_cancel]
  rw [hinv, Complex.star_def]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle z)).symm

/-- Conjugating `gridChar α x` negates the frequency argument: `star (χ_α(x)) = χ_{-α}(x)`. -/
theorem star_gridChar {s n : ℕ} [NeZero s] (α x : Fin n → ZMod s) :
    star (gridChar α x) = gridChar (-α) x := by
  unfold gridChar
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [star_stdAddChar]

/-- Conjugating `gridChar α x` negates the spatial argument: `star (χ_α(x)) = χ_α(-x)`. -/
theorem star_gridChar_right {s n : ℕ} [NeZero s] (α x : Fin n → ZMod s) :
    star (gridChar α x) = gridChar α (-x) := by
  unfold gridChar
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [star_stdAddChar]

/-- 1D character sum over `ZMod s`: `∑ y : ZMod s, ZMod.stdAddChar (β * y) = s` if `β = 0` else `0`.
-/
theorem sum_stdAddChar_mul {s : ℕ} [NeZero s] (β : ZMod s) :
    ∑ y : ZMod s, ZMod.stdAddChar (β * y) = if β = 0 then (s : ℂ) else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    simp [ZMod.card]
  · simp only [hβ, ↓reduceIte]
    have hshift : ZMod.stdAddChar β * ∑ y : ZMod s, ZMod.stdAddChar (β * y) =
        ∑ y : ZMod s, ZMod.stdAddChar (β * y) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod s)) _ _ fun y ↦ ?_
      simp [mul_add, mul_comm (ZMod.stdAddChar β), AddChar.map_add_eq_mul]
    have hne1 : ZMod.stdAddChar β ≠ 1 := by
      intro h1
      rw [← (ZMod.stdAddChar (N := s)).map_zero_eq_one] at h1
      exact hβ (ZMod.injective_stdAddChar h1)
    have hsub : (ZMod.stdAddChar β - 1) * ∑ y : ZMod s, ZMod.stdAddChar (β * y) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

/-- `n`-dimensional character sum: `∑ x, χ_α(x) = s^n` if `α = 0` and `0` otherwise. -/
theorem sum_gridChar {s n : ℕ} [NeZero s] (α : Fin n → ZMod s) :
    ∑ x : Fin n → ZMod s, gridChar α x = if α = 0 then ((s : ℂ) ^ n) else 0 := by
  unfold gridChar
  rw [← Fintype.prod_sum (fun i y ↦ ZMod.stdAddChar (α i * y))]
  simp_rw [sum_stdAddChar_mul]
  by_cases hα : α = 0
  · subst hα
    simp
  · simp only [hα, ↓reduceIte]
    have hex : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Fourier inversion on `(Fin n → ZMod s) → ℂ`. -/
theorem fourier_inversion_grid {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℂ)
    (x : Fin n → ZMod s) :
    ∑ α : Fin n → ZMod s, gridFourierCoeff f α * gridChar α x = f x := by
  have hs_ne : ((s : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne s))
  unfold gridFourierCoeff
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → ZMod s,
      (∑ α : Fin n → ZMod s, f y * star (gridChar α y) * gridChar α x) =
        if y = x then ((s : ℂ) ^ n) * f x else 0 := by
    intro y
    have hrew : (∑ α : Fin n → ZMod s, f y * star (gridChar α y) * gridChar α x) =
        f y * ∑ α : Fin n → ZMod s, gridChar (x - y) α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_assoc, star_gridChar_right, ← gridChar_add_right, gridChar_comm]
      congr 2
      abel
    rw [hrew, sum_gridChar]
    by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp

/-- Parseval's identity on `(Fin n → ZMod s) → ℂ`:
`(1 / s^n) ∑ x, ‖f x‖² = ∑ α, ‖f̂(α)‖²`. -/
theorem parseval_grid {s n : ℕ} [NeZero s] (f : (Fin n → ZMod s) → ℂ) :
    (1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, ‖f x‖ ^ 2 =
      ∑ α : Fin n → ZMod s, ‖gridFourierCoeff f α‖ ^ 2 := by
  have hs_ne : ((s : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne s))
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
  simp_rw [hnorm_sq]
  calc (1 / (s : ℂ) ^ n) * ∑ x : Fin n → ZMod s, f x * star (f x)
    _ = (1 / (s : ℂ) ^ n) * ∑ x : Fin n → ZMod s,
          f x * star (∑ α : Fin n → ZMod s, gridFourierCoeff f α * gridChar α x) := by
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [fourier_inversion_grid]
    _ = ∑ α : Fin n → ZMod s,
          star (gridFourierCoeff f α) *
            ((1 / (s : ℂ) ^ n) * ∑ x : Fin n → ZMod s, f x * star (gridChar α x)) := by
        simp_rw [star_sum, star_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
    _ = ∑ α : Fin n → ZMod s, gridFourierCoeff f α * star (gridFourierCoeff f α) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        unfold gridFourierCoeff
        ring

/-- Real-valued shift correlation via Fourier spectrum: for any real-valued
`f : (Fin n → ZMod s) → ℝ` and shift `y : Fin n → ZMod s`,
`((1 / s^n) ∑ x, f(x) f(x + y) : ℂ) = ∑ α, (‖f̂(α)‖² : ℂ) * χ_α(y)`. -/
theorem expect_mul_shift_eq_sum_fourierCoeff_sq {s n : ℕ} [NeZero s]
    (f : (Fin n → ZMod s) → ℝ) (y : Fin n → ZMod s) :
    (((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, f x * f (x + y) : ℝ) : ℂ) =
      ∑ α : Fin n → ZMod s,
        (‖gridFourierCoeff (fun x ↦ (f x : ℂ)) α‖ ^ 2 : ℂ) * gridChar α y := by
  let fc : (Fin n → ZMod s) → ℂ := fun x ↦ (f x : ℂ)
  have hreal_star : ∀ x, fc x = star (fc x) := fun x ↦ by simp [fc]
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
  push_cast
  calc (1 / (s : ℂ) ^ n) * ∑ x : Fin n → ZMod s, fc x * fc (x + y)
    _ = (1 / (s : ℂ) ^ n) * ∑ x : Fin n → ZMod s,
          fc x * (∑ α : Fin n → ZMod s, gridFourierCoeff fc α * gridChar α (x + y)) := by
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [fourier_inversion_grid]
    _ = ∑ α : Fin n → ZMod s,
          gridFourierCoeff fc α *
            ((1 / (s : ℂ) ^ n) * ∑ x : Fin n → ZMod s, fc x * gridChar α x) *
            gridChar α y := by
        simp_rw [gridChar_add_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
    _ = ∑ α : Fin n → ZMod s, (‖gridFourierCoeff fc α‖ ^ 2 : ℂ) * gridChar α y := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        congr 1
        rw [hnorm_sq]
        congr 1
        unfold gridFourierCoeff
        rw [star_mul, mul_comm, star_sum]
        have hs_star : star (1 / (s : ℂ) ^ n) = 1 / (s : ℂ) ^ n := by simp
        rw [hs_star]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [star_mul, star_star, ← hreal_star x, mul_comm]

/-! ### 2. Bernoulli Noise Operator, $(q', 2)$-Hypercontractivity, and Small-Set Expansion -/

/-- Bernoulli noise operator `(T_ρ f)(x)` with retention parameter `ρ`: at each coordinate, retains
`x_i` with weight `ρ` and resamples uniformly from `ZMod s` with weight `1 - ρ` (corresponding to
changing to a uniformly random different value with probability `ν = (1 - 1 / s)(1 - ρ)`). -/
def bernoulliNoiseOp {s n : ℕ} [NeZero s] (ρ : ℝ) (f : (Fin n → ZMod s) → ℝ) :
    (Fin n → ZMod s) → ℝ :=
  fun x ↦ (1 / ((s : ℝ) ^ n)) *
    ∑ z : Fin n → ZMod s,
      (∏ i : Fin n, (ρ * (if z i = x i then (s : ℝ) else 0) + (1 - ρ))) * f z

/-- Bernoulli noise correlation `𝔼_{x, y ~ N_ν(x)}[f(x) f(y)]` with retention `ρ` (noise
`ν = (1 - 1 / s)(1 - ρ)`). -/
def bernoulliNoiseCorr {s n : ℕ} [NeZero s] (ρ : ℝ) (f : (Fin n → ZMod s) → ℝ) : ℝ :=
  (1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, f x * bernoulliNoiseOp ρ f x

/-- Fourier diagonalization of `bernoulliNoiseCorr`:
`bernoulliNoiseCorr ρ f = ∑ α, ‖f̂(α)‖² * ρ ^ (#α)`. -/
theorem bernoulliNoiseCorr_eq_sum_fourierCoeff {s n : ℕ} [NeZero s]
    (ρ : ℝ) (f : (Fin n → ZMod s) → ℝ) :
    bernoulliNoiseCorr ρ f =
      ∑ α : Fin n → ZMod s,
        ‖gridFourierCoeff (fun x ↦ (f x : ℂ)) α‖ ^ 2 * ρ ^ gridWeight α := by
  let fc : (Fin n → ZMod s) → ℂ := fun x ↦ (f x : ℂ)
  let K : (Fin n → ZMod s) → ℝ := fun u ↦
    (1 / ((s : ℝ) ^ n)) * ∏ i : Fin n, (ρ * (if u i = 0 then (s : ℝ) else 0) + (1 - ρ))
  have hshift_form : bernoulliNoiseCorr ρ f =
      ∑ u : Fin n → ZMod s, K u *
        ((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, f x * f (x + u)) := by
    unfold bernoulliNoiseCorr bernoulliNoiseOp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s,
      ∑ u : Fin n → ZMod s,
        (1 / ((s : ℝ) ^ n)) *
        (∏ i : Fin n, (ρ * (if u i = 0 then (s : ℝ) else 0) + (1 - ρ))) *
        (f x * f (x + u)))
    · rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u ↦ ?_).symm
      have heq_xu : Equiv.addLeft x u = x + u := rfl
      rw [heq_xu]
      have hprod_eq : (∏ i : Fin n,
          (ρ * (if (x + u) i = x i then (s : ℝ) else 0) + (1 - ρ))) =
          ∏ i : Fin n, (ρ * (if u i = 0 then (s : ℝ) else 0) + (1 - ρ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Pi.add_apply]
        by_cases hu : u i = 0
        · simp [hu]
        · have hne : x i + u i ≠ x i :=
            fun h ↦ hu (add_left_cancel (h.trans (add_zero (x i)).symm))
          simp [hu, hne]
      rw [hprod_eq]
      ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [K]
      ring
  apply Complex.ofReal_injective
  rw [hshift_form, Complex.ofReal_sum]
  conv_lhs =>
    arg 2; ext u
    rw [Complex.ofReal_mul, expect_mul_shift_eq_sum_fourierCoeff_sq f u]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfactor : (∑ u : Fin n → ZMod s,
      (K u : ℂ) * ((‖gridFourierCoeff fc α‖ : ℂ) ^ 2 * gridChar α u)) =
      (‖gridFourierCoeff fc α‖ : ℂ) ^ 2 * ∑ u : Fin n → ZMod s, (K u : ℂ) * gridChar α u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hfactor]
  congr 1
  dsimp [K]
  push_cast
  have hite_cast : ∀ b : ZMod s,
      ((if b = 0 then (s : ℝ) else 0 : ℝ) : ℂ) = if b = 0 then (s : ℂ) else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [hite_cast]
  unfold gridChar
  have hsum_prod : (∑ u : Fin n → ZMod s,
      (1 / (s : ℂ) ^ n) *
        (∏ i : Fin n, ((ρ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ : ℂ)))) *
        (∏ i : Fin n, ZMod.stdAddChar (α i * u i))) =
      ∏ i : Fin n, ((1 / (s : ℂ)) *
        ∑ b : ZMod s, ((ρ : ℂ) * (if b = 0 then (s : ℂ) else 0) + (1 - (ρ : ℂ))) *
          ZMod.stdAddChar (α i * b)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← one_div_pow]
    have hpull : (∑ u : Fin n → ZMod s,
        (1 / (s : ℂ)) ^ n *
          (∏ i : Fin n, ((ρ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ : ℂ)))) *
          (∏ i : Fin n, ZMod.stdAddChar (α i * u i))) =
        (1 / (s : ℂ)) ^ n * ∑ u : Fin n → ZMod s,
          ∏ i : Fin n, (((ρ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ : ℂ))) *
            ZMod.stdAddChar (α i * u i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    rw [one_div_pow] at *
    rw [hpull]
    congr 1
    exact (Fintype.prod_sum (fun i b ↦
      ((ρ : ℂ) * (if b = 0 then (s : ℂ) else 0) + (1 - (ρ : ℂ))) *
        ZMod.stdAddChar (α i * b))).symm
  rw [hsum_prod]
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have h1d : ∀ i : Fin n,
      (1 / (s : ℂ)) *
        (∑ b : ZMod s, ((ρ : ℂ) * (if b = 0 then (s : ℂ) else 0) + (1 - (ρ : ℂ))) *
          ZMod.stdAddChar (α i * b)) =
      if α i = 0 then 1 else (ρ : ℂ) := by
    intro i
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ b : ZMod s, (ρ : ℂ) * (if b = 0 then (s : ℂ) else 0) *
        ZMod.stdAddChar (α i * b)) = (ρ : ℂ) * (s : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ 0))
    have h2 : (∑ b : ZMod s, (1 - (ρ : ℂ)) * ZMod.stdAddChar (α i * b)) =
        (1 - (ρ : ℂ)) * if α i = 0 then (s : ℂ) else 0 := by
      rw [← Finset.mul_sum, sum_stdAddChar_mul]
    rw [h1, h2]
    by_cases hαi : α i = 0
    · simp only [hαi, ↓reduceIte]; field_simp; ring
    · simp only [hαi, ↓reduceIte, mul_zero, add_zero]; field_simp
  simp_rw [h1d]
  classical
  unfold gridWeight gridSupport
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ α i ≠ 0)]
  have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0),
      if α i = 0 then (1 : ℂ) else (ρ : ℂ)) =
      (ρ : ℂ) ^ (Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0)).card := by
    trans (∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0), (ρ : ℂ))
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    · simp
  have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ α i ≠ 0),
      if α i = 0 then (1 : ℂ) else (ρ : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have h0 : α i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    simp [h0]
  rw [hp1, hp2, mul_one]

/-- Key algebraic lemma for biased 2-point hypercontractivity: for `0 < lam ≤ 1 / 2` and
`0 < θ < 1`, `(2 - θ) * lam ^ θ + θ * (1 - lam) ≤ 2 ^ (1 - θ)`. -/
private lemma biased_rpow_coeff_le {lam θ : ℝ} (hlam0 : 0 < lam) (hlam_half : lam ≤ 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (2 - θ) * lam ^ θ + θ * (1 - lam) ≤ (2 : ℝ) ^ (1 - θ) := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
    (by linarith : 0 ≤ 2 * lam) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
  rw [Real.one_rpow, mul_one, Real.mul_rpow (by norm_num) hlam0.le] at hamgm
  have h2θ_pos : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
  have h2_inv : (2 : ℝ) ^ (-θ) = ((2 : ℝ) ^ θ)⁻¹ := Real.rpow_neg (by norm_num) θ
  have hlam_pow : lam ^ θ ≤ (2 : ℝ) ^ (-θ) * (2 * θ * lam + (1 - θ)) := by
    rw [h2_inv, inv_mul_eq_div, le_div_iff₀' h2θ_pos]
    linarith
  have h2_one_sub : (2 : ℝ) ^ (1 - θ) = 2 * (2 : ℝ) ^ (-θ) := by
    rw [show (1 : ℝ) - θ = 1 + (-θ) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2_neg_ge_half : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-θ) := by
    have h1 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-θ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h1
    norm_num at h1
    exact h1
  have hslop_nonneg : 0 ≤ θ * ((2 - θ) * (2 : ℝ) ^ (1 - θ) - 1) * (1 / 2 - lam) := by
    have h_a : 1 ≤ (2 : ℝ) ^ (1 - θ) := by rw [h2_one_sub]; linarith
    have h_b : 1 ≤ 2 - θ := by linarith
    have h_ab : 1 ≤ (2 - θ) * (2 : ℝ) ^ (1 - θ) := by nlinarith
    exact mul_nonneg (mul_nonneg hθ0.le (by linarith)) (by linarith)
  calc (2 - θ) * lam ^ θ + θ * (1 - lam)
    _ ≤ (2 - θ) * ((2 : ℝ) ^ (-θ) * (2 * θ * lam + (1 - θ))) + θ * (1 - lam) := by
        nlinarith [hlam_pow]
    _ = ((2 - θ) * (2 : ℝ) ^ (-θ) + θ / 2) -
          θ * ((2 - θ) * (2 : ℝ) ^ (1 - θ) - 1) * (1 / 2 - lam) := by
        rw [h2_one_sub]; ring
    _ ≤ (2 - θ) * (2 : ℝ) ^ (-θ) + θ / 2 := by linarith
    _ = (2 : ℝ) ^ (1 - θ) - θ * ((2 : ℝ) ^ (-θ) - 1 / 2) := by
        rw [h2_one_sub]; ring
    _ ≤ (2 : ℝ) ^ (1 - θ) := by nlinarith

/-- Biased 2-point $(p, 2)$-hypercontractivity inequality for `1 < p < 2`, `0 < lam ≤ 1 / 2`,
`0 ≤ ρ ≤ (p - 1) * lam ^ (2 / p - 1)`, and `0 ≤ b ≤ a`. -/
private lemma two_point_biased_hypercontractivity {p lam ρ a b : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam0 : 0 < lam) (hlam_half : lam ≤ 1 / 2)
    (_hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (p - 1) * lam ^ (2 / p - 1))
    (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (1 - ρ) * (lam * a + (1 - lam) * b) ^ 2 + ρ * (lam * a ^ 2 + (1 - lam) * b ^ 2) ≤
      (lam * a ^ p + (1 - lam) * b ^ p) ^ (2 / p) := by
  let ρ₀ : ℝ := (p - 1) * lam ^ (2 / p - 1)
  have hmono_ρ :
      (1 - ρ) * (lam * a + (1 - lam) * b) ^ 2 + ρ * (lam * a ^ 2 + (1 - lam) * b ^ 2) ≤
        (1 - ρ₀) * (lam * a + (1 - lam) * b) ^ 2 + ρ₀ * (lam * a ^ 2 + (1 - lam) * b ^ 2) := by
    have hdiff : (lam * a ^ 2 + (1 - lam) * b ^ 2) - (lam * a + (1 - lam) * b) ^ 2 =
        lam * (1 - lam) * (a - b) ^ 2 := by ring
    have hnonneg : 0 ≤ lam * (1 - lam) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hlam0.le (by linarith)) (sq_nonneg _)
    nlinarith
  refine hmono_ρ.trans ?_
  have hnorm : ∀ x : ℝ, 1 ≤ x →
      (1 - ρ₀) * (lam * x + (1 - lam)) ^ 2 + ρ₀ * (lam * x ^ 2 + (1 - lam)) ≤
        (lam * x ^ p + (1 - lam)) ^ (2 / p) := by
    intro x hx
    let θ : ℝ := 2 - 2 / p
    have hθ0 : 0 < θ := by
      dsimp [θ]
      have : 2 / p < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hθ1 : θ < 1 := by
      dsimp [θ]
      have : 1 < 2 / p := (one_lt_div (by linarith)).mpr hp2
      linarith
    have hconst_cmp : lam + ρ₀ * (1 - lam) ≤ (p / 2) * (2 * lam) ^ (2 / p - 1) := by
      have h1 := biased_rpow_coeff_le hlam0 hlam_half hθ0 hθ1
      have hlam_1sub : 0 < lam ^ (1 - θ) := Real.rpow_pos_of_pos hlam0 (1 - θ)
      have hmul := mul_le_mul_of_nonneg_right h1 hlam_1sub.le
      have h1_sub_eq : 1 - θ = 2 / p - 1 := by dsimp [θ]; ring
      have h2_sub_eq : 2 - θ = 2 / p := by dsimp [θ]; ring
      have hlam_split : lam ^ θ * lam ^ (1 - θ) = lam := by
        rw [← Real.rpow_add hlam0]
        ring_nf
        exact Real.rpow_one lam
      have hlhs_rew : ((2 - θ) * lam ^ θ + θ * (1 - lam)) * lam ^ (1 - θ) =
          (2 / p) * (lam + ρ₀ * (1 - lam)) := by
        calc ((2 - θ) * lam ^ θ + θ * (1 - lam)) * lam ^ (1 - θ)
          _ = (2 - θ) * (lam ^ θ * lam ^ (1 - θ)) + θ * lam ^ (1 - θ) * (1 - lam) := by ring
          _ = (2 / p) * lam + ((2 / p) * (p - 1)) * lam ^ (2 / p - 1) * (1 - lam) := by
              rw [hlam_split, h2_sub_eq, h1_sub_eq]
              have hθ_eq : θ = (2 / p) * (p - 1) := by
                dsimp [θ]; field_simp
              rw [hθ_eq]
          _ = (2 / p) * (lam + ρ₀ * (1 - lam)) := by dsimp [ρ₀]; ring
      have hrhs_rew : (2 : ℝ) ^ (1 - θ) * lam ^ (1 - θ) = (2 * lam) ^ (2 / p - 1) := by
        rw [← Real.mul_rpow (by norm_num) hlam0.le, h1_sub_eq]
      rw [hlhs_rew, hrhs_rew] at hmul
      have hp_pos : 0 < p := by linarith
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ p / 2)
      have hcancel : (p / 2) * ((2 / p) * (lam + ρ₀ * (1 - lam))) = lam + ρ₀ * (1 - lam) := by
        field_simp
      linarith
    let g : ℝ → ℝ := fun s ↦ lam * s ^ p + (1 - lam)
    let ψ : ℝ → ℝ := fun s ↦ (g s) ^ (2 / p)
    let Q : ℝ → ℝ := fun s ↦ (1 - ρ₀) * (lam * s + (1 - lam)) ^ 2 + ρ₀ * (lam * s ^ 2 + (1 - lam))
    let f_prod : ℝ → ℝ := fun s ↦ (g s) ^ (2 / p - 1) * s ^ (p - 1)
    let Q' : ℝ → ℝ := fun s ↦ 2 * lam * ((1 - ρ₀) * (lam * s + (1 - lam)) + ρ₀ * s)
    let Δ' : ℝ → ℝ := fun s ↦ 2 * lam * f_prod s - Q' s
    let Δ : ℝ → ℝ := fun s ↦ ψ s - Q s
    have hg_pos : ∀ s ≥ 1, 0 < g s := fun s hs ↦ by
      dsimp [g]
      have : 0 < s ^ p := Real.rpow_pos_of_pos (by linarith) p
      nlinarith
    have hderiv_g : ∀ s ≥ 1, HasDerivAt g (lam * (p * s ^ (p - 1))) s := fun s hs ↦ by
      have hs0 : s ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs0)
      convert (h1.const_mul lam).add_const (1 - lam) using 1
    have hderiv_ψ : ∀ s ≥ 1, HasDerivAt ψ (2 * lam * f_prod s) s := fun s hs ↦ by
      have hg_ne : g s ≠ 0 := (hg_pos s hs).ne'
      have h1 := HasDerivAt.rpow_const (hderiv_g s hs) (p := 2 / p) (Or.inl hg_ne)
      convert h1 using 1
      dsimp [f_prod]
      have hp_ne : p ≠ 0 := by linarith
      field_simp
    have hderiv_Q : ∀ s : ℝ, HasDerivAt Q (Q' s) s := fun s ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * t + (1 - lam)) lam s := by
        simpa using ((hasDerivAt_id s).const_mul lam).add_const (1 - lam)
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - ρ₀) * (lam * t + (1 - lam)) ^ 2)
          ((1 - ρ₀) * (2 * (lam * s + (1 - lam)) ^ (2 - 1) * lam)) s :=
        (h1.pow 2).const_mul (1 - ρ₀)
      have h3 : HasDerivAt (fun t : ℝ ↦ ρ₀ * (lam * t ^ 2 + (1 - lam)))
          (ρ₀ * (lam * (2 * s ^ (2 - 1)))) s :=
        (((hasDerivAt_pow 2 s).const_mul lam).add_const (1 - lam)).const_mul ρ₀
      convert h2.add h3 using 1
      dsimp [Q']
      ring
    have hderiv_fprod : ∀ s ≥ 1,
        HasDerivAt f_prod
          ((g s) ^ (2 / p - 2) * s ^ (p - 2) * (lam * s ^ p + (p - 1) * (1 - lam))) s := by
      intro s hs
      have hs_pos : 0 < s := by linarith
      have hg_s_pos : 0 < g s := hg_pos s hs
      have hf1 : HasDerivAt (fun t ↦ (g t) ^ (2 / p - 1))
          ((2 / p - 1) * (g s) ^ (2 / p - 1 - 1) * (lam * (p * s ^ (p - 1)))) s := by
        convert HasDerivAt.rpow_const (hderiv_g s hs) (p := 2 / p - 1) (Or.inl hg_s_pos.ne') using 1
        ring
      have hf2 : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * s ^ (p - 1 - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
      convert hf1.mul hf2 using 1
      have hsub1 : (2 / p - 1 - 1 : ℝ) = 2 / p - 2 := by ring
      have hsub2 : (p - 1 - 1 : ℝ) = p - 2 := by ring
      rw [hsub1, hsub2]
      have hs_pow : s ^ (p - 1) * s ^ (p - 1) = s ^ p * s ^ (p - 2) := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
        congr 1; ring
      have hg_pow : (g s) ^ (2 / p - 1) = (g s) ^ (2 / p - 2) * g s := by
        have : (2 / p - 1 : ℝ) = (2 / p - 2) + 1 := by ring
        rw [this, Real.rpow_add hg_s_pos, Real.rpow_one]
      have hp_mul : (2 / p - 1) * p = 2 - p := by
        have hp_ne : p ≠ 0 := by linarith
        field_simp
      calc (g s) ^ (2 / p - 2) * s ^ (p - 2) * (lam * s ^ p + (p - 1) * (1 - lam))
        _ = ((2 - p) * lam * (g s) ^ (2 / p - 2) * (s ^ p * s ^ (p - 2))) +
              ((g s) ^ (2 / p - 2) * g s) * ((p - 1) * s ^ (p - 2)) := by
            dsimp [g]; ring
        _ = (2 / p - 1) * (g s) ^ (2 / p - 2) * (lam * (p * s ^ (p - 1))) * s ^ (p - 1) +
              (g s) ^ (2 / p - 1) * ((p - 1) * s ^ (p - 2)) := by
            rw [← hs_pow, ← hg_pow, ← hp_mul]
            ring
    have hderiv_Q' : ∀ s : ℝ, HasDerivAt Q' (2 * lam * (lam + ρ₀ * (1 - lam))) s := fun s ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * t + (1 - lam)) lam s := by
        simpa using ((hasDerivAt_id s).const_mul lam).add_const (1 - lam)
      have h2 : HasDerivAt Q' (2 * lam * ((1 - ρ₀) * lam + ρ₀ * 1)) s :=
        (((h1.const_mul (1 - ρ₀)).add ((hasDerivAt_id s).const_mul ρ₀)).const_mul (2 * lam))
      convert h2 using 1
      ring
    have hfprod'_ge : ∀ s ≥ 1,
        (p / 2) * (2 * lam) ^ (2 / p - 1) ≤
          (g s) ^ (2 / p - 2) * s ^ (p - 2) * (lam * s ^ p + (p - 1) * (1 - lam)) := by
      intro s hs
      have hs_pos : 0 < s := by linarith
      have hg_s_pos : 0 < g s := hg_pos s hs
      have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs_pos p
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
        hg_s_pos.le (by positivity : 0 ≤ 2 * lam * s ^ p) (by ring)
      have h1_sub : 1 - θ = 2 / p - 1 := by dsimp [θ]; ring
      have hrhs_amgm : θ * g s + (1 - θ) * (2 * lam * s ^ p) =
          (2 / p) * (lam * s ^ p + (p - 1) * (1 - lam)) := by
        dsimp [θ, g]
        have hp_ne : p ≠ 0 := by linarith
        field_simp
        ring
      rw [hrhs_amgm, h1_sub, Real.mul_rpow (by positivity : 0 ≤ 2 * lam) hsp_pos.le] at hamgm
      have hfac_pos : 0 < (p / 2) * (g s) ^ (2 / p - 2) * s ^ (p - 2) := by
        have h1 : 0 < (g s) ^ (2 / p - 2) := Real.rpow_pos_of_pos hg_s_pos _
        have h2 : 0 < s ^ (p - 2) := Real.rpow_pos_of_pos hs_pos _
        positivity
      have hmul := mul_le_mul_of_nonneg_left hamgm hfac_pos.le
      have hlhs_cancel :
          ((p / 2) * (g s) ^ (2 / p - 2) * s ^ (p - 2)) *
            ((g s) ^ θ * ((2 * lam) ^ (2 / p - 1) * (s ^ p) ^ (2 / p - 1))) =
          (p / 2) * (2 * lam) ^ (2 / p - 1) := by
        have hg_c : (g s) ^ (2 / p - 2) * (g s) ^ θ = 1 := by
          rw [← Real.rpow_add hg_s_pos]
          dsimp [θ]
          ring_nf
          exact Real.rpow_zero (g s)
        have hs_c : s ^ (p - 2) * (s ^ p) ^ (2 / p - 1) = 1 := by
          rw [← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
          have hp_ne : p ≠ 0 := by linarith
          have hexp0 : p - 2 + p * (2 / p - 1) = 0 := by field_simp; ring
          rw [hexp0, Real.rpow_zero]
        calc ((p / 2) * (g s) ^ (2 / p - 2) * s ^ (p - 2)) *
              ((g s) ^ θ * ((2 * lam) ^ (2 / p - 1) * (s ^ p) ^ (2 / p - 1)))
          _ = (p / 2) * (2 * lam) ^ (2 / p - 1) *
                ((g s) ^ (2 / p - 2) * (g s) ^ θ) *
                (s ^ (p - 2) * (s ^ p) ^ (2 / p - 1)) := by ring
          _ = (p / 2) * (2 * lam) ^ (2 / p - 1) := by rw [hg_c, hs_c]; ring
      have hrhs_cancel :
          ((p / 2) * (g s) ^ (2 / p - 2) * s ^ (p - 2)) *
            ((2 / p) * (lam * s ^ p + (p - 1) * (1 - lam))) =
          (g s) ^ (2 / p - 2) * s ^ (p - 2) * (lam * s ^ p + (p - 1) * (1 - lam)) := by
        have hp_ne : p ≠ 0 := by linarith
        field_simp
      linarith
    have hderiv_Δ' : ∀ s ≥ 1,
        HasDerivAt Δ'
          (2 * lam * ((g s) ^ (2 / p - 2) * s ^ (p - 2) * (lam * s ^ p + (p - 1) * (1 - lam))) -
            2 * lam * (lam + ρ₀ * (1 - lam))) s :=
      fun s hs ↦ ((hderiv_fprod s hs).const_mul (2 * lam)).sub (hderiv_Q' s)
    have hmono_Δ' : MonotoneOn Δ' (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (fun s hs ↦ (hderiv_Δ' s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv_Δ' s (interior_Ici (a := (1 : ℝ)) ▸ hs).le).hasDerivWithinAt)
        (fun s hs ↦ ?_)
      have hs1 : 1 ≤ s := (interior_Ici (a := (1 : ℝ)) ▸ hs).le
      have h1 := hfprod'_ge s hs1
      nlinarith [hconst_cmp, hlam0]
    have hΔ'_nonneg : ∀ s ≥ 1, 0 ≤ Δ' s := fun s hs ↦ by
      have hΔ'1 : Δ' 1 = 0 := by
        dsimp [Δ', f_prod, g, Q']
        have h11 : lam * (1 : ℝ) ^ p + (1 - lam) = 1 := by simp
        rw [h11, Real.one_rpow, Real.one_rpow]
        ring
      rw [← hΔ'1]
      exact hmono_Δ' (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hs hs
    have hderiv_Δ : ∀ s ≥ 1, HasDerivAt Δ (Δ' s) s :=
      fun s hs ↦ (hderiv_ψ s hs).sub (hderiv_Q s)
    have hmono_Δ : MonotoneOn Δ (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (fun s hs ↦ (hderiv_Δ s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv_Δ s (interior_Ici (a := (1 : ℝ)) ▸ hs).le).hasDerivWithinAt)
        (fun s hs ↦ hΔ'_nonneg s (interior_Ici (a := (1 : ℝ)) ▸ hs).le)
    have hΔ_nonneg : 0 ≤ Δ x := by
      have hΔ1 : Δ 1 = 0 := by
        dsimp [Δ, ψ, g, Q]
        have h11 : lam * (1 : ℝ) ^ p + (1 - lam) = 1 := by simp
        rw [h11, Real.one_rpow]
        ring
      rw [← hΔ1]
      exact hmono_Δ (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hx hx
    dsimp [Δ, ψ, g, Q] at hΔ_nonneg
    linarith
  have hpos_b : ∀ b' : ℝ, 0 < b' → b' ≤ a →
      (1 - ρ₀) * (lam * a + (1 - lam) * b') ^ 2 + ρ₀ * (lam * a ^ 2 + (1 - lam) * b' ^ 2) ≤
        (lam * a ^ p + (1 - lam) * b' ^ p) ^ (2 / p) := by
    intro b' hb'_pos hb'_le
    have hx1 : 1 ≤ a / b' := (one_le_div hb'_pos).mpr hb'_le
    have hn := hnorm (a / b') hx1
    have hmul := mul_le_mul_of_nonneg_left hn (sq_nonneg b')
    have hb'_ne : b' ≠ 0 := hb'_pos.ne'
    have hlhs_eq :
        b' ^ 2 * ((1 - ρ₀) * (lam * (a / b') + (1 - lam)) ^ 2 +
          ρ₀ * (lam * (a / b') ^ 2 + (1 - lam))) =
        (1 - ρ₀) * (lam * a + (1 - lam) * b') ^ 2 + ρ₀ * (lam * a ^ 2 + (1 - lam) * b' ^ 2) := by
      field_simp
    have hrhs_eq :
        b' ^ 2 * (lam * (a / b') ^ p + (1 - lam)) ^ (2 / p) =
          (lam * a ^ p + (1 - lam) * b' ^ p) ^ (2 / p) := by
      have ha0 : 0 ≤ a := hb'_pos.le.trans hb'_le
      have hb'p_pos : 0 < b' ^ p := Real.rpow_pos_of_pos hb'_pos p
      have hb'2 : b' ^ 2 = (b' ^ p) ^ (2 / p) := by
        rw [← Real.rpow_mul hb'_pos.le]
        have hp_ne : p ≠ 0 := by linarith
        have : p * (2 / p) = 2 := by field_simp
        rw [this, Real.rpow_two]
      have h1l : 0 ≤ 1 - lam := by linarith
      have hap : 0 ≤ (a / b') ^ p := Real.rpow_nonneg (div_nonneg ha0 hb'_pos.le) p
      rw [hb'2, ← Real.mul_rpow hb'p_pos.le (by positivity)]
      congr 1
      rw [Real.div_rpow ha0 hb'_pos.le]
      field_simp
    linarith
  rcases hb0.eq_or_lt with rfl | hb_pos
  · rcases (show 0 ≤ a from hba).eq_or_lt with rfl | ha_pos
    · have hp_ne : p ≠ 0 := by linarith
      have hp_pos : 0 < 2 / p := by positivity
      rw [Real.zero_rpow hp_ne]
      simp [Real.zero_rpow hp_pos.ne']
    · let bseq : ℕ → ℝ := fun k ↦ a / ((k : ℝ) + 1)
      have hbseq_pos : ∀ k : ℕ, 0 < bseq k := fun k ↦ div_pos ha_pos (by positivity)
      have hbseq_le : ∀ k : ℕ, bseq k ≤ a := fun k ↦
        div_le_self ha_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have htend_b : Tendsto bseq atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcont_lhs : Continuous fun t : ℝ ↦
          (1 - ρ₀) * (lam * a + (1 - lam) * t) ^ 2 + ρ₀ * (lam * a ^ 2 + (1 - lam) * t ^ 2) := by
        continuity
      have hcont_rhs : Continuous fun t : ℝ ↦
          (lam * a ^ p + (1 - lam) * |t| ^ p) ^ (2 / p) := by
        have hp0 : 0 ≤ p := by linarith
        have h2p0 : 0 ≤ 2 / p := by positivity
        exact ((continuous_const.add (continuous_const.mul
          (continuous_abs.rpow_const fun _ ↦ Or.inr hp0)))).rpow_const fun _ ↦ Or.inr h2p0
      have ht1 := (hcont_lhs.tendsto 0).comp htend_b
      have ht2 := (hcont_rhs.tendsto 0).comp htend_b
      have hineq_k : ∀ k : ℕ,
          (1 - ρ₀) * (lam * a + (1 - lam) * bseq k) ^ 2 +
              ρ₀ * (lam * a ^ 2 + (1 - lam) * (bseq k) ^ 2) ≤
            (lam * a ^ p + (1 - lam) * |bseq k| ^ p) ^ (2 / p) := by
        intro k
        rw [abs_of_pos (hbseq_pos k)]
        exact hpos_b (bseq k) (hbseq_pos k) (hbseq_le k)
      have hlim := le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hineq_k)
      have hp_ne : p ≠ 0 := by linarith
      simpa [Function.comp_apply, abs_zero, Real.zero_rpow hp_ne] using hlim
  · exact hpos_b b hb_pos hba

/-- 1-variable uniform hypercontractivity on `Fin m → ℝ` for every `m ≥ 1`, `1 < p < 2`, and
`0 ≤ ρ ≤ (p - 1) * (1 / max m 2) ^ (2 / p - 1)`. -/
private lemma one_var_uniform_hypercontractivity :
    ∀ (m : ℕ) (_hm : 1 ≤ m) {p ρ : ℝ} (_hp1 : 1 < p) (_hp2 : p < 2)
      (_hρ0 : 0 ≤ ρ) (_hρ : ρ ≤ (p - 1) * (1 / (max m 2 : ℝ)) ^ (2 / p - 1))
      (v : Fin m → ℝ),
      (1 - ρ) * ((1 / (m : ℝ)) * ∑ i : Fin m, v i) ^ 2 +
        ρ * ((1 / (m : ℝ)) * ∑ i : Fin m, (v i) ^ 2) ≤
          ((1 / (m : ℝ)) * ∑ i : Fin m, |v i| ^ p) ^ (2 / p)
  | 0, hm, _, _, _, _, _, _, _ => by omega
  | 1, _, p, ρ, hp1, hp2, hρ0, hρ, v => by
      simp only [Nat.cast_one, div_one, Fin.sum_univ_one, one_mul]
      have h1 : (1 - ρ) * (v 0) ^ 2 + ρ * (v 0) ^ 2 = |v 0| ^ 2 := by
        rw [sq_abs]; ring
      rw [h1]
      have hp_pos : 0 < p := by linarith
      rw [← Real.rpow_mul (abs_nonneg (v 0))]
      have : p * (2 / p) = 2 := by field_simp
      rw [this, Real.rpow_two]
  | m + 2, _, p, ρ, hp1, hp2, hρ0, hρ, v => by
      have hρ_le_one : ρ ≤ 1 := by
        have hmax_ge : (2 : ℝ) ≤ ((max (m + 2) 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_max_right (m + 2) 2
        have hdiv_le1 : 1 / ((max (m + 2) 2 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith)
        have hrpow_le1 : (1 / ((max (m + 2) 2 : ℕ) : ℝ)) ^ (2 / p - 1) ≤ 1 :=
          Real.rpow_le_one (by positivity) hdiv_le1 (by
            have : 1 < 2 / p := (one_lt_div (by linarith)).mpr hp2
            linarith)
        calc ρ ≤ (p - 1) * (1 / ((max (m + 2) 2 : ℕ) : ℝ)) ^ (2 / p - 1) := by simpa using hρ
          _ ≤ (p - 1) * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by linarith)
          _ ≤ 1 := by linarith
      let g : Fin (m + 2) → ℝ := fun i ↦ |v i|
      have hred_abs :
          (1 - ρ) * ((1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), v i) ^ 2 +
              ρ * ((1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), (v i) ^ 2) ≤
            (1 - ρ) * ((1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), g i) ^ 2 +
              ρ * ((1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), (g i) ^ 2) := by
        have hsq_eq : ∀ i, (v i) ^ 2 = (g i) ^ 2 := fun i ↦ (sq_abs (v i)).symm
        simp_rw [hsq_eq]
        have habs_sum : |∑ i : Fin (m + 2), v i| ≤ ∑ i : Fin (m + 2), g i :=
          Finset.abs_sum_le_sum_abs _ _
        have hsq_sum : ((1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), v i) ^ 2 ≤
            ((1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), g i) ^ 2 := by
          rw [mul_pow, mul_pow, ← sq_abs (∑ i, v i)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
        nlinarith
      refine hred_abs.trans ?_
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ g
        ⟨0, Finset.mem_univ 0⟩
      let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i_max
      let h : Fin (m + 2) → ℝ := fun i ↦ g (σ i)
      have hh0_max : ∀ j : Fin (m + 1), h j.succ ≤ h 0 := by
        intro j
        dsimp [h, σ]
        rw [Equiv.swap_apply_left]
        exact hi_max (Equiv.swap 0 i_max j.succ) (Finset.mem_univ _)
      have hh_nonneg : ∀ i : Fin (m + 2), 0 ≤ h i := fun i ↦ abs_nonneg _
      have hsum1 : ∑ i : Fin (m + 2), g i = h 0 + ∑ j : Fin (m + 1), h j.succ := by
        rw [← Equiv.sum_comp σ g]
        exact Fin.sum_univ_succ h
      have hsum2 : ∑ i : Fin (m + 2), (g i) ^ 2 =
          (h 0) ^ 2 + ∑ j : Fin (m + 1), (h j.succ) ^ 2 := by
        rw [← Equiv.sum_comp σ (fun i ↦ (g i) ^ 2)]
        exact Fin.sum_univ_succ (fun i ↦ (h i) ^ 2)
      have hsump : ∑ i : Fin (m + 2), |v i| ^ p =
          (h 0) ^ p + ∑ j : Fin (m + 1), (h j.succ) ^ p := by
        have heq_g : ∀ i, |v i| ^ p = (g i) ^ p := fun _ ↦ rfl
        simp_rw [heq_g]
        rw [← Equiv.sum_comp σ (fun i ↦ (g i) ^ p)]
        exact Fin.sum_univ_succ (fun i ↦ (h i) ^ p)
      rw [hsum1, hsum2, hsump]
      let M : ℝ := ((m + 2 : ℕ) : ℝ)
      let M' : ℝ := ((m + 1 : ℕ) : ℝ)
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have hM'_pos : 0 < M' := by dsimp [M']; positivity
      have hρ_ih : ρ ≤ (p - 1) * (1 / (max ((m + 1 : ℕ) : ℝ) 2)) ^ (2 / p - 1) := by
        refine hρ.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine Real.rpow_le_rpow (by positivity) ?_ (by
          have : 1 < 2 / p := (one_lt_div (by linarith)).mpr hp2
          linarith)
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hnat : max (m + 1) 2 ≤ max (m + 2) 2 :=
          Nat.max_le.mpr ⟨le_trans (by omega) (Nat.le_max_left (m + 2) 2),
            Nat.le_max_right (m + 2) 2⟩
        exact_mod_cast hnat
      have hih := one_var_uniform_hypercontractivity (m + 1) (by omega) hp1 hp2 hρ0 hρ_ih
        (fun j ↦ h j.succ)
      have habs_h : ∀ j : Fin (m + 1), |h j.succ| = h j.succ := fun j ↦ abs_of_nonneg (hh_nonneg _)
      simp_rw [habs_h] at hih
      let a : ℝ := h 0
      let B₁ : ℝ := (1 / M') * ∑ j : Fin (m + 1), h j.succ
      let B₂_sq : ℝ := (1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ 2
      let Bp : ℝ := ((1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p) ^ (1 / p)
      have hBp_nonneg : 0 ≤ Bp := by dsimp [Bp]; positivity
      have hBp_sq : Bp ^ 2 = ((1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p) ^ (2 / p) := by
        dsimp [Bp]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hBp_pow : Bp ^ p = (1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p := by
        dsimp [Bp]
        rw [← Real.rpow_mul (by positivity)]
        have hp_ne : p ≠ 0 := by linarith
        have : (1 / p) * p = 1 := one_div_mul_cancel hp_ne
        rw [this, Real.rpow_one]
      have hB₁_nonneg : 0 ≤ B₁ := by
        dsimp [B₁]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hh_nonneg _)
      have hB₁_le_Bp : B₁ ≤ Bp := by
        have hconv_p : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ p) :=
          convexOn_rpow (by linarith)
        have hw0 : ∀ _j ∈ (Finset.univ : Finset (Fin (m + 1))), (0 : ℝ) ≤ 1 / M' :=
          fun _ _ ↦ by positivity
        have hw1 : ∑ _j ∈ (Finset.univ : Finset (Fin (m + 1))), (1 / M') = 1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [M']; field_simp
        have hj := hconv_p.map_sum_le hw0 hw1 (fun j _ ↦ hh_nonneg j.succ)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hj
        change B₁ ^ p ≤ (1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p at hj
        rw [← hBp_pow] at hj
        by_contra hlt
        push Not at hlt
        have hpow_lt := Real.rpow_lt_rpow hBp_nonneg hlt (by linarith : 0 < p)
        linarith
      have hBp_le_a : Bp ≤ a := by
        have ha0 : 0 ≤ a := hh_nonneg 0
        have hsum_le : (1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p ≤ a ^ p := by
          have hterm : ∀ j : Fin (m + 1), (h j.succ) ^ p ≤ a ^ p := fun j ↦
            Real.rpow_le_rpow (hh_nonneg _) (hh0_max j) (by linarith)
          calc (1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p
            _ ≤ (1 / M') * ∑ _j : Fin (m + 1), a ^ p :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
            _ = a ^ p := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                dsimp [M']; field_simp
        calc Bp = ((1 / M') * ∑ j : Fin (m + 1), (h j.succ) ^ p) ^ (1 / p) := rfl
          _ ≤ (a ^ p) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
          _ = a := by
              rw [← Real.rpow_mul ha0, mul_one_div_cancel (by linarith), Real.rpow_one]
      let lam : ℝ := 1 / M
      have hM_rel : M = M' + 1 := by dsimp [M, M']; push_cast; ring
      have h1_sub_lam : 1 - lam = M' / M := by
        dsimp [lam]; rw [hM_rel]; field_simp; ring
      have hlhs_decomp :
          (1 - ρ) * ((1 / M) * (a + ∑ j : Fin (m + 1), h j.succ)) ^ 2 +
              ρ * ((1 / M) * (a ^ 2 + ∑ j : Fin (m + 1), (h j.succ) ^ 2)) ≤
            (1 - ρ) * (lam * a + (1 - lam) * Bp) ^ 2 +
              ρ * (lam * a ^ 2 + (1 - lam) * Bp ^ 2) := by
        have hsum_B₁ : ∑ j : Fin (m + 1), h j.succ = M' * B₁ := by
          dsimp [B₁]; field_simp
        have hsum_B₂ : ∑ j : Fin (m + 1), (h j.succ) ^ 2 = M' * B₂_sq := by
          dsimp [B₂_sq]; field_simp
        rw [hsum_B₁, hsum_B₂]
        have hih' : (1 - ρ) * B₁ ^ 2 + ρ * B₂_sq ≤ Bp ^ 2 := by
          change (1 - ρ) * B₁ ^ 2 + ρ * B₂_sq ≤ _ at hih
          rwa [← hBp_sq] at hih
        have hdiff :
            ((1 - ρ) * (lam * a + (1 - lam) * Bp) ^ 2 +
              ρ * (lam * a ^ 2 + (1 - lam) * Bp ^ 2)) -
            ((1 - ρ) * ((1 / M) * (a + M' * B₁)) ^ 2 +
              ρ * ((1 / M) * (a ^ 2 + M' * B₂_sq))) =
            (M' / M) * (Bp ^ 2 - ((1 - ρ) * B₁ ^ 2 + ρ * B₂_sq)) +
              (1 - ρ) * (M' / M ^ 2) * (Bp - B₁) * (2 * a - Bp - B₁) := by
          dsimp [lam]
          rw [h1_sub_lam, hM_rel]
          field_simp
          ring
        have hterm1 : 0 ≤ (M' / M) * (Bp ^ 2 - ((1 - ρ) * B₁ ^ 2 + ρ * B₂_sq)) :=
          mul_nonneg (by positivity) (by linarith)
        have hterm2 : 0 ≤ (1 - ρ) * (M' / M ^ 2) * (Bp - B₁) * (2 * a - Bp - B₁) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith))
            (by linarith)
        linarith
      have hlam0 : 0 < lam := by dsimp [lam]; positivity
      have hlam_half : lam ≤ 1 / 2 := by
        dsimp [lam, M]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        exact_mod_cast (show 2 ≤ m + 2 by omega)
      have hmax_eq : max ((m + 2 : ℕ) : ℝ) 2 = M := by
        dsimp [M]; exact max_eq_left (by exact_mod_cast (show 2 ≤ m + 2 by omega))
      have hρ_lam : ρ ≤ (p - 1) * lam ^ (2 / p - 1) := by
        dsimp [lam]; rwa [hmax_eq] at hρ
      have h2pt := two_point_biased_hypercontractivity hp1 hp2 hlam0 hlam_half hρ0 hρ_lam
        hBp_nonneg hBp_le_a
      have hrhs_eq : (lam * a ^ p + (1 - lam) * Bp ^ p) ^ (2 / p) =
          ((1 / M) * (a ^ p + ∑ j : Fin (m + 1), (h j.succ) ^ p)) ^ (2 / p) := by
        congr 1
        rw [hBp_pow, h1_sub_lam]
        dsimp [lam]
        field_simp
      exact hlhs_decomp.trans (h2pt.trans_eq hrhs_eq)

/-- Tensorization of $(p, 2)$-hypercontractivity over `Fin n → ZMod s`. -/
private lemma bernoulliNoiseOp_l2_sq_le_lp_sq {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    ∀ (n : ℕ) {p ρ₀ : ℝ} (_hp1 : 1 < p) (_hp2 : p < 2)
      (_hρ0 : 0 ≤ ρ₀) (_hρ1 : ρ₀ ≤ 1)
      (_hρ : ρ₀ ^ 2 ≤ (p - 1) * (1 / (s : ℝ)) ^ (2 / p - 1))
      (f : (Fin n → ZMod s) → ℝ),
      (1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, (bernoulliNoiseOp ρ₀ f x) ^ 2 ≤
        ((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, |f x| ^ p) ^ (2 / p)
  | 0, p, ρ₀, hp1, hp2, _, _, _, f => by
      have huniv : (Finset.univ : Finset (Fin 0 → ZMod s)) = {0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x 0
      have hop0 : bernoulliNoiseOp ρ₀ f 0 = f 0 := by
        unfold bernoulliNoiseOp
        rw [huniv, Finset.sum_singleton]
        simp
      rw [huniv]
      simp only [Finset.sum_singleton, pow_zero, div_one, one_mul, hop0]
      rw [← sq_abs (f 0)]
      have hp_pos : 0 < p := by linarith
      rw [← Real.rpow_mul (abs_nonneg _)]
      have : p * (2 / p) = 2 := by field_simp
      rw [this, Real.rpow_two]
  | n + 1, p, ρ₀, hp1, hp2, hρ0, hρ1, hρ, f => by
      let eZ : Fin s ≃ ZMod s := ZMod.finEquiv s
      let f_slice (b : ZMod s) (x' : Fin n → ZMod s) : ℝ := f (Fin.cons b x')
      let k1 (a b : ZMod s) : ℝ := (1 / (s : ℝ)) * (ρ₀ * (if b = a then (s : ℝ) else 0) + (1 - ρ₀))
      have hk1_nonneg : ∀ a b : ZMod s, 0 ≤ k1 a b := fun a b ↦ by
        dsimp [k1]
        have : 0 ≤ if b = a then (s : ℝ) else 0 := by split_ifs <;> positivity
        positivity
      have hfactor_op : ∀ (a : ZMod s) (x' : Fin n → ZMod s),
          bernoulliNoiseOp ρ₀ f (Fin.cons a x') =
            ∑ b : ZMod s, k1 a b * bernoulliNoiseOp ρ₀ (f_slice b) x' := by
        intro a x'
        unfold bernoulliNoiseOp
        have hbij : (∑ z : Fin (n + 1) → ZMod s,
            (∏ i : Fin (n + 1),
              (ρ₀ * (if z i = (Fin.cons a x' : Fin (n + 1) → ZMod s) i then (s : ℝ) else 0) +
                (1 - ρ₀))) *
              f z) =
            ∑ b : ZMod s, ∑ z' : Fin n → ZMod s,
              (ρ₀ * (if b = a then (s : ℝ) else 0) + (1 - ρ₀)) *
              ((∏ j : Fin n, (ρ₀ * (if z' j = x' j then (s : ℝ) else 0) + (1 - ρ₀))) *
                f_slice b z') := by
          let e_cons : ZMod s × (Fin n → ZMod s) ≃ (Fin (n + 1) → ZMod s) :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun z ↦ (z 0, Fin.tail z)
              left_inv := fun ⟨b, z'⟩ ↦ by simp
              right_inv := fun z ↦ Fin.cons_self_tail z }
          rw [← Fintype.sum_equiv e_cons _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          refine Finset.sum_congr rfl fun z' _ ↦ ?_
          dsimp [e_cons, f_slice]
          rw [Fin.prod_univ_succ]
          simp [mul_assoc]
        rw [hbij, pow_succ', show (1 : ℝ) / ((s : ℝ) * (s : ℝ) ^ n) =
          (1 / (s : ℝ)) * (1 / ((s : ℝ) ^ n)) by ring]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun z' _ ↦ ?_
        dsimp [k1]
        ring
      let G : ZMod s → ℝ := fun b ↦
        Real.sqrt ((1 / ((s : ℝ) ^ n)) *
          ∑ x' : Fin n → ZMod s, (bernoulliNoiseOp ρ₀ (f_slice b) x') ^ 2)
      have hG_nonneg : ∀ b : ZMod s, 0 ≤ G b := fun b ↦ Real.sqrt_nonneg _
      have hG_sq : ∀ b : ZMod s, (G b) ^ 2 =
          (1 / ((s : ℝ) ^ n)) *
            ∑ x' : Fin n → ZMod s, (bernoulliNoiseOp ρ₀ (f_slice b) x') ^ 2 :=
        fun b ↦ Real.sq_sqrt (by positivity)
      have hcs_a : ∀ a : ZMod s,
          (1 / ((s : ℝ) ^ n)) *
              ∑ x' : Fin n → ZMod s, (bernoulliNoiseOp ρ₀ f (Fin.cons a x')) ^ 2 ≤
            (∑ b : ZMod s, k1 a b * G b) ^ 2 := by
        intro a
        have hpair_cs : ∀ b₁ b₂ : ZMod s,
            (1 / ((s : ℝ) ^ n)) *
              ∑ x' : Fin n → ZMod s,
                bernoulliNoiseOp ρ₀ (f_slice b₁) x' * bernoulliNoiseOp ρ₀ (f_slice b₂) x' ≤
              G b₁ * G b₂ := by
          intro b₁ b₂
          have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun x' ↦ bernoulliNoiseOp ρ₀ (f_slice b₁) x')
            (fun x' ↦ bernoulliNoiseOp ρ₀ (f_slice b₂) x')
          by_cases hnonneg_sum : 0 ≤ ∑ x' : Fin n → ZMod s,
              bernoulliNoiseOp ρ₀ (f_slice b₁) x' * bernoulliNoiseOp ρ₀ (f_slice b₂) x'
          · have hsq_le : ((1 / ((s : ℝ) ^ n)) * ∑ x' : Fin n → ZMod s,
                bernoulliNoiseOp ρ₀ (f_slice b₁) x' * bernoulliNoiseOp ρ₀ (f_slice b₂) x') ^ 2 ≤
                (G b₁) ^ 2 * (G b₂) ^ 2 := by
              rw [hG_sq b₁, hG_sq b₂, mul_pow]
              calc (1 / (s : ℝ) ^ n) ^ 2 * (∑ x', _ * _) ^ 2
                _ ≤ (1 / (s : ℝ) ^ n) ^ 2 *
                      ((∑ x', (bernoulliNoiseOp ρ₀ (f_slice b₁) x') ^ 2) *
                        (∑ x', (bernoulliNoiseOp ρ₀ (f_slice b₂) x') ^ 2)) :=
                    mul_le_mul_of_nonneg_left hcs_fin (sq_nonneg _)
                _ = ((1 / (s : ℝ) ^ n) * ∑ x', (bernoulliNoiseOp ρ₀ (f_slice b₁) x') ^ 2) *
                      ((1 / (s : ℝ) ^ n) * ∑ x', (bernoulliNoiseOp ρ₀ (f_slice b₂) x') ^ 2) := by
                    ring
            have hsqrt_le := Real.sqrt_le_sqrt hsq_le
            rwa [Real.sqrt_sq (mul_nonneg (by positivity) hnonneg_sum),
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hG_nonneg b₁),
              Real.sqrt_sq (hG_nonneg b₂)] at hsqrt_le
          · push Not at hnonneg_sum
            have hlhs_neg : (1 / ((s : ℝ) ^ n)) * ∑ x' : Fin n → ZMod s,
                bernoulliNoiseOp ρ₀ (f_slice b₁) x' * bernoulliNoiseOp ρ₀ (f_slice b₂) x' ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonneg_sum.le
            exact hlhs_neg.trans (mul_nonneg (hG_nonneg b₁) (hG_nonneg b₂))
        simp_rw [hfactor_op a]
        have hlhs_exp :
            (1 / ((s : ℝ) ^ n)) *
              (∑ x' : Fin n → ZMod s,
                (∑ b : ZMod s, k1 a b * bernoulliNoiseOp ρ₀ (f_slice b) x') ^ 2) =
            ∑ b₁ : ZMod s, ∑ b₂ : ZMod s,
              k1 a b₁ * k1 a b₂ *
                ((1 / ((s : ℝ) ^ n)) * ∑ x' : Fin n → ZMod s,
                  bernoulliNoiseOp ρ₀ (f_slice b₁) x' * bernoulliNoiseOp ρ₀ (f_slice b₂) x') := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          refine Finset.sum_congr rfl fun x' _ ↦ by ring
        have hrhs_exp : (∑ b : ZMod s, k1 a b * G b) ^ 2 =
            ∑ b₁ : ZMod s, ∑ b₂ : ZMod s, k1 a b₁ * k1 a b₂ * (G b₁ * G b₂) := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          refine Finset.sum_congr rfl fun b₂ _ ↦ by ring
        rw [hlhs_exp, hrhs_exp]
        refine Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hpair_cs b₁ b₂)
          (mul_nonneg (hk1_nonneg a b₁) (hk1_nonneg a b₂))
      have h1d_id :
          (1 / (s : ℝ)) * ∑ a : ZMod s, (∑ b : ZMod s, k1 a b * G b) ^ 2 =
            (1 - ρ₀ ^ 2) * ((1 / (s : ℝ)) * ∑ b : ZMod s, G b) ^ 2 +
              ρ₀ ^ 2 * ((1 / (s : ℝ)) * ∑ b : ZMod s, (G b) ^ 2) := by
        have hs_ne : (s : ℝ) ≠ 0 := by positivity
        have hinner_a : ∀ a : ZMod s,
            ∑ b : ZMod s, k1 a b * G b =
              ρ₀ * G a + (1 - ρ₀) * ((1 / (s : ℝ)) * ∑ b : ZMod s, G b) := by
          intro a
          dsimp [k1]
          simp_rw [mul_assoc, ← Finset.mul_sum, add_mul]
          rw [Finset.sum_add_distrib]
          have h1 : (∑ b : ZMod s, (ρ₀ * if b = a then (s : ℝ) else 0) * G b) =
              ρ₀ * (s : ℝ) * G a := by
            rw [Finset.sum_eq_single a]
            · simp [mul_assoc]
            · intro b _ hb; simp [hb]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
          have h2 : (∑ b : ZMod s, (1 - ρ₀) * G b) = (1 - ρ₀) * ∑ b : ZMod s, G b :=
            (Finset.mul_sum _ _ _).symm
          rw [h1, h2]
          field_simp
        simp_rw [hinner_a]
        let μG : ℝ := (1 / (s : ℝ)) * ∑ b : ZMod s, G b
        have hexp_sq : ∀ a : ZMod s,
            (ρ₀ * G a + (1 - ρ₀) * μG) ^ 2 =
              ρ₀ ^ 2 * (G a) ^ 2 + 2 * ρ₀ * (1 - ρ₀) * μG * G a + (1 - ρ₀) ^ 2 * μG ^ 2 :=
          fun _ ↦ by ring
        change (1 / (s : ℝ)) * ∑ a : ZMod s, (ρ₀ * G a + (1 - ρ₀) * μG) ^ 2 = _
        simp_rw [hexp_sq]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hsumG : ∑ x : ZMod s, G x = (s : ℝ) * μG := by dsimp [μG]; field_simp
        rw [hsumG]
        field_simp
        ring
      have h1d_bound :
          (1 - ρ₀ ^ 2) * ((1 / (s : ℝ)) * ∑ b : ZMod s, G b) ^ 2 +
              ρ₀ ^ 2 * ((1 / (s : ℝ)) * ∑ b : ZMod s, (G b) ^ 2) ≤
            ((1 / (s : ℝ)) * ∑ b : ZMod s, (G b) ^ p) ^ (2 / p) := by
        have hmax_s : max (s : ℝ) 2 = (s : ℝ) := max_eq_left (by exact_mod_cast hs)
        have hρ_max : ρ₀ ^ 2 ≤ (p - 1) * (1 / max (s : ℝ) 2) ^ (2 / p - 1) := by
          rwa [hmax_s]
        have h1v := one_var_uniform_hypercontractivity s (by omega) hp1 hp2 (sq_nonneg ρ₀) hρ_max
          (fun i : Fin s ↦ G (eZ i))
        have hsum1 : ∑ i : Fin s, G (eZ i) = ∑ b : ZMod s, G b := Equiv.sum_comp eZ G
        have hsum2 : ∑ i : Fin s, (G (eZ i)) ^ 2 = ∑ b : ZMod s, (G b) ^ 2 :=
          Equiv.sum_comp eZ (fun b ↦ (G b) ^ 2)
        have hsump : ∑ i : Fin s, |G (eZ i)| ^ p = ∑ b : ZMod s, (G b) ^ p := by
          have : ∀ i, |G (eZ i)| ^ p = (G (eZ i)) ^ p := fun i ↦ by
            rw [abs_of_nonneg (hG_nonneg _)]
          simp_rw [this]
          exact Equiv.sum_comp eZ (fun b ↦ (G b) ^ p)
        rwa [hsum1, hsum2, hsump] at h1v
      have hG_p_le : ∀ b : ZMod s,
          (G b) ^ p ≤ (1 / ((s : ℝ) ^ n)) * ∑ x' : Fin n → ZMod s, |f_slice b x'| ^ p := by
        intro b
        have hih := bernoulliNoiseOp_l2_sq_le_lp_sq hs n hp1 hp2 hρ0 hρ1 hρ (f_slice b)
        rw [← hG_sq b] at hih
        have hGb_p : (G b) ^ p = ((G b) ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hG_nonneg b)]
          congr 1; push_cast; field_simp
        rw [hGb_p]
        calc ((G b) ^ 2) ^ (p / 2)
          _ ≤ (((1 / ((s : ℝ) ^ n)) * ∑ x', |f_slice b x'| ^ p) ^ (2 / p)) ^ (p / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) hih (by positivity)
          _ = (1 / ((s : ℝ) ^ n)) * ∑ x', |f_slice b x'| ^ p := by
              rw [← Real.rpow_mul (by positivity)]
              have hp_ne : p ≠ 0 := by linarith
              have : (2 / p) * (p / 2) = 1 := by field_simp
              rw [this, Real.rpow_one]
      have hlhs_split :
          (1 / ((s : ℝ) ^ (n + 1))) * ∑ x : Fin (n + 1) → ZMod s, (bernoulliNoiseOp ρ₀ f x) ^ 2 =
            (1 / (s : ℝ)) * ∑ a : ZMod s,
              (1 / ((s : ℝ) ^ n)) *
                ∑ x' : Fin n → ZMod s, (bernoulliNoiseOp ρ₀ f (Fin.cons a x')) ^ 2 := by
        let e_cons : ZMod s × (Fin n → ZMod s) ≃ (Fin (n + 1) → ZMod s) :=
          { toFun := fun q ↦ Fin.cons q.1 q.2
            invFun := fun z ↦ (z 0, Fin.tail z)
            left_inv := fun ⟨b, z'⟩ ↦ by simp
            right_inv := fun z ↦ Fin.cons_self_tail z }
        rw [← Fintype.sum_equiv e_cons _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
          pow_succ', show (1 : ℝ) / ((s : ℝ) * (s : ℝ) ^ n) =
            (1 / (s : ℝ)) * (1 / ((s : ℝ) ^ n)) by ring, mul_assoc, Finset.mul_sum]
        rfl
      have hrhs_split :
          (1 / ((s : ℝ) ^ (n + 1))) * ∑ x : Fin (n + 1) → ZMod s, |f x| ^ p =
            (1 / (s : ℝ)) * ∑ b : ZMod s,
              (1 / ((s : ℝ) ^ n)) * ∑ x' : Fin n → ZMod s, |f_slice b x'| ^ p := by
        let e_cons : ZMod s × (Fin n → ZMod s) ≃ (Fin (n + 1) → ZMod s) :=
          { toFun := fun q ↦ Fin.cons q.1 q.2
            invFun := fun z ↦ (z 0, Fin.tail z)
            left_inv := fun ⟨b, z'⟩ ↦ by simp
            right_inv := fun z ↦ Fin.cons_self_tail z }
        rw [← Fintype.sum_equiv e_cons _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
          pow_succ', show (1 : ℝ) / ((s : ℝ) * (s : ℝ) ^ n) =
            (1 / (s : ℝ)) * (1 / ((s : ℝ) ^ n)) by ring, mul_assoc, Finset.mul_sum]
        rfl
      rw [hlhs_split, hrhs_split]
      calc (1 / (s : ℝ)) * ∑ a : ZMod s,
              (1 / ((s : ℝ) ^ n)) * ∑ x', (bernoulliNoiseOp ρ₀ f (Fin.cons a x')) ^ 2
        _ ≤ (1 / (s : ℝ)) * ∑ a : ZMod s, (∑ b : ZMod s, k1 a b * G b) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hcs_a a) (by positivity)
        _ = (1 - ρ₀ ^ 2) * ((1 / (s : ℝ)) * ∑ b : ZMod s, G b) ^ 2 +
              ρ₀ ^ 2 * ((1 / (s : ℝ)) * ∑ b : ZMod s, (G b) ^ 2) := h1d_id
        _ ≤ ((1 / (s : ℝ)) * ∑ b : ZMod s, (G b) ^ p) ^ (2 / p) := h1d_bound
        _ ≤ ((1 / (s : ℝ)) * ∑ b : ZMod s,
              (1 / ((s : ℝ) ^ n)) * ∑ x', |f_slice b x'| ^ p) ^ (2 / p) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hG_p_le b) (by positivity)

/-- **$(q', 2)$-hypercontractivity of Bernoulli noise over `Fin n → ZMod s`** (`s ≥ 2`):
for `q ≥ 2` (with Hölder conjugate `q' = q / (q - 1)`) and
`0 ≤ ρ ≤ (1 / (q - 1)) * (1 / s) ^ (1 - 2 / q)`, every `f : (Fin n → ZMod s) → ℝ` satisfies
`bernoulliNoiseCorr ρ f ≤ ((1 / s^n) ∑ x, |f x| ^ (q / (q - 1))) ^ (2 - 2 / q)`. -/
theorem bernoulliNoise_hypercontractivity {s n : ℕ} [NeZero s] (hs : 2 ≤ s)
    {q ρ : ℝ} (hq : 2 ≤ q) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (1 / (q - 1)) * (1 / (s : ℝ)) ^ (1 - 2 / q))
    (f : (Fin n → ZMod s) → ℝ) :
    bernoulliNoiseCorr ρ f ≤
      ((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, |f x| ^ (q / (q - 1))) ^ (2 - 2 / q) := by
  rcases hq.eq_or_lt with rfl | hq_gt
  · have hρ1 : ρ ≤ 1 := by norm_num at hρ; exact hρ
    rw [bernoulliNoiseCorr_eq_sum_fourierCoeff]
    have h1 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    have h2 : (2 : ℝ) - 2 / 2 = 1 := by norm_num
    rw [h1, h2, Real.rpow_one]
    have hparseval := parseval_grid (fun x : Fin n → ZMod s ↦ (f x : ℂ))
    have hnorm_f : ∀ x : Fin n → ZMod s, |f x| ^ (2 : ℝ) = ‖(f x : ℂ)‖ ^ 2 := by
      intro x
      rw [Real.rpow_two, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hnorm_f]
    rw [hparseval]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hpow_le : ρ ^ gridWeight α ≤ 1 := pow_le_one₀ hρ0 hρ1
    nlinarith [sq_nonneg ‖gridFourierCoeff (fun x ↦ (f x : ℂ)) α‖]
  · let p : ℝ := q / (q - 1)
    have hp1 : 1 < p := by
      dsimp [p]; rw [one_lt_div (by linarith)]; linarith
    have hp2 : p < 2 := by
      dsimp [p]; rw [div_lt_iff₀ (by linarith)]; linarith
    have h2p_eq : 2 / p = 2 - 2 / q := by
      dsimp [p]
      have hq_ne : q ≠ 0 := by linarith
      have hq1_ne : q - 1 ≠ 0 := by linarith
      field_simp
    have hp_sub1 : p - 1 = 1 / (q - 1) := by
      dsimp [p]
      have hq1_ne : q - 1 ≠ 0 := by linarith
      field_simp
      ring
    let ρ₀ : ℝ := Real.sqrt ρ
    have hρ₀_0 : 0 ≤ ρ₀ := Real.sqrt_nonneg ρ
    have hρ₀_sq : ρ₀ ^ 2 = ρ := Real.sq_sqrt hρ0
    have hρ_p : ρ₀ ^ 2 ≤ (p - 1) * (1 / (s : ℝ)) ^ (2 / p - 1) := by
      rw [hρ₀_sq, hp_sub1, h2p_eq]
      convert hρ using 3
      ring
    have hρ₀_le1 : ρ₀ ≤ 1 := by
      have h1 : ρ₀ ^ 2 ≤ 1 := by
        refine hρ_p.trans ?_
        have hdiv_le1 : 1 / (s : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ s by omega))
        have h1_lt_2p : 1 < 2 / p := (one_lt_div (by linarith)).mpr hp2
        have hrpow_le1 : (1 / (s : ℝ)) ^ (2 / p - 1) ≤ 1 :=
          Real.rpow_le_one (by positivity) hdiv_le1 (by linarith)
        calc (p - 1) * (1 / (s : ℝ)) ^ (2 / p - 1)
          _ ≤ (p - 1) * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by linarith)
          _ ≤ 1 := by linarith
      nlinarith
    have hcorr_eq_l2 : bernoulliNoiseCorr ρ f =
        (1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, (bernoulliNoiseOp ρ₀ f x) ^ 2 := by
      let fc : (Fin n → ZMod s) → ℂ := fun x ↦ (f x : ℂ)
      let g : (Fin n → ZMod s) → ℝ := bernoulliNoiseOp ρ₀ f
      let gc : (Fin n → ZMod s) → ℂ := fun x ↦ (g x : ℂ)
      have hparseval_g := parseval_grid gc
      have hnorm_g : ∀ x, ‖gc x‖ ^ 2 = (g x) ^ 2 := fun x ↦ by
        dsimp [gc]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_g] at hparseval_g
      rw [hparseval_g, bernoulliNoiseCorr_eq_sum_fourierCoeff]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hcoeff_g : gridFourierCoeff gc α =
          ((ρ₀ : ℂ) ^ gridWeight α) * gridFourierCoeff fc α := by
        unfold gridFourierCoeff
        dsimp [gc, g, bernoulliNoiseOp]
        push_cast
        simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        trans (∑ z : Fin n → ZMod s,
          (1 / (s : ℂ) ^ n) * fc z * star (gridChar α z) *
            ((1 / (s : ℂ) ^ n) * ∑ u : Fin n → ZMod s,
              (∏ i : Fin n, ((ρ₀ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ)))) *
                star (gridChar α u)))
        · refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine (Fintype.sum_equiv (Equiv.addLeft z) _ _ fun u ↦ ?_).symm
          have heq_zu : Equiv.addLeft z u = z + u := rfl
          rw [heq_zu]
          dsimp only [fc]
          have hprod_u : (∏ i : Fin n,
              ((ρ₀ : ℂ) * ↑(if z i = (z + u) i then (s : ℝ) else 0) +
                (1 - (ρ₀ : ℂ)))) =
              ∏ i : Fin n, ((ρ₀ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ))) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp only [Pi.add_apply]
            by_cases hu : u i = 0
            · simp [hu]
            · have hne : z i ≠ z i + u i :=
                fun h ↦ hu (add_left_cancel (h.symm.trans (add_zero (z i)).symm))
              simp [hu, hne]
          simp only [← Complex.star_def]
          rw [hprod_u, gridChar_add_right, star_mul]
          ring
        · have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
          have hkernel : (1 / (s : ℂ) ^ n) * (∑ u : Fin n → ZMod s,
              (∏ i : Fin n, ((ρ₀ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ)))) *
                star (gridChar α u)) = (ρ₀ : ℂ) ^ gridWeight α := by
            simp_rw [star_gridChar]
            unfold gridChar
            have hfact : (1 / (s : ℂ) ^ n) * (∑ u : Fin n → ZMod s,
                (∏ i : Fin n, ((ρ₀ : ℂ) * (if u i = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ)))) *
                  (∏ i : Fin n, ZMod.stdAddChar ((-α) i * u i))) =
                ∏ i : Fin n, ((1 / (s : ℂ)) *
                  ∑ b : ZMod s, ((ρ₀ : ℂ) * (if b = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ))) *
                    ZMod.stdAddChar ((-α) i * b)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← one_div_pow,
                one_div_pow]
              congr 1
              simp_rw [← Finset.prod_mul_distrib]
              exact (Fintype.prod_sum (fun (i : Fin n) (b : ZMod s) ↦
                ((ρ₀ : ℂ) * (if b = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ))) *
                  ZMod.stdAddChar ((-α) i * b))).symm
            rw [hfact]
            have h1d : ∀ i : Fin n,
                (1 / (s : ℂ)) * (∑ b : ZMod s,
                  ((ρ₀ : ℂ) * (if b = 0 then (s : ℂ) else 0) + (1 - (ρ₀ : ℂ))) *
                    ZMod.stdAddChar ((-α) i * b)) =
                if α i = 0 then 1 else (ρ₀ : ℂ) := by
              intro i
              simp_rw [add_mul]
              rw [Finset.sum_add_distrib]
              have h1 : (∑ b : ZMod s, ((ρ₀ : ℂ) * if b = 0 then (s : ℂ) else 0) *
                  ZMod.stdAddChar ((-α) i * b)) = (ρ₀ : ℂ) * (s : ℂ) := by
                rw [Finset.sum_eq_single 0]
                · simp
                · intro b _ hb; simp [hb]
                · intro hnot; exact False.elim (hnot (Finset.mem_univ 0))
              have h2 : (∑ b : ZMod s, (1 - (ρ₀ : ℂ)) * ZMod.stdAddChar ((-α) i * b)) =
                  (1 - (ρ₀ : ℂ)) * if (-α) i = 0 then (s : ℂ) else 0 := by
                rw [← Finset.mul_sum, sum_stdAddChar_mul]
              rw [h1, h2]
              by_cases hαi : α i = 0
              · have hn0 : (-α) i = 0 := by simp [hαi]
                simp only [hαi, hn0, ↓reduceIte]; field_simp; ring
              · have hn0 : (-α) i ≠ 0 := by simp [hαi]
                simp only [hαi, hn0, ↓reduceIte, mul_zero, add_zero]; field_simp
            simp_rw [h1d]
            classical
            unfold gridWeight gridSupport
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ α i ≠ 0)]
            have hp1' : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0),
                if α i = 0 then (1 : ℂ) else (ρ₀ : ℂ)) =
                (ρ₀ : ℂ) ^ (Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0)).card := by
              trans (∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0), (ρ₀ : ℂ))
              · refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              · simp
            have hp2' : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ α i ≠ 0),
                if α i = 0 then (1 : ℂ) else (ρ₀ : ℂ)) = 1 :=
              Finset.prod_eq_one fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
            rw [hp1', hp2', mul_one]
          simp_rw [hkernel]
          refine Finset.sum_congr rfl fun z _ ↦ by
            rw [Complex.star_def]
            ring
      rw [hcoeff_g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hρ₀_0, mul_pow, ← pow_mul, mul_comm (gridWeight α) 2, pow_mul, hρ₀_sq,
        mul_comm]
    rw [hcorr_eq_l2, ← h2p_eq]
    exact bernoulliNoiseOp_l2_sq_le_lp_sq hs n hp1 hp2 hρ₀_0 hρ₀_le1 hρ_p f

/-- **Bernoulli small-set expansion over `Fin n → ZMod s`** (`s ≥ 2`, O'Donnell / Amireddy et al.
Lemma 6.3): for any subset `A : Finset (Fin n → ZMod s)` of density `δ = A.card / s^n`, `q ≥ 2`,
and `0 ≤ ρ ≤ (1 / (q - 1)) * (1 / s) ^ (1 - 2 / q)`,
`bernoulliNoiseCorr ρ (indicator A) ≤ δ ^ (2 - 2 / q)`. -/
theorem bernoulli_small_set_expansion {s n : ℕ} [NeZero s] (hs : 2 ≤ s)
    {q ρ : ℝ} (hq : 2 ≤ q) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (1 / (q - 1)) * (1 / (s : ℝ)) ^ (1 - 2 / q))
    (A : Finset (Fin n → ZMod s)) :
    bernoulliNoiseCorr ρ (fun x ↦ if x ∈ A then 1 else 0) ≤
      ((A.card : ℝ) / ((s : ℝ) ^ n)) ^ (2 - 2 / q) := by
  have hhyp := bernoulliNoise_hypercontractivity hs hq hρ0 hρ (fun x ↦ if x ∈ A then 1 else 0)
  refine hhyp.trans_eq ?_
  congr 1
  have hp_pos : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have h1 : ∀ x : Fin n → ZMod s,
      |(if x ∈ A then (1 : ℝ) else 0)| ^ (q / (q - 1)) = if x ∈ A then 1 else 0 := by
    intro x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, Real.zero_rpow hp_pos.ne']
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

-- Sanity witness: Parseval on `(Fin 2 → ZMod 3) → ℂ` for an indicator function.
example :
    (1 / ((3 : ℝ) ^ 2)) * ∑ x : Fin 2 → ZMod 3, ‖(if x = 0 then (1 : ℂ) else 0)‖ ^ 2 =
      ∑ α : Fin 2 → ZMod 3, ‖gridFourierCoeff (fun x ↦ if x = 0 then (1 : ℂ) else 0) α‖ ^ 2 :=
  parseval_grid (fun x : Fin 2 → ZMod 3 ↦ if x = 0 then (1 : ℂ) else 0)

end PaperLib.FourierAnalysis
