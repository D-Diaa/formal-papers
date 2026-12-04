/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.RichardsonExtrapolation
public import PaperLib.NumericalAnalysis.NumericalDifferentiation.FornbergRichardson

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Richardson Extrapolation, Fornberg Stencils, and Complex-Step Differentiation

Unified analytical results for high-order numerical differentiation and convergence acceleration
under standard Lean axioms, built directly over `NumericalAnalysis.richardsonTableau`,
`PaperLib.NumericalDifferentiation.fornbergStencilWeights`,
`PaperLib.NumericalDifferentiation.fornbergStencilEval`,
`PaperLib.NumericalDifferentiation.totalDifferentiationError`,
`PaperLib.NumericalDifferentiation.optimalStepSize`, and
`PaperLib.NumericalDifferentiation.complexStepDeriv`:

1. **General Neville–Richardson & Romberg Extrapolation Tableaux**: index-shift equivariance
   (`PaperLib.NumericalDifferentiation.richardsonTableau_shift`), coarse-level
   Bauer–Rutishauser–Stiefel remainder stability
   (`PaperLib.NumericalDifferentiation.norm_richardsonTableau_sub_le_coarse`), the bundled
   order-elimination / remainder / perturbation stability theorem
   (`PaperLib.NumericalDifferentiation.richardsonTableau_eliminates_errorOrders`), and the Romberg
   staircase (`PaperLib.NumericalDifferentiation.rombergExtrapolation`, Simpson `R(1, 1)`, Boole
   `R(2, 2)`, even-order elimination, and central-difference lifting from 3-point to 5-point
   `O(h ^ 4)` stencils).
2. **Fornberg Stencils, Optimal Step-Size Balancing, and Centered Equivalences**: arbitrary-index
   (`Fintype ι`) Taylor truncation error bound
   (`PaperLib.NumericalDifferentiation.fornbergStencilEval_taylorError_bound`), bundled exactness /
   Taylor error / optimal step-size uniqueness
   (`PaperLib.NumericalDifferentiation.fornbergFiniteDiff_exactOptimalOrder`), exposed canonical
   symmetric nodes `PaperLib.NumericalDifferentiation.centered3Nodes` and
   `PaperLib.NumericalDifferentiation.centered5Nodes` with coordinate and injectivity APIs, and
   exact equivalence between one Romberg step of 3-point centered Fornberg stencils and 5-point
   centered Fornberg stencils.
3. **Squire–Trapp Complex-Step Differentiation**: cancellation-free relative evaluation stability
   independent of `1 / h`
   (`PaperLib.NumericalDifferentiation.complexStepDeriv_relative_stability`) and the bundled
   second-order / fourth-order / relative-stability theorem
   (`PaperLib.NumericalDifferentiation.complexStepDeriv_secondOrder_noSubtraction`).

## Main definitions

* `PaperLib.NumericalDifferentiation.rombergExtrapolation`
* `PaperLib.NumericalDifferentiation.centered3Nodes`
* `PaperLib.NumericalDifferentiation.centered5Nodes`

## Main results

* `PaperLib.NumericalDifferentiation.richardsonTableau_shift`
* `PaperLib.NumericalDifferentiation.norm_richardsonTableau_sub_le_coarse`
* `PaperLib.NumericalDifferentiation.richardsonTableau_eliminates_errorOrders`
* `PaperLib.NumericalDifferentiation.rombergExtrapolation_succ_succ`
* `PaperLib.NumericalDifferentiation.rombergExtrapolation_simpson`
* `PaperLib.NumericalDifferentiation.rombergExtrapolation_boole`
* `PaperLib.NumericalDifferentiation.rombergExtrapolation_eliminates_evenOrders`
* `PaperLib.NumericalDifferentiation.fornbergStencilEval_taylorError_bound`
* `PaperLib.NumericalDifferentiation.fornbergFiniteDiff_exactOptimalOrder`
* `PaperLib.NumericalDifferentiation.rombergExtrapolation_fornberg_centered3_eq_centered5_deriv1`
* `PaperLib.NumericalDifferentiation.rombergExtrapolation_fornberg_centered3_eq_centered5_deriv2`
* `PaperLib.NumericalDifferentiation.complexStepDeriv_relative_stability`
* `PaperLib.NumericalDifferentiation.complexStepDeriv_secondOrder_noSubtraction`

## References

* L. F. Richardson and J. A. Gaunt, *The deferred approach to the limit*, Philosophical
  Transactions of the Royal Society of London. Series A 226 (1927), 299–361.
* W. Romberg, *Vereinfachte numerische Integration*, Det Kongelige Norske Videnskabers Selskabs
  Forhandlinger 28(7) (1955), 30–36.
* F. L. Bauer, H. Rutishauser, and E. Stiefel, *New aspects in numerical quadrature*, Proceedings
  of Symposia in Applied Mathematics 15, American Mathematical Society, 1963, pp. 199–218.
* B. Fornberg, *Generation of finite difference formulas on arbitrarily spaced grids*,
  Mathematics of Computation 51(184) (1988), 699–706.
* W. Squire and G. Trapp, *Using complex variables to estimate derivatives of real functions*,
  SIAM Review 40(1) (1998), 110–112.

## Tags

numerical differentiation, Richardson extrapolation, Romberg extrapolation, Fornberg stencils,
complex-step derivative
-/

open scoped Polynomial

public section

namespace PaperLib.NumericalDifferentiation

open _root_.NumericalAnalysis (richardsonExtrapStep_def richardsonScheduleDenom
  richardsonScheduleDenom_def richardsonTableau_asymptotic_sum_elim richardsonTableau_romberg_elim
  rombergScheduleDenom rombergScheduleDenom_eq_pow norm_richardsonTableau_le_of_uniform_bound
  norm_richardsonTableau_romberg_sub_le norm_richardsonTableau_sub_le_of_asymptotic_bound)

noncomputable section

/-! ### 1. General Neville–Richardson & Romberg Extrapolation Tableaux -/

section RichardsonTableau

/-- Index-shift equivariance of `NumericalAnalysis.richardsonTableau` on the lower triangle
`k ≤ g`: shifting the input sequence by `s` grid levels shifts the tableau row by `s`. -/
theorem richardsonTableau_shift {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (denom : ℕ → 𝕜) (U : ℕ → E) (s : ℕ) :
    ∀ {g k : ℕ}, k ≤ g →
      NumericalAnalysis.richardsonTableau denom (fun m ↦ U (m + s)) g k =
        NumericalAnalysis.richardsonTableau denom U (g + s) k
  | _, 0, _ => rfl
  | 0, _ + 1, hk => by omega
  | g + 1, k + 1, hk => by
    have hk' : k ≤ g := Nat.le_of_succ_le_succ hk
    have hk'' : k ≤ g + 1 := Nat.le_succ_of_le hk'
    have hfine := richardsonTableau_shift denom U s hk''
    have hcoarse := richardsonTableau_shift denom U s hk'
    have hgs : g + 1 + s = (g + s) + 1 := by omega
    rw [NumericalAnalysis.richardsonTableau_succ_succ, hgs,
      NumericalAnalysis.richardsonTableau_succ_succ, ← hgs, hfine, hcoarse]

/-- Coarse-level Bauer–Rutishauser–Stiefel remainder bound: bounding the remainder over
`g - m ≤ k` by its value at the coarsest stencil level `g - m` yields the uniform amplification
constant `∏ i ∈ Finset.range m, (r ^ p i + 1) / (r ^ p i - 1)` times
`(h₀ / r ^ (g - m)) ^ (p m)`. -/
theorem norm_richardsonTableau_sub_le_coarse {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] {h₀ r C : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r) {p : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) {U : ℕ → N} {uStar : N} {c : ℕ → N} {m : ℕ}
    (hrem : ∀ k, ‖U k - (uStar + ∑ j ∈ Finset.range m, (h₀ / r ^ k) ^ (p j) • c j)‖ ≤
      C * (h₀ / r ^ k) ^ (p m))
    {g : ℕ} (hm : m ≤ g) :
    ‖NumericalAnalysis.richardsonTableau (richardsonScheduleDenom r p) U g m - uStar‖ ≤
      C * (∏ i ∈ Finset.range m, (r ^ p i + 1) / (r ^ p i - 1)) *
        (h₀ / r ^ (g - m)) ^ (p m) := by
  -- Step 1: decompose `U = S + rem` and cancel the first `m` asymptotic orders.
  let S : ℕ → N := fun k ↦ uStar + ∑ j ∈ Finset.range m, (h₀ / r ^ k) ^ (p j) • c j
  let rem : ℕ → N := fun k ↦ U k - S k
  have hU : U = S + rem := by ext k; exact (add_sub_cancel (S k) (U k)).symm
  rw [hU, NumericalAnalysis.richardsonTableau_add,
    richardsonTableau_asymptotic_sum_elim hh₀ hr hp uStar c hm, add_sub_cancel_left]
  -- Step 2: bound all shifted remainders `rem (k + (g - m))` uniformly by the level `g - m`.
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hrem_shift : ∀ k, ‖rem (k + (g - m))‖ ≤ C * (h₀ / r ^ (g - m)) ^ (p m) := fun k ↦ by
    have hC_nn : 0 ≤ C * (h₀ / r ^ (k + (g - m))) ^ (p m) := le_trans (norm_nonneg _) (hrem _)
    rcases eq_or_lt_of_le hh₀ with rfl | hh₀_pos
    · simpa [rem, S, Real.zero_rpow (hp m).ne'] using hrem (k + (g - m))
    · have hbase_pos : 0 < h₀ / r ^ (k + (g - m)) := div_pos hh₀_pos (pow_pos hr_pos _)
      have hpow_pos : 0 < (h₀ / r ^ (k + (g - m))) ^ (p m) := Real.rpow_pos_of_pos hbase_pos _
      have hC_ge : 0 ≤ C := nonneg_of_mul_nonneg_left hC_nn hpow_pos
      have hden_le : r ^ (g - m) ≤ r ^ (k + (g - m)) :=
        pow_le_pow_right₀ hr.le (Nat.le_add_left _ _)
      have hdiv_le : h₀ / r ^ (k + (g - m)) ≤ h₀ / r ^ (g - m) :=
        div_le_div_of_nonneg_left hh₀ (pow_pos hr_pos _) hden_le
      have hrpow_le : (h₀ / r ^ (k + (g - m))) ^ (p m) ≤ (h₀ / r ^ (g - m)) ^ (p m) :=
        Real.rpow_le_rpow (le_of_lt hbase_pos) hdiv_le (hp m).le
      exact (hrem (k + (g - m))).trans (mul_le_mul_of_nonneg_left hrpow_le hC_ge)
  -- Step 3: apply index-shift equivariance and the uniform perturbation stability bound.
  have hshift := richardsonTableau_shift (richardsonScheduleDenom r p) rem (g - m) (le_refl m)
  rw [Nat.add_sub_of_le hm] at hshift
  rw [← hshift]
  exact (norm_richardsonTableau_le_of_uniform_bound hr hp hrem_shift (le_refl m)).trans_eq (by ring)

/-- **Main Neville–Richardson Extrapolation Theorem**: for `0 ≤ h₀`, `1 < r`, positive error
exponents `p : ℕ → ℝ`, and `m ≤ g` in any real normed space `N`:
1. Exact algebraic elimination of the first `m` asymptotic error orders
   `∑ j ∈ Finset.range m, (h₀ / r ^ k) ^ (p j) • c j`;
2. Sharp `O((h₀ / r ^ g) ^ (p m))` norm error bound with exact amplification constant
   `∏ i ∈ Finset.range m, (r ^ p i + r ^ p m) / (r ^ p i - 1)`;
3. Bauer–Rutishauser–Stiefel uniform perturbation stability bound with factor
   `∏ i ∈ Finset.range m, (r ^ p i + 1) / (r ^ p i - 1)`. -/
theorem richardsonTableau_eliminates_errorOrders {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] {h₀ r C : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r) {p : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (U : ℕ → N) (uStar : N) (c : ℕ → N) {g m : ℕ} (hm : m ≤ g)
    (hrem : ∀ k, ‖U k - (uStar + ∑ j ∈ Finset.range m, (h₀ / r ^ k) ^ (p j) • c j)‖ ≤
      C * (h₀ / r ^ k) ^ (p m)) :
    NumericalAnalysis.richardsonTableau (richardsonScheduleDenom r p)
        (fun k ↦ uStar + ∑ j ∈ Finset.range m, (h₀ / r ^ k) ^ (p j) • c j) g m = uStar ∧
      ‖NumericalAnalysis.richardsonTableau (richardsonScheduleDenom r p) U g m - uStar‖ ≤
        C * (∏ i ∈ Finset.range m, (r ^ p i + r ^ p m) / (r ^ p i - 1)) *
          (h₀ / r ^ g) ^ (p m) ∧
      (∀ {ε : ℝ} {rem : ℕ → N}, (∀ k, ‖rem k‖ ≤ ε) →
        ‖NumericalAnalysis.richardsonTableau (richardsonScheduleDenom r p) rem g m‖ ≤
          ε * ∏ i ∈ Finset.range m, (r ^ p i + 1) / (r ^ p i - 1)) :=
  ⟨richardsonTableau_asymptotic_sum_elim hh₀ hr hp uStar c hm,
   norm_richardsonTableau_sub_le_of_asymptotic_bound hh₀ hr hp hrem hm,
   fun hpert ↦ norm_richardsonTableau_le_of_uniform_bound hr hp hpert hm⟩

/-- Classical Romberg extrapolation staircase (`r = 2`, even error exponents `2, 4, 6, ...`,
denominators `4 ^ (k + 1) - 1`). -/
abbrev rombergExtrapolation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) : ℕ → ℕ → E :=
  NumericalAnalysis.richardsonTableau rombergScheduleDenom U

/-- Romberg recurrence with explicit `4 ^ (k + 1) - 1` denominators. -/
theorem rombergExtrapolation_succ_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) (g k : ℕ) :
    rombergExtrapolation U (g + 1) (k + 1) =
      rombergExtrapolation U (g + 1) k +
        ((4 : ℝ) ^ (k + 1) - 1)⁻¹ •
          (rombergExtrapolation U (g + 1) k - rombergExtrapolation U g k) := by
  dsimp only [rombergExtrapolation]
  rw [NumericalAnalysis.richardsonTableau_succ_succ, richardsonExtrapStep_def,
    rombergScheduleDenom_eq_pow]

private lemma rombergExtrapolation_succ_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) (g : ℕ) :
    rombergExtrapolation U (g + 1) 1 = (4 / 3 : ℝ) • U (g + 1) - (1 / 3 : ℝ) • U g := by
  rw [rombergExtrapolation_succ_succ]
  dsimp only [rombergExtrapolation]
  rw [NumericalAnalysis.richardsonTableau_zero_right,
    NumericalAnalysis.richardsonTableau_zero_right,
    show ((4 : ℝ) ^ (0 + 1) - 1)⁻¹ = (1 / 3 : ℝ) by norm_num]
  module

/-- First Romberg step `R(1, 1)` reproduces Simpson's rule combination `(4/3) U₁ - (1/3) U₀`. -/
theorem rombergExtrapolation_simpson {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) :
    rombergExtrapolation U 1 1 = (4 / 3 : ℝ) • U 1 - (1 / 3 : ℝ) • U 0 :=
  rombergExtrapolation_succ_one U 0

/-- Scalar form of the first Romberg (Simpson) step: `R(1, 1) = (4 U₁ - U₀) / 3`. -/
theorem rombergExtrapolation_simpson_real (U : ℕ → ℝ) :
    rombergExtrapolation U 1 1 = (4 * U 1 - U 0) / 3 := by
  rw [rombergExtrapolation_simpson]
  simp only [smul_eq_mul]
  ring

/-- Second Romberg diagonal entry `R(2, 2)` reproduces Boole's rule combination
`(64/45) U₂ - (4/9) U₁ + (1/45) U₀`. -/
theorem rombergExtrapolation_boole {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : ℕ → E) :
    rombergExtrapolation U 2 2 =
      (64 / 45 : ℝ) • U 2 - (4 / 9 : ℝ) • U 1 + (1 / 45 : ℝ) • U 0 := by
  rw [rombergExtrapolation_succ_succ, rombergExtrapolation_succ_one U 1,
    rombergExtrapolation_succ_one U 0,
    show ((4 : ℝ) ^ (1 + 1) - 1)⁻¹ = (1 / 15 : ℝ) by norm_num]
  module

/-- Scalar form of the second Romberg (Boole) step: `R(2, 2) = (64 U₂ - 20 U₁ + U₀) / 45`. -/
theorem rombergExtrapolation_boole_real (U : ℕ → ℝ) :
    rombergExtrapolation U 2 2 = (64 * U 2 - 20 * U 1 + U 0) / 45 := by
  rw [rombergExtrapolation_boole]
  simp only [smul_eq_mul]
  ring

/-- Romberg extrapolation eliminates the first `m` even-order error terms `h^2, h^4, ..., h^{2m}`
and achieves `O((h₀ / 2 ^ g) ^ (2 * (m + 1)))` convergence. -/
theorem rombergExtrapolation_eliminates_evenOrders {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] {h₀ C : ℝ} (hh₀ : 0 ≤ h₀) (U : ℕ → N) (uStar : N) (c : ℕ → N)
    {g m : ℕ} (hm : m ≤ g)
    (hrem : ∀ k,
      ‖U k - (uStar + ∑ j ∈ Finset.range m, (h₀ / (2 : ℝ) ^ k) ^ (2 * (j + 1)) • c j)‖ ≤
        C * (h₀ / (2 : ℝ) ^ k) ^ (2 * (m + 1))) :
    rombergExtrapolation
        (fun k ↦ uStar + ∑ j ∈ Finset.range m, (h₀ / (2 : ℝ) ^ k) ^ (2 * (j + 1)) • c j) g m =
        uStar ∧
      ‖rombergExtrapolation U g m - uStar‖ ≤
        C * (∏ i ∈ Finset.range m,
          ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (m + 1)) / ((4 : ℝ) ^ (i + 1) - 1)) *
          (h₀ / (2 : ℝ) ^ g) ^ (2 * (m + 1)) :=
  ⟨richardsonTableau_romberg_elim hh₀ uStar c hm,
   norm_richardsonTableau_romberg_sub_le hh₀ hrem hm⟩

/-- Central-difference staircase (first derivative): one Romberg step `R(1, 1)` applied to the
3-point centered difference `D₁(2h / 2^k)` reproduces the 5-point `O(h ^ 4)` centered stencil. -/
theorem rombergExtrapolation_centered3_deriv1 (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    rombergExtrapolation
        (fun k ↦ (f (x₀ + 2 * h / (2 : ℝ) ^ k) - f (x₀ - 2 * h / (2 : ℝ) ^ k)) /
          (2 * (2 * h / (2 : ℝ) ^ k))) 1 1 =
      (f (x₀ - 2 * h) - 8 * f (x₀ - h) + 8 * f (x₀ + h) - f (x₀ + 2 * h)) / (12 * h) := by
  rw [rombergExtrapolation_simpson_real]
  field_simp [hh]
  ring

/-- Central-difference staircase (second derivative): one Romberg step `R(1, 1)` applied to the
3-point centered second difference `D₂(2h / 2^k)` reproduces the 5-point `O(h ^ 4)` stencil. -/
theorem rombergExtrapolation_centered3_deriv2 (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    rombergExtrapolation
        (fun k ↦ (f (x₀ - 2 * h / (2 : ℝ) ^ k) - 2 * f x₀ + f (x₀ + 2 * h / (2 : ℝ) ^ k)) /
          (2 * h / (2 : ℝ) ^ k) ^ 2) 1 1 =
      (-f (x₀ - 2 * h) + 16 * f (x₀ - h) - 30 * f x₀ + 16 * f (x₀ + h) - f (x₀ + 2 * h)) /
        (12 * h ^ 2) := by
  rw [rombergExtrapolation_simpson_real]
  field_simp [hh]
  ring

end RichardsonTableau

/-! ### 2. Fornberg Stencils, Optimal Step-Size Balancing, and Centered Equivalences -/

section FornbergStencils

private lemma fornbergStencilWeights_comp_equiv {K ι ι' : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (x : ι → K) (e : ι' ≃ ι) (m : ℕ) (xStar : K) (j : ι') :
    fornbergStencilWeights (x ∘ e) m xStar j = fornbergStencilWeights x m xStar (e j) := by
  have hbasis : Lagrange.basis Finset.univ (x ∘ e) j = Lagrange.basis Finset.univ x (e j) := by
    simp only [Lagrange.basis, Function.comp_apply]
    refine Finset.prod_bij (fun a _ ↦ e a) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (e.injective h), Finset.mem_univ _⟩
    · intro _ _ _ _ h
      exact e.injective h
    · intro b hb
      refine ⟨e.symm b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1
        ((e.apply_symm_apply b).symm.trans (congrArg e h)), Finset.mem_univ _⟩,
        e.apply_symm_apply b⟩
    · intro _ _
      rfl
  rw [fornbergStencilWeights_apply, fornbergStencilWeights_apply, hbasis]

/-- Arbitrary-index Taylor remainder bound for Fornberg finite-difference stencils over any
nonempty finite index type `ι` (`m < Fintype.card ι`, `0 < h`). -/
theorem fornbergStencilEval_taylorError_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {m : ℕ} (hm : m < Fintype.card ι) {c : ι → ℝ} (hc : Function.Injective c)
    {f : ℝ → ℝ} {a b xStar h M : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ (Fintype.card ι : ℕ) f (Set.Icc a b))
    (hxStar : xStar ∈ Set.Icc a b)
    (hnodes : ∀ j : ι, xStar + h * c j ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b,
      |iteratedDerivWithin (Fintype.card ι) f (Set.Icc a b) t| ≤ M) :
    |fornbergStencilEval (fun j ↦ xStar + h * c j) m xStar (fun j ↦ f (xStar + h * c j)) -
        iteratedDerivWithin m f (Set.Icc a b) xStar| ≤
      ((∑ j : ι, |fornbergStencilWeights c m 0 j| * |c j| ^ Fintype.card ι) /
        ((Fintype.card ι).factorial : ℝ)) * M * h ^ (Fintype.card ι - m) := by
  -- Step 1: reindex `ι` via an equivalence `e : Fin (n + 1) ≃ ι`.
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  let n : ℕ := Fintype.card ι - 1
  have hn : Fintype.card ι = n + 1 := (Nat.sub_add_cancel hcard_pos).symm
  have hm' : m ≤ n := by omega
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let c' : Fin (n + 1) → ℝ := c ∘ e
  have hc' : Function.Injective c' := hc.comp e.injective
  have hf' : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b) := by rw [← hn]; exact hf
  have hnodes' : ∀ j : Fin (n + 1), xStar + h * c' j ∈ Set.Icc a b := fun j ↦ hnodes (e j)
  have hM' : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (n + 1) f (Set.Icc a b) t| ≤ M := by
    rw [← hn]; exact hM
  -- Step 2: apply the ordered `Fin (n + 1)` Taylor bound and transport back along `e`.
  have hbound := fornbergStencil_taylorError_bound hm' hc' hh hf' hxStar hnodes' hM'
  have heval :
      fornbergStencilEval (fun j : Fin (n + 1) ↦ xStar + h * c' j) m xStar
          (fun j ↦ f (xStar + h * c' j)) =
        fornbergStencilEval (fun j : ι ↦ xStar + h * c j) m xStar
          (fun j ↦ f (xStar + h * c j)) := by
    simp only [fornbergStencilEval_apply]
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    change fornbergStencilWeights ((fun i ↦ xStar + h * c i) ∘ e) m xStar j •
        f (xStar + h * c (e j)) =
      fornbergStencilWeights (fun i ↦ xStar + h * c i) m xStar (e j) • f (xStar + h * c (e j))
    rw [fornbergStencilWeights_comp_equiv (fun i ↦ xStar + h * c i) e m xStar j]
  have hsum :
      (∑ j : Fin (n + 1), |fornbergStencilWeights c' m 0 j| * |c' j| ^ (n + 1)) =
        ∑ j : ι, |fornbergStencilWeights c m 0 j| * |c j| ^ Fintype.card ι := by
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    rw [fornbergStencilWeights_comp_equiv c e m 0 j, hn]
    rfl
  rw [heval, hsum, ← hn] at hbound
  exact hbound.trans_eq (by ring)

/-- **Main Fornberg Finite-Difference & Optimal Step-Size Theorem**: combining
1. Exact differentiation of every polynomial of degree `≤ n` on the scaled stencil
   `xStar + h * c j`;
2. Explicit `O(h ^ (n + 1 - m))` Taylor truncation error bound on `C^{n + 1}([a, b])`;
3. Positivity, exact minimal value, global optimality, and strict uniqueness of
   `PaperLib.NumericalDifferentiation.optimalStepSize` for
   `PaperLib.NumericalDifferentiation.totalDifferentiationError`. -/
theorem fornbergFiniteDiff_exactOptimalOrder {n m : ℕ} (hm : m ≤ n)
    {c : Fin (n + 1) → ℝ} (hc : Function.Injective c)
    {f : ℝ → ℝ} {a b xStar h M : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    (hxStar : xStar ∈ Set.Icc a b)
    (hnodes : ∀ j : Fin (n + 1), xStar + h * c j ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (n + 1) f (Set.Icc a b) t| ≤ M) :
    (∀ p : ℝ[X], p.natDegree ≤ n →
        fornbergStencilEval (fun j ↦ xStar + h * c j) m xStar
            (fun j ↦ p.eval (xStar + h * c j)) =
          (Polynomial.derivative^[m] p).eval xStar) ∧
      |fornbergStencilEval (fun j ↦ xStar + h * c j) m xStar (fun j ↦ f (xStar + h * c j)) -
          iteratedDerivWithin m f (Set.Icc a b) xStar| ≤
        ((∑ j : Fin (n + 1), |fornbergStencilWeights c m 0 j| * |c j| ^ (n + 1)) /
          ((n + 1).factorial : ℝ)) * M * h ^ (n + 1 - m) ∧
      (∀ {C₁ C₂ ε pOpt mOpt : ℝ},
        0 < C₁ → 0 < C₂ → 0 < ε → 0 < pOpt → 0 < mOpt →
        0 < optimalStepSize C₁ C₂ ε pOpt mOpt ∧
        totalDifferentiationError C₁ C₂ ε pOpt mOpt (optimalStepSize C₁ C₂ ε pOpt mOpt) =
          (pOpt + mOpt) * (C₁ / mOpt) ^ (mOpt / (pOpt + mOpt)) *
            (C₂ * ε / pOpt) ^ (pOpt / (pOpt + mOpt)) ∧
        (∀ h' : ℝ, 0 < h' →
          totalDifferentiationError C₁ C₂ ε pOpt mOpt (optimalStepSize C₁ C₂ ε pOpt mOpt) ≤
            totalDifferentiationError C₁ C₂ ε pOpt mOpt h') ∧
        (∀ h' : ℝ, 0 < h' →
          h' ≠ optimalStepSize C₁ C₂ ε pOpt mOpt →
          totalDifferentiationError C₁ C₂ ε pOpt mOpt (optimalStepSize C₁ C₂ ε pOpt mOpt) <
            totalDifferentiationError C₁ C₂ ε pOpt mOpt h')) := by
  have hscaled : Function.Injective (fun j : Fin (n + 1) ↦ xStar + h * c j) := fun i j hij ↦
    hc (mul_left_cancel₀ hh.ne' (add_left_cancel hij))
  refine ⟨fun p hp ↦ fornbergStencil_exact_on_polyNatDegreeLe hscaled m xStar hp,
    (fornbergStencil_taylorError_bound hm hc hh hf hxStar hnodes hM).trans_eq (by ring), ?_⟩
  intro C₁ C₂ ε pOpt mOpt hC₁ hC₂ hε hpOpt hmOpt
  exact ⟨optimalStepSize_pos hC₁ hC₂ hε hpOpt hmOpt,
    totalDifferentiationError_optimalStepSize hC₁ hC₂ hε hpOpt hmOpt,
    fun h' hh' ↦ optimalStepSize_truncationRoundoff hC₁ hC₂ hε hpOpt hmOpt hh',
    fun h' hh' hne ↦ optimalStepSize_strict_unique hC₁ hC₂ hε hpOpt hmOpt hh' hne⟩

/-- Canonical symmetric 3-point stencil offsets `(-1, 0, 1)`. -/
@[expose] def centered3Nodes {R : Type*} [Ring R] : Fin 3 → R
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Coordinate `0` of `centered3Nodes` is `-1`. -/
@[simp] theorem centered3Nodes_zero {R : Type*} [Ring R] :
    (centered3Nodes : Fin 3 → R) 0 = -1 := rfl

/-- Coordinate `1` of `centered3Nodes` is `0`. -/
@[simp] theorem centered3Nodes_one {R : Type*} [Ring R] :
    (centered3Nodes : Fin 3 → R) 1 = 0 := rfl

/-- Coordinate `2` of `centered3Nodes` is `1`. -/
@[simp] theorem centered3Nodes_two {R : Type*} [Ring R] :
    (centered3Nodes : Fin 3 → R) 2 = 1 := rfl

/-- Vector-notation equality for `centered3Nodes`. -/
theorem centered3Nodes_eq_vec {R : Type*} [Ring R] :
    (centered3Nodes : Fin 3 → R) = ![(-1 : R), 0, 1] := by
  ext i
  fin_cases i <;> rfl

/-- Injectivity of `centered3Nodes` over any ring of characteristic zero. -/
theorem injective_centered3Nodes {R : Type*} [Ring R] [CharZero R] :
    Function.Injective (centered3Nodes : Fin 3 → R) := by
  have hcast : ∀ i : Fin 3, (centered3Nodes i : R) = Int.cast ((i.1 : ℤ) - 1) := fun i ↦ by
    fin_cases i <;> simp
  intro i j hij
  rw [hcast i, hcast j] at hij
  have hint : (i.1 : ℤ) - 1 = (j.1 : ℤ) - 1 := Int.cast_injective hij
  exact Fin.ext (by omega)

/-- Canonical symmetric 5-point stencil offsets `(-2, -1, 0, 1, 2)`. -/
@[expose] def centered5Nodes {R : Type*} [Ring R] : Fin 5 → R
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2

/-- Coordinate `0` of `centered5Nodes` is `-2`. -/
@[simp] theorem centered5Nodes_zero {R : Type*} [Ring R] :
    (centered5Nodes : Fin 5 → R) 0 = -2 := rfl

/-- Coordinate `1` of `centered5Nodes` is `-1`. -/
@[simp] theorem centered5Nodes_one {R : Type*} [Ring R] :
    (centered5Nodes : Fin 5 → R) 1 = -1 := rfl

/-- Coordinate `2` of `centered5Nodes` is `0`. -/
@[simp] theorem centered5Nodes_two {R : Type*} [Ring R] :
    (centered5Nodes : Fin 5 → R) 2 = 0 := rfl

/-- Coordinate `3` of `centered5Nodes` is `1`. -/
@[simp] theorem centered5Nodes_three {R : Type*} [Ring R] :
    (centered5Nodes : Fin 5 → R) 3 = 1 := rfl

/-- Coordinate `4` of `centered5Nodes` is `2`. -/
@[simp] theorem centered5Nodes_four {R : Type*} [Ring R] :
    (centered5Nodes : Fin 5 → R) 4 = 2 := rfl

/-- Vector-notation equality for `centered5Nodes`. -/
theorem centered5Nodes_eq_vec {R : Type*} [Ring R] :
    (centered5Nodes : Fin 5 → R) = ![(-2 : R), -1, 0, 1, 2] := by
  ext i
  fin_cases i <;> rfl

/-- Injectivity of `centered5Nodes` over any ring of characteristic zero. -/
theorem injective_centered5Nodes {R : Type*} [Ring R] [CharZero R] :
    Function.Injective (centered5Nodes : Fin 5 → R) := by
  have hcast : ∀ i : Fin 5, (centered5Nodes i : R) = Int.cast ((i.1 : ℤ) - 2) := fun i ↦ by
    fin_cases i <;> simp
  intro i j hij
  rw [hcast i, hcast j] at hij
  have hint : (i.1 : ℤ) - 2 = (j.1 : ℤ) - 2 := Int.cast_injective hij
  exact Fin.ext (by omega)

/-- Connecting Romberg extrapolation directly to Fornberg stencils: one Romberg step `R(1, 1)` of
the 3-point centered first-derivative Fornberg stencil equals the 5-point stencil. -/
theorem rombergExtrapolation_fornberg_centered3_eq_centered5_deriv1 (f : ℝ → ℝ) (x₀ : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    rombergExtrapolation
        (fun k ↦ fornbergStencilEval
          (fun j : Fin 3 ↦ x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j) 1 x₀
          (fun j ↦ f (x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j))) 1 1 =
      fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * centered5Nodes j) 1 x₀
        (fun j ↦ f (x₀ + h * centered5Nodes j)) := by
  have h1 : ∀ k : ℕ,
      fornbergStencilEval (fun j : Fin 3 ↦ x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j) 1 x₀
          (fun j ↦ f (x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j)) =
        (f (x₀ + 2 * h / (2 : ℝ) ^ k) - f (x₀ - 2 * h / (2 : ℝ) ^ k)) /
          (2 * (2 * h / (2 : ℝ) ^ k)) := fun k ↦ by
    have hk : 2 * h / (2 : ℝ) ^ k ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hh) (pow_ne_zero k two_ne_zero)
    simp only [centered3Nodes_eq_vec]
    exact fornbergStencilEval_centered3_deriv1 f x₀ hk
  simp_rw [h1]
  rw [rombergExtrapolation_centered3_deriv1 f x₀ hh]
  simp only [centered5Nodes_eq_vec]
  exact (fornbergStencilEval_centered5_deriv1 f x₀ hh).symm

/-- Connecting Romberg extrapolation directly to Fornberg stencils: one Romberg step `R(1, 1)` of
the 3-point centered second-derivative Fornberg stencil equals the 5-point stencil. -/
theorem rombergExtrapolation_fornberg_centered3_eq_centered5_deriv2 (f : ℝ → ℝ) (x₀ : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    rombergExtrapolation
        (fun k ↦ fornbergStencilEval
          (fun j : Fin 3 ↦ x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j) 2 x₀
          (fun j ↦ f (x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j))) 1 1 =
      fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * centered5Nodes j) 2 x₀
        (fun j ↦ f (x₀ + h * centered5Nodes j)) := by
  have h1 : ∀ k : ℕ,
      fornbergStencilEval (fun j : Fin 3 ↦ x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j) 2 x₀
          (fun j ↦ f (x₀ + (2 * h / (2 : ℝ) ^ k) * centered3Nodes j)) =
        (f (x₀ - 2 * h / (2 : ℝ) ^ k) - 2 * f x₀ + f (x₀ + 2 * h / (2 : ℝ) ^ k)) /
          (2 * h / (2 : ℝ) ^ k) ^ 2 := fun k ↦ by
    have hk : 2 * h / (2 : ℝ) ^ k ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hh) (pow_ne_zero k two_ne_zero)
    simp only [centered3Nodes_eq_vec]
    exact fornbergStencilEval_centered3_deriv2 f x₀ hk
  simp_rw [h1]
  rw [rombergExtrapolation_centered3_deriv2 f x₀ hh]
  simp only [centered5Nodes_eq_vec]
  exact (fornbergStencilEval_centered5_deriv2 f x₀ hh).symm

end FornbergStencils

/-! ### 3. Squire–Trapp Holomorphic Complex-Step Differentiation -/

section ComplexStep

/-- Subtraction-free relative stability: a relative perturbation `|δ| ≤ ε` in the imaginary-part
evaluation induces at most relative error `ε` in
`PaperLib.NumericalDifferentiation.complexStepDeriv`, with zero `1 / h` amplification. -/
theorem complexStepDeriv_relative_stability (f : ℂ → ℂ) (x h : ℝ) {δ ε : ℝ} (hδ : |δ| ≤ ε) :
    |((1 + δ) * (f ((x : ℂ) + (h : ℂ) * Complex.I)).im) / h - complexStepDeriv f x h| ≤
      ε * |complexStepDeriv f x h| := by
  have hrew :
      ((1 + δ) * (f ((x : ℂ) + (h : ℂ) * Complex.I)).im) / h - complexStepDeriv f x h =
        δ * complexStepDeriv f x h := by
    rw [complexStepDeriv_apply]
    ring
  rw [hrew, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)

/-- **Squire–Trapp Complex-Step Derivative Theorem**: for a real-on-real function `f : ℂ → ℂ`
that is `C⁵`-holomorphic on `Metric.ball (x : ℂ) R` (`0 < R`, `0 < |h| < R`) with third and fifth
derivative bounds `M₃` and `M₅`:
1. Second-order accuracy `|Im(f(x + i h)) / h - Re(f'(x))| ≤ (M₃ / 6) h²`;
2. Fourth-order Squire–Trapp expansion with remainder `(M₅ / 120) h⁴`;
3. Cancellation-free relative stability independent of `1 / h`. -/
theorem complexStepDeriv_secondOrder_noSubtraction {f : ℂ → ℂ} {x R M₃ M₅ : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℂ 5 f (Metric.ball (x : ℂ) R))
    (hreal : ∀ t : ℝ, (f (t : ℂ)).im = 0)
    (hM₃ : ∀ z ∈ Metric.ball (x : ℂ) R, ‖iteratedDeriv 3 f z‖ ≤ M₃)
    (hM₅ : ∀ z ∈ Metric.ball (x : ℂ) R, ‖iteratedDeriv 5 f z‖ ≤ M₅)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepDeriv f x h - (deriv f (x : ℂ)).re| ≤ (M₃ / 6) * h ^ 2 ∧
      |complexStepDeriv f x h -
          ((deriv f (x : ℂ)).re - (h ^ 2 / 6) * (iteratedDeriv 3 f (x : ℂ)).re)| ≤
        (M₅ / 120) * h ^ 4 ∧
      (∀ {δ ε : ℝ}, 0 ≤ ε → |δ| ≤ ε →
        |((1 + δ) * (f ((x : ℂ) + (h : ℂ) * Complex.I)).im) / h - complexStepDeriv f x h| ≤
          ε * |complexStepDeriv f x h|) := by
  have hf3 : ContDiffOn ℂ 3 f (Metric.ball (x : ℂ) R) := hf.of_le (by norm_num)
  exact ⟨complexStepDeriv_secondOrder_error hR hf3 hreal hM₃ hh0 hhR,
    complexStepDeriv_fourthOrder_expansion hR hf hreal hM₅ hh0 hhR,
    fun _ hδ ↦ complexStepDeriv_relative_stability f x h hδ⟩

end ComplexStep

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

-- Concrete Romberg elimination witness: `R(2, 2)` recovers `7` exactly from a two-term
-- even-order expansion `7 + 3 (1 / 2^k)^2 + 5 (1 / 2^k)^4`, whereas `R(0, 0) ≠ 7` and
-- `R(1, 1) ≠ 7`.
example :
    let U : ℕ → ℝ := fun k ↦
      (7 : ℝ) + 3 * (1 / (2 : ℝ) ^ k) ^ 2 + 5 * (1 / (2 : ℝ) ^ k) ^ 4
    rombergExtrapolation U 0 0 ≠ 7 ∧
      rombergExtrapolation U 1 1 ≠ 7 ∧
      rombergExtrapolation U 2 2 = 7 := by
  intro U
  refine ⟨?_, ?_, ?_⟩
  · simp only [NumericalAnalysis.richardsonTableau_zero_right]
    dsimp only [U]
    norm_num
  · rw [rombergExtrapolation_simpson_real]
    dsimp only [U]
    norm_num
  · rw [rombergExtrapolation_boole_real]
    dsimp only [U]
    norm_num

-- Full non-vacuity and saturation witness for `richardsonTableau_eliminates_errorOrders`:
-- instantiating `r = 2`, `p k = 2 * (k + 1)`, `h₀ = 1`, `C = 1`, `uStar = 1`, `g = 2`, `m = 2`,
-- witnessing exact order elimination, the `O(2 ^ (-12))` remainder bound, the general uniform
-- perturbation bound, and exact saturation on `rem k = (-1) ^ k * (1 / 4)`.
example :
    let p : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) + 1)
    let S : ℕ → ℝ := fun k ↦ 1 + ∑ j ∈ Finset.range 2, (1 / (2 : ℝ) ^ k) ^ (p j) • (1 : ℝ)
    let U : ℕ → ℝ := fun k ↦ S k + (1 / (2 : ℝ) ^ k) ^ 6
    let rem : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (1 / 4 : ℝ)
    NumericalAnalysis.richardsonTableau (richardsonScheduleDenom 2 p) S 2 2 = 1 ∧
      ‖NumericalAnalysis.richardsonTableau (richardsonScheduleDenom 2 p) U 2 2 - 1‖ ≤
        (∏ i ∈ Finset.range 2, ((2 : ℝ) ^ p i + (2 : ℝ) ^ p 2) / ((2 : ℝ) ^ p i - 1)) *
          (1 / (2 : ℝ) ^ 2) ^ (p 2) ∧
      (∀ {ε : ℝ} {η : ℕ → ℝ}, (∀ k, ‖η k‖ ≤ ε) →
        ‖NumericalAnalysis.richardsonTableau (richardsonScheduleDenom 2 p) η 2 2‖ ≤
          ε * ∏ i ∈ Finset.range 2, ((2 : ℝ) ^ p i + 1) / ((2 : ℝ) ^ p i - 1)) ∧
      ‖NumericalAnalysis.richardsonTableau (richardsonScheduleDenom 2 p) rem 2 2‖ =
        (1 / 4 : ℝ) * ∏ i ∈ Finset.range 2, ((2 : ℝ) ^ p i + 1) / ((2 : ℝ) ^ p i - 1) := by
  intro p S U rem
  have hp : ∀ i, 0 < p i := fun i ↦ by dsimp [p]; positivity
  have hp0 : (2 : ℝ) ^ p 0 = 4 := by
    rw [show p 0 = ((2 : ℕ) : ℝ) by dsimp [p]; norm_num, Real.rpow_natCast]
    norm_num
  have hp1 : (2 : ℝ) ^ p 1 = 16 := by
    rw [show p 1 = ((4 : ℕ) : ℝ) by dsimp [p]; norm_num, Real.rpow_natCast]
    norm_num
  have hrem : ∀ k, ‖U k - S k‖ ≤ 1 * (1 / (2 : ℝ) ^ k) ^ (p 2) := fun k ↦ by
    have hdiff : U k - S k = (1 / (2 : ℝ) ^ k) ^ 6 := by dsimp [U]; ring
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp2 : p 2 = ((6 : ℕ) : ℝ) := by dsimp [p]; norm_num
    rw [hp2, one_mul, Real.rpow_natCast]
  have hmain := richardsonTableau_eliminates_errorOrders (h₀ := 1) (r := 2) (C := 1)
    zero_le_one one_lt_two hp U 1 (fun _ ↦ (1 : ℝ)) (le_refl 2) hrem
  refine ⟨hmain.1, hmain.2.1.trans_eq (by ring), hmain.2.2, ?_⟩
  have hsat :
      NumericalAnalysis.richardsonTableau (richardsonScheduleDenom 2 p) rem 2 2 =
        (17 / 36 : ℝ) := by
    simp only [NumericalAnalysis.richardsonTableau_succ_succ,
      NumericalAnalysis.richardsonTableau_zero_right, richardsonExtrapStep_def,
      richardsonScheduleDenom_def, smul_eq_mul, hp0, hp1, rem]
    norm_num
  rw [hsat, Real.norm_eq_abs, abs_of_nonneg (by norm_num), Finset.prod_range_succ,
    Finset.prod_range_one, hp0, hp1]
  norm_num

-- Full non-vacuity witness for `fornbergFiniteDiff_exactOptimalOrder`: instantiating the
-- 3-point centered first-derivative stencil (`n = 2, m = 1`) on `f(t) = t ^ 3` over `[-1, 1]` at
-- `xStar = 0`, `h = 1 / 2`, `M = 6` and optimal step parameters `(C₁, C₂, ε, pOpt, mOpt) =
-- (1, 1, 1 / 4, 2, 1)`, witnessing polynomial exactness, Taylor error bound, step positivity,
-- exact optimal step value `1 / 2`, closed-form minimal error `3 / 4`, global optimality, and
-- strict uniqueness.
example :
    (∀ q : ℝ[X], q.natDegree ≤ 2 →
        fornbergStencilEval (fun j : Fin 3 ↦ (0 : ℝ) + (1 / 2 : ℝ) * centered3Nodes j) 1 0
            (fun j ↦ q.eval ((0 : ℝ) + (1 / 2 : ℝ) * centered3Nodes j)) =
          (Polynomial.derivative^[1] q).eval 0) ∧
      |fornbergStencilEval (fun j : Fin 3 ↦ (0 : ℝ) + (1 / 2 : ℝ) * centered3Nodes j) 1 0
            (fun j ↦ ((0 : ℝ) + (1 / 2 : ℝ) * centered3Nodes j) ^ 3) -
          iteratedDerivWithin 1 (fun t : ℝ ↦ t ^ 3) (Set.Icc (-1) 1) 0| ≤
        ((∑ j : Fin 3,
            |fornbergStencilWeights (centered3Nodes : Fin 3 → ℝ) 1 0 j| *
              |centered3Nodes j| ^ 3) / (Nat.factorial 3 : ℝ)) * 6 * (1 / 2 : ℝ) ^ 2 ∧
      0 < optimalStepSize 1 1 (1 / 4) 2 1 ∧
      optimalStepSize 1 1 (1 / 4) 2 1 = 1 / 2 ∧
      totalDifferentiationError 1 1 (1 / 4) 2 1 (optimalStepSize 1 1 (1 / 4) 2 1) =
        (2 + 1 : ℝ) * ((1 : ℝ) / 1) ^ ((1 : ℝ) / (2 + 1)) *
          ((1 : ℝ) * (1 / 4) / 2) ^ ((2 : ℝ) / (2 + 1)) ∧
      totalDifferentiationError 1 1 (1 / 4) 2 1 (optimalStepSize 1 1 (1 / 4) 2 1) = 3 / 4 ∧
      (∀ h' : ℝ, 0 < h' →
        totalDifferentiationError 1 1 (1 / 4) 2 1 (optimalStepSize 1 1 (1 / 4) 2 1) ≤
          totalDifferentiationError 1 1 (1 / 4) 2 1 h') ∧
      (∀ h' : ℝ, 0 < h' → h' ≠ optimalStepSize 1 1 (1 / 4) 2 1 →
        totalDifferentiationError 1 1 (1 / 4) 2 1 (optimalStepSize 1 1 (1 / 4) 2 1) <
          totalDifferentiationError 1 1 (1 / 4) 2 1 h') := by
  have hf : ContDiffOn ℝ (2 + 1 : ℕ) (fun t : ℝ ↦ t ^ 3) (Set.Icc (-1) 1) :=
    contDiffOn_id.pow 3
  have hnodes : ∀ j : Fin 3, (0 : ℝ) + (1 / 2 : ℝ) * centered3Nodes j ∈ Set.Icc (-1) 1 := by
    intro j
    fin_cases j <;> simp only [Set.mem_Icc] <;> norm_num
  have hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin 3 (fun u : ℝ ↦ u ^ 3) (Set.Icc (-1) 1) t| ≤ 6 := by
    intro t ht
    have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hf' : ContDiff ℝ 3 (fun u : ℝ ↦ u ^ 3) := contDiff_id.pow 3
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hf'.contDiffAt ht, iteratedDeriv_pow]
    norm_num
  have hmain := fornbergFiniteDiff_exactOptimalOrder (n := 2) (m := 1) (by omega)
    (injective_centered3Nodes (R := ℝ)) (f := fun t : ℝ ↦ t ^ 3) (a := -1) (b := 1)
    (xStar := 0) (h := 1 / 2) (M := 6) (by norm_num) hf (by norm_num) hnodes hM
  have hopt := hmain.2.2 (C₁ := 1) (C₂ := 1) (ε := 1 / 4) (pOpt := 2) (mOpt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep : optimalStepSize 1 1 (1 / 4) 2 1 = 1 / 2 := by
    rw [optimalStepSize_apply]
    have hbase : (1 * 1 * (1 / 4 : ℝ)) / (2 * 1) = (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hexp : ((3 : ℕ) : ℝ) * (2 + 1 : ℝ)⁻¹ = 1 := by norm_num
    rw [hbase, ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num), hexp,
      Real.rpow_one]
  have herr : totalDifferentiationError 1 1 (1 / 4) 2 1 (optimalStepSize 1 1 (1 / 4) 2 1) =
      3 / 4 := by
    rw [hstep, totalDifferentiationError_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  refine ⟨hmain.1, hmain.2.1, hopt.1, hstep, hopt.2.1, herr, hopt.2.2.1, hopt.2.2.2⟩

-- Full non-vacuity witness for `complexStepDeriv_secondOrder_noSubtraction`: instantiating
-- `f(z) = z ^ 3` at `x = 1`, `R = 2`, `h = 1 / 2` with sharp constants `M₃ = 6`, `M₅ = 0`,
-- witnessing the second-order bound, fourth-order Squire–Trapp expansion, full relative stability,
-- and concrete nonzero evaluation `11 / 4` at `δ = ε = 1 / 16`.
example :
    |complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2) -
        (deriv (fun z : ℂ ↦ z ^ 3) (1 : ℂ)).re| ≤ (6 / 6 : ℝ) * (1 / 2 : ℝ) ^ 2 ∧
      |complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2) -
          ((deriv (fun z : ℂ ↦ z ^ 3) (1 : ℂ)).re -
            ((1 / 2 : ℝ) ^ 2 / 6) *
              (iteratedDeriv 3 (fun z : ℂ ↦ z ^ 3) (1 : ℂ)).re)| ≤
        (0 / 120 : ℝ) * (1 / 2 : ℝ) ^ 4 ∧
      (∀ {δ ε : ℝ}, 0 ≤ ε → |δ| ≤ ε →
        |((1 + δ) * (((1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 3).im) / (1 / 2 : ℝ) -
            complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2)| ≤
          ε * |complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2)|) ∧
      complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2) = 11 / 4 ∧
      |((1 + (1 / 16 : ℝ)) * (((1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 3).im) / (1 / 2 : ℝ) -
          complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2)| =
        (1 / 16 : ℝ) * |complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2)| := by
  have hf : ContDiffOn ℂ 5 (fun z : ℂ ↦ z ^ 3) (Metric.ball (1 : ℂ) 2) :=
    contDiffOn_id.pow 3
  have hreal : ∀ t : ℝ, (((t : ℂ) ^ 3)).im = 0 := fun t ↦ by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have hM₃ : ∀ z ∈ Metric.ball (1 : ℂ) 2, ‖iteratedDeriv 3 (fun w : ℂ ↦ w ^ 3) z‖ ≤ 6 := by
    intro z _
    have hpow : iteratedDeriv 3 (fun w : ℂ ↦ w ^ 3) z = 6 := by
      rw [iteratedDeriv_pow]
      norm_num
    rw [hpow]
    norm_num
  have hM₅ : ∀ z ∈ Metric.ball (1 : ℂ) 2, ‖iteratedDeriv 5 (fun w : ℂ ↦ w ^ 3) z‖ ≤ 0 := by
    intro z _
    have hpow : iteratedDeriv 5 (fun w : ℂ ↦ w ^ 3) z = 0 := by
      rw [iteratedDeriv_pow]
      norm_num
    rw [hpow]
    norm_num
  have hmain := complexStepDeriv_secondOrder_noSubtraction (x := 1) (R := 2) (M₃ := 6) (M₅ := 0)
    (by norm_num) hf hreal hM₃ hM₅ (h := 1 / 2) (by norm_num) (by norm_num)
  have hval : complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2) = 11 / 4 := by
    rw [complexStepDeriv_cubic_eq 1 (by norm_num)]
    norm_num
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, hval, ?_⟩
  have him :
      (((1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 3).im / (1 / 2 : ℝ) =
        complexStepDeriv (fun z : ℂ ↦ z ^ 3) 1 (1 / 2) := by
    rw [complexStepDeriv_apply]
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, div_inv_eq_mul,
      Complex.ofReal_one]
  rw [show ((1 + (1 / 16 : ℝ)) * (((1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 3).im) /
        (1 / 2 : ℝ) =
      (1 + (1 / 16 : ℝ)) *
        ((((1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 3).im / (1 / 2 : ℝ)) by ring,
    him, hval]
  norm_num

end Witnesses

end

end PaperLib.NumericalDifferentiation
