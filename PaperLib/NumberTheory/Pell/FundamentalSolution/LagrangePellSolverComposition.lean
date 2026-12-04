module

public import PaperLib.Algebra.ContinuedFractions.PurePeriodic
public import PaperLib.Dynamics.Circle.ConvergentError
public import PaperLib.Dynamics.Circle.Ostrowski
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Pell
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import TauCeti.NumberTheory.QuadraticOrder.NormOne

import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
import PaperLib.NumberTheory.ContinuedFractions.DiophantineConvergents.LegendreHurwitz
import PaperLib.NumberTheory.Real.QuadraticSubfield
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagrange's Pell Solver, Brahmagupta Composition, and the Odd-Period Criterion

This module develops the classical structure theory of Pell's equation `x ^ 2 - d * y ^ 2 = 1`
and the negative Pell equation `x ^ 2 - d * y ^ 2 = -1` via regular continued fractions of
`√d`: Brahmagupta composition and the multiplicative group `PellSolutionGroup d`, the real
Dirichlet unit embedding `PellSolutionGroup d →* ℝˣ` and canonical embedding into quadratic
order norm-one units, Dirichlet's pigeonhole Diophantine approximation theorem, existence and
uniqueness of the minimal fundamental solution and cyclic generation of all solutions,
Legendre's theorem realizing every positive Pell solution as a convergent of `√d`, pure
periodicity of `√d + ⌊√d⌋` with primitive period `sqrtCFPeriod d`, the convergent norm identity
at period multiples, exact characterization of positive signed Pell solutions, identification
of the fundamental solution at `L - 1` (even period) or `2 L - 1` (odd period), the odd-period
criterion and odd-power parametrization for the negative Pell equation, and concrete witnesses
for `d = 2, 3, 5`. All results are proved under standard Lean axioms.

## Main declarations

* `NumberTheory.ContinuedFractionPell.PellSolutionGroup`, `pellSolutionGroup_x_mk`,
  `pellSolutionGroup_y_mk`, `brahmagupta_composition`, `brahmagupta_norm_mul`, `pellRealVal`,
  `pellRealEmbedding`, `pellRealEmbedding_injective`, `pellSolutionGroupToNormOneUnits`:
  Pell group, Brahmagupta identity, and unit embeddings.
* `NumberTheory.ContinuedFractionPell.dirichlet_pigeonhole_diophantine`,
  `pell_exists_nontrivial_of_not_isSquare`, `pell_exists_unit_ne_pm_one`,
  `pell_solvable_iff_not_isSquare`: Dirichlet pigeonhole approximation and Pell solvability.
* `NumberTheory.ContinuedFractionPell.fundamentalPellSolution`,
  `pell_allPositive_eq_pow_fundamental`, `pell_allNonneg_eq_pow_fundamental`,
  `pell_allSolutions_eq_pm_zpow_fundamental`, `pell_realVal_eq_pow_fundamental`,
  `pell_x_strictMono_pow`, `pell_y_strictMono_pow`: minimal fundamental solution and generation.
* `NumberTheory.ContinuedFractionPell.pell_positive_isConvergent_of_sqrt`: Legendre realization
  of positive Pell solutions as convergents of `√d`.
* `NumberTheory.ContinuedFractionPell.isPurelyPeriodic_sqrt_add_floor`, `sqrtCFPeriod`,
  `isPurelyPeriodicWith_sqrt_add_floor`, `isPrimitivePeriod_sqrt_add_floor`,
  `isPurelyPeriodicWith_cfIter_sqrt_one`, `isPrimitivePeriod_cfIter_sqrt_one`,
  `convergent_sqrt_sq_sub_eq_neg_one_pow`, `signedPell_pos_iff_convergent_period_multiple`,
  `fundamentalPellSolution_eq_convergent_evenPeriod`,
  `fundamentalPellSolution_eq_convergent_oddPeriod`, `negativePell_solvable_oddPeriod_bridge`,
  `negativePell_fundamental_convergent_of_oddPeriod`, `negativePell_allSolutions_oddPowers`:
  periodic continued fraction of `√d`, Lagrange solver, and negative Pell odd-period criterion.
* `NumberTheory.ContinuedFractionPell.pell_d2_witness`, `pell_d3_witness`, `pell_d5_witness`:
  concrete non-degenerate witnesses for `d = 2, 3, 5`.

## Source correspondence

* `def:pell-fund-comp-group` → `NumberTheory.ContinuedFractionPell.PellSolutionGroup`
* `thm:pell-fund-comp-brahmagupta` → `NumberTheory.ContinuedFractionPell.brahmagupta_composition`
* `thm:pell-fund-comp-norm-mul` → `NumberTheory.ContinuedFractionPell.brahmagupta_norm_mul`
* `def:pell-fund-comp-real-val` → `NumberTheory.ContinuedFractionPell.pellRealVal`
* `def:pell-fund-comp-real-emb` → `NumberTheory.ContinuedFractionPell.pellRealEmbedding`
* `thm:pell-fund-comp-real-emb-inj` →
  `NumberTheory.ContinuedFractionPell.pellRealEmbedding_injective`
* `def:pell-fund-comp-norm-one-units` →
  `NumberTheory.ContinuedFractionPell.pellSolutionGroupToNormOneUnits`
* `thm:pell-fund-comp-dirichlet` →
  `NumberTheory.ContinuedFractionPell.dirichlet_pigeonhole_diophantine`
* `thm:pell-fund-comp-solvable-iff` →
  `NumberTheory.ContinuedFractionPell.pell_solvable_iff_not_isSquare`
* `def:pell-fund-comp-fundamental` →
  `NumberTheory.ContinuedFractionPell.fundamentalPellSolution`
* `thm:pell-fund-comp-all-pos` →
  `NumberTheory.ContinuedFractionPell.pell_allPositive_eq_pow_fundamental`
* `thm:pell-fund-comp-all-sol` →
  `NumberTheory.ContinuedFractionPell.pell_allSolutions_eq_pm_zpow_fundamental`
* `thm:pell-fund-comp-legendre-conv` →
  `NumberTheory.ContinuedFractionPell.pell_positive_isConvergent_of_sqrt`
* `def:pell-fund-comp-period` → `NumberTheory.ContinuedFractionPell.sqrtCFPeriod`
* `thm:pell-fund-comp-conv-norm` →
  `NumberTheory.ContinuedFractionPell.convergent_sqrt_sq_sub_eq_neg_one_pow`
* `thm:pell-fund-comp-signed-iff` →
  `NumberTheory.ContinuedFractionPell.signedPell_pos_iff_convergent_period_multiple`
* `thm:pell-fund-comp-fund-even` →
  `NumberTheory.ContinuedFractionPell.fundamentalPellSolution_eq_convergent_evenPeriod`
* `thm:pell-fund-comp-fund-odd` →
  `NumberTheory.ContinuedFractionPell.fundamentalPellSolution_eq_convergent_oddPeriod`
* `thm:pell-fund-comp-neg-pell-iff` →
  `NumberTheory.ContinuedFractionPell.negativePell_solvable_oddPeriod_bridge`
* `thm:pell-fund-comp-neg-pell-fund` →
  `NumberTheory.ContinuedFractionPell.negativePell_fundamental_convergent_of_oddPeriod`
* `thm:pell-fund-comp-neg-pell-all` →
  `NumberTheory.ContinuedFractionPell.negativePell_allSolutions_oddPowers`
* `thm:pell-fund-comp-witnesses` → `NumberTheory.ContinuedFractionPell.pell_d2_witness`,
  `NumberTheory.ContinuedFractionPell.pell_d3_witness`,
  `NumberTheory.ContinuedFractionPell.pell_d5_witness`
-/

public section

namespace NumberTheory.ContinuedFractionPell

/-! ### Section 1: Pell Solution Group, Brahmagupta Composition & Dirichlet Unit Embedding -/

/-- The multiplicative group of integer solutions `(x, y)` to Pell's equation
`x ^ 2 - d * y ^ 2 = 1`, identified with `Pell.Solution₁ d`. -/
abbrev PellSolutionGroup (d : ℤ) : Type := Pell.Solution₁ d

/-- Definitional unfolding of `PellSolutionGroup d`. -/
theorem pellSolutionGroup_def (d : ℤ) : PellSolutionGroup d = Pell.Solution₁ d := rfl

/-- Extensionality for `PellSolutionGroup d` by `x`- and `y`-coordinates. -/
theorem pellSolutionGroup_ext {d : ℤ} {u v : PellSolutionGroup d}
    (hx : u.x = v.x) (hy : u.y = v.y) : u = v :=
  Pell.Solution₁.ext hx hy

/-- First coordinate of `Pell.Solution₁.mk`. -/
theorem pellSolutionGroup_x_mk (d x y : ℤ) (h : x ^ 2 - d * y ^ 2 = 1) :
    (Pell.Solution₁.mk x y h).x = x := rfl

/-- Second coordinate of `Pell.Solution₁.mk`. -/
theorem pellSolutionGroup_y_mk (d x y : ℤ) (h : x ^ 2 - d * y ^ 2 = 1) :
    (Pell.Solution₁.mk x y h).y = y := rfl

/-- First coordinate of the trivial Pell solution `1`. -/
theorem pellSolutionGroup_x_one (d : ℤ) : (1 : PellSolutionGroup d).x = 1 := rfl

/-- Second coordinate of the trivial Pell solution `1`. -/
theorem pellSolutionGroup_y_one (d : ℤ) : (1 : PellSolutionGroup d).y = 0 := rfl

/-- First coordinate of the Brahmagupta product of two Pell solutions. -/
theorem pellSolutionGroup_x_mul (d : ℤ) (u v : PellSolutionGroup d) :
    (u * v).x = u.x * v.x + d * (u.y * v.y) :=
  Pell.Solution₁.x_mul u v

/-- Second coordinate of the Brahmagupta product of two Pell solutions. -/
theorem pellSolutionGroup_y_mul (d : ℤ) (u v : PellSolutionGroup d) :
    (u * v).y = u.x * v.y + u.y * v.x :=
  Pell.Solution₁.y_mul u v

/-- First coordinate of the inverse of a Pell solution. -/
theorem pellSolutionGroup_x_inv (d : ℤ) (u : PellSolutionGroup d) :
    u⁻¹.x = u.x := rfl

/-- Second coordinate of the inverse of a Pell solution. -/
theorem pellSolutionGroup_y_inv (d : ℤ) (u : PellSolutionGroup d) :
    u⁻¹.y = -u.y := rfl

/-- **Brahmagupta's composition identity**: the binary quadratic form `x ^ 2 - d * y ^ 2` is
multiplicative under `(x₁, y₁) * (x₂, y₂) = (x₁ x₂ + d y₁ y₂, x₁ y₂ + y₁ x₂)`. -/
theorem brahmagupta_composition (d x₁ y₁ x₂ y₂ : ℤ) :
    (x₁ ^ 2 - d * y₁ ^ 2) * (x₂ ^ 2 - d * y₂ ^ 2) =
      (x₁ * x₂ + d * y₁ * y₂) ^ 2 - d * (x₁ * y₂ + y₁ * x₂) ^ 2 := by
  ring

/-- Multiplicativity of the quadratic norm on `ℤ√d`. -/
theorem brahmagupta_norm_mul (d : ℤ) (z w : ℤ√d) : (z * w).norm = z.norm * w.norm :=
  Zsqrtd.norm_mul z w

/-- The real value `u.x + u.y * √d` associated to a Pell solution `u : PellSolutionGroup d`. -/
noncomputable def pellRealVal (d : ℤ) (u : PellSolutionGroup d) : ℝ :=
  (u.x : ℝ) + (u.y : ℝ) * Real.sqrt d

/-- Definitional unfolding of `pellRealVal`. -/
theorem pellRealVal_def (d : ℤ) (u : PellSolutionGroup d) :
    pellRealVal d u = (u.x : ℝ) + (u.y : ℝ) * Real.sqrt d := by
  rfl

/-- The real value of the trivial Pell solution `1` is `1`. -/
@[simp] theorem pellRealVal_one (d : ℤ) : pellRealVal d 1 = 1 := by
  simp [pellRealVal_def]

/-- For `d ≥ 0`, `pellRealVal d` is multiplicative on `PellSolutionGroup d`. -/
@[simp] theorem pellRealVal_mul {d : ℤ} (hd : 0 ≤ d) (u v : PellSolutionGroup d) :
    pellRealVal d (u * v) = pellRealVal d u * pellRealVal d v := by
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  simp only [pellRealVal_def, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  push_cast
  linear_combination (u.y : ℝ) * (v.y : ℝ) * (Real.mul_self_sqrt hdR).symm

private lemma pellRealVal_pow {d : ℤ} (hd : 0 ≤ d) (u : PellSolutionGroup d) :
    ∀ k : ℕ, pellRealVal d (u ^ k) = pellRealVal d u ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, pellRealVal_mul hd, pellRealVal_pow hd u k]

/-- For `d ≥ 0`, the product of `u.x + u.y * √d` and its conjugate `u.x - u.y * √d` is `1`. -/
theorem pellRealVal_mul_conj {d : ℤ} (hd : 0 ≤ d) (u : PellSolutionGroup d) :
    ((u.x : ℝ) + (u.y : ℝ) * Real.sqrt d) * ((u.x : ℝ) - (u.y : ℝ) * Real.sqrt d) = 1 := by
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hprop : ((u.x : ℝ) ^ 2 - (d : ℝ) * (u.y : ℝ) ^ 2) = 1 := by exact_mod_cast u.prop
  linear_combination hprop - (u.y : ℝ) ^ 2 * Real.mul_self_sqrt hdR

/-- For `d ≥ 0`, the real value of any Pell solution is nonzero. -/
theorem pellRealVal_ne_zero {d : ℤ} (hd : 0 ≤ d) (u : PellSolutionGroup d) :
    pellRealVal d u ≠ 0 := by
  intro h0
  have h1 := pellRealVal_mul_conj hd u
  rw [← pellRealVal_def, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- The Dirichlet unit homomorphism `PellSolutionGroup d →* ℝˣ` sending `u` to `u.x + u.y * √d`. -/
noncomputable def pellRealEmbedding {d : ℤ} (hd : 0 ≤ d) : PellSolutionGroup d →* ℝˣ where
  toFun u := Units.mk0 (pellRealVal d u) (pellRealVal_ne_zero hd u)
  map_one' := by ext; exact pellRealVal_one d
  map_mul' u v := by ext; exact pellRealVal_mul hd u v

/-- Evaluation of `pellRealEmbedding` coerced to `ℝ`. -/
@[simp] theorem coe_pellRealEmbedding_apply {d : ℤ} (hd : 0 ≤ d) (u : PellSolutionGroup d) :
    ((pellRealEmbedding hd u : ℝˣ) : ℝ) = (u.x : ℝ) + (u.y : ℝ) * Real.sqrt d := by
  rfl

/-- For `d > 0`, the real embedding `PellSolutionGroup d →* ℝˣ` is injective. -/
theorem pellRealEmbedding_injective {d : ℤ} (hd : 0 < d) :
    Function.Injective (pellRealEmbedding hd.le) := by
  refine (injective_iff_map_eq_one (pellRealEmbedding hd.le)).mpr fun u hu ↦ ?_
  have hval : (u.x : ℝ) + (u.y : ℝ) * Real.sqrt d = 1 := by
    simpa [coe_pellRealEmbedding_apply] using congrArg (fun r : ℝˣ ↦ (r : ℝ)) hu
  have hconj : (u.x : ℝ) - (u.y : ℝ) * Real.sqrt d = 1 := by
    have hmc := pellRealVal_mul_conj hd.le u
    rwa [hval, one_mul] at hmc
  have hx : u.x = 1 := by exact_mod_cast (show (u.x : ℝ) = 1 by linarith)
  have hsqrt : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Int.cast_pos.mpr hd)
  have hy0 : (u.y : ℝ) = 0 :=
    (mul_eq_zero.mp (show (u.y : ℝ) * Real.sqrt (d : ℝ) = 0 by linarith)).resolve_right hsqrt.ne'
  exact Pell.Solution₁.ext hx (by exact_mod_cast hy0)

/-- Canonical group homomorphism from `PellSolutionGroup d` into the norm-one units of the
quadratic order of discriminant `d`. -/
noncomputable def pellSolutionGroupToNormOneUnits {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    PellSolutionGroup d →* TauCeti.QuadraticOrder.normOneUnits d hd :=
  TauCeti.QuadraticOrder.pellToNormOneUnits d hd

/-- Injectivity of the canonical homomorphism into norm-one units of the quadratic order. -/
theorem pellSolutionGroupToNormOneUnits_injective {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    Function.Injective (pellSolutionGroupToNormOneUnits hd) :=
  TauCeti.QuadraticOrder.pellToNormOneUnits_injective d hd

/-! ### Section 2: Dirichlet Pigeonhole Approximation & Existence of Nontrivial Pell Solutions -/

/-- **Dirichlet's pigeonhole approximation theorem**: for any real `α` and `N ≥ 1`, there exist
integers `p` and `1 ≤ q ≤ N` with `|q * α - p| < 1 / N`. -/
theorem dirichlet_pigeonhole_diophantine (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - p| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℕ := fun k ↦ ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋.toNat
  have hmaps : ∀ k ∈ Finset.range (N + 1), f k ∈ Finset.range N := by
    intro k _
    rw [Finset.mem_range]
    have hlo : (0 : ℝ) ≤ (N : ℝ) * Int.fract ((k : ℝ) * α) :=
      mul_nonneg hNpos.le (Int.fract_nonneg _)
    have hhi : (N : ℝ) * Int.fract ((k : ℝ) * α) < (N : ℝ) := by
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((k : ℝ) * α)) hNpos
    have hfl_lt : ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋ < (N : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hhi)
    have hf_eq : (f k : ℤ) = ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hlo)
    omega
  obtain ⟨j, hj, k, hk, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp : (Finset.range N).card <
      (Finset.range (N + 1)).card) hmaps
  rw [Finset.mem_range] at hj hk
  have hmain : ∀ {a b : ℕ}, a < b → b ≤ N → f a = f b →
      ∃ p : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - p| < 1 / (N : ℝ) := by
    intro a b hab hbN hfab
    refine ⟨⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋, b - a, by omega, by omega, ?_⟩
    have hfa_fl : (f a : ℤ) = ⌊(N : ℝ) * Int.fract ((a : ℝ) * α)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hNpos.le (Int.fract_nonneg _)))
    have hfb_fl : (f b : ℤ) = ⌊(N : ℝ) * Int.fract ((b : ℝ) * α)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hNpos.le (Int.fract_nonneg _)))
    have hfl_eq : ⌊(N : ℝ) * Int.fract ((a : ℝ) * α)⌋ =
        ⌊(N : ℝ) * Int.fract ((b : ℝ) * α)⌋ := by rw [← hfa_fl, ← hfb_fl, hfab]
    set m : ℝ := (⌊(N : ℝ) * Int.fract ((a : ℝ) * α)⌋ : ℝ)
    have ha1 : m ≤ (N : ℝ) * Int.fract ((a : ℝ) * α) := Int.floor_le _
    have ha2 : (N : ℝ) * Int.fract ((a : ℝ) * α) < m + 1 := Int.lt_floor_add_one _
    have hb1 : m ≤ (N : ℝ) * Int.fract ((b : ℝ) * α) := by
      rw [show m = (⌊(N : ℝ) * Int.fract ((b : ℝ) * α)⌋ : ℝ) by simp [m, hfl_eq]]
      exact Int.floor_le _
    have hb2 : (N : ℝ) * Int.fract ((b : ℝ) * α) < m + 1 := by
      rw [show m = (⌊(N : ℝ) * Int.fract ((b : ℝ) * α)⌋ : ℝ) by simp [m, hfl_eq]]
      exact Int.lt_floor_add_one _
    have hdiff : |(N : ℝ) * (Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α))| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hsub_eq : ((b - a : ℕ) : ℝ) * α - ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) =
        Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α) := by
      rw [Nat.cast_sub hab.le]; simp only [Int.fract, Int.cast_sub]; ring
    rw [abs_mul, abs_of_pos hNpos] at hdiff
    rw [hsub_eq, lt_div_iff₀ hNpos]
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmain hlt (by omega) heq
  · exact hmain hgt (by omega) heq.symm

/-- For every non-square positive integer `d`, Pell's equation has a positive nontrivial solution
with `1 < u.x` and `0 < u.y`. -/
theorem pell_exists_nontrivial_of_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    ∃ u : PellSolutionGroup d, 1 < u.x ∧ 0 < u.y :=
  Pell.Solution₁.exists_pos_of_not_isSquare hd hns

/-- For every non-square positive integer `d`, `PellSolutionGroup d` has a nontrivial element
different from `1` and `-1`. -/
theorem pell_exists_unit_ne_pm_one {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    ∃ u : PellSolutionGroup d, u ≠ 1 ∧ u ≠ -1 :=
  Pell.Solution₁.exists_nontrivial_of_not_isSquare hd hns

/-- For `d > 0`, Pell's equation has a nontrivial solution (`u ≠ 1` and `u ≠ -1`) if and only if
`d` is not a perfect square. -/
theorem pell_solvable_iff_not_isSquare {d : ℤ} (hd : 0 < d) :
    (∃ u : PellSolutionGroup d, u ≠ 1 ∧ u ≠ -1) ↔ ¬IsSquare d := by
  constructor
  · rintro ⟨u, hu1, hum1⟩
    have hy : u.y ≠ 0 := by
      intro h0
      rcases Pell.Solution₁.eq_one_or_neg_one_iff_y_eq_zero.mpr h0 with rfl | rfl
      · exact hu1 rfl
      · exact hum1 rfl
    exact (Pell.exists_iff_not_isSquare hd).mp ⟨u.x, u.y, u.prop, hy⟩
  · exact pell_exists_unit_ne_pm_one hd

/-! ### Section 3: Minimal Fundamental Solution & Cyclic Generation -/

/-- The unique minimal fundamental solution of Pell's equation for a non-square `d > 0`. -/
noncomputable def fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    PellSolutionGroup d :=
  Classical.choose (Pell.IsFundamental.exists_of_not_isSquare hd hns)

/-- `fundamentalPellSolution hd hns` satisfies `Pell.IsFundamental`. -/
theorem isFundamental_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Pell.IsFundamental (fundamentalPellSolution hd hns) :=
  Classical.choose_spec (Pell.IsFundamental.exists_of_not_isSquare hd hns)

/-- The `x`-coordinate of the fundamental Pell solution strictly exceeds `1`. -/
theorem one_lt_x_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    1 < (fundamentalPellSolution hd hns).x :=
  (isFundamental_fundamentalPellSolution hd hns).1

/-- The `y`-coordinate of the fundamental Pell solution is strictly positive. -/
theorem y_pos_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    0 < (fundamentalPellSolution hd hns).y :=
  (isFundamental_fundamentalPellSolution hd hns).2.1

/-- The real value `x₁ + y₁ √d` of the fundamental Pell solution strictly exceeds `1`. -/
theorem one_lt_pellRealVal_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    1 < pellRealVal d (fundamentalPellSolution hd hns) := by
  rw [pellRealVal_def]
  have hx : (1 : ℝ) < ((fundamentalPellSolution hd hns).x : ℝ) := by
    exact_mod_cast one_lt_x_fundamentalPellSolution hd hns
  have hy : (0 : ℝ) < ((fundamentalPellSolution hd hns).y : ℝ) :=
    Int.cast_pos.mpr (y_pos_fundamentalPellSolution hd hns)
  have hs : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Int.cast_pos.mpr hd)
  nlinarith

/-- Any fundamental solution of Pell's equation equals `fundamentalPellSolution hd hns`. -/
theorem fundamentalPellSolution_eq_of_isFundamental {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    {u : PellSolutionGroup d} (hu : Pell.IsFundamental u) :
    u = fundamentalPellSolution hd hns :=
  hu.subsingleton (isFundamental_fundamentalPellSolution hd hns)

/-- Minimality of the `x`-coordinate of the fundamental Pell solution. -/
theorem fundamentalPellSolution_minimal_x {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    {u : PellSolutionGroup d} (hux : 1 < u.x) :
    (fundamentalPellSolution hd hns).x ≤ u.x :=
  (isFundamental_fundamentalPellSolution hd hns).x_le_x hux

/-- Minimality of the `y`-coordinate of the fundamental Pell solution. -/
theorem fundamentalPellSolution_minimal_y {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    {u : PellSolutionGroup d} (hux : 1 < u.x) (huy : 0 < u.y) :
    (fundamentalPellSolution hd hns).y ≤ u.y :=
  (isFundamental_fundamentalPellSolution hd hns).y_le_y hux huy

/-- Minimality of the real value `x + y √d` of the fundamental Pell solution among all
positive Pell solutions. -/
theorem fundamentalPellSolution_minimal_real {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    {u : PellSolutionGroup d} (hux : 0 < u.x) (huy : 0 < u.y) :
    pellRealVal d (fundamentalPellSolution hd hns) ≤ pellRealVal d u := by
  have hux1 : 1 < u.x := by
    have hsq : 1 < u.x ^ 2 := by nlinarith [u.prop_x]
    nlinarith
  have hx : ((fundamentalPellSolution hd hns).x : ℝ) ≤ (u.x : ℝ) :=
    Int.cast_le.mpr (fundamentalPellSolution_minimal_x hd hns hux1)
  have hy : ((fundamentalPellSolution hd hns).y : ℝ) ≤ (u.y : ℝ) :=
    Int.cast_le.mpr (fundamentalPellSolution_minimal_y hd hns hux1 huy)
  have hs : (0 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  rw [pellRealVal_def, pellRealVal_def]
  nlinarith

/-- Every strictly positive Pell solution is uniquely a positive natural power `ε₁ ^ k` (`k ≥ 1`)
of the fundamental solution. -/
theorem pell_allPositive_eq_pow_fundamental {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (u : PellSolutionGroup d) (hux : 0 < u.x) (huy : 0 < u.y) :
    ∃! k : ℕ, 1 ≤ k ∧ u = fundamentalPellSolution hd hns ^ k := by
  have hfund := isFundamental_fundamentalPellSolution hd hns
  obtain ⟨k, rfl⟩ := hfund.eq_pow_of_nonneg hux huy.le
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk; simp at huy
  refine ⟨k, ⟨hk1, rfl⟩, fun j ⟨_, hj⟩ ↦ ?_⟩
  have hz : (fundamentalPellSolution hd hns ^ (j : ℤ)).y =
      (fundamentalPellSolution hd hns ^ (k : ℤ)).y := by
    simp only [zpow_natCast, ← hj]
  exact Int.ofNat.inj (hfund.y_strictMono.injective hz)

/-- Every nonnegative Pell solution (`u.x > 0`, `u.y ≥ 0`) is uniquely a natural power `ε₁ ^ k`
of the fundamental solution. -/
theorem pell_allNonneg_eq_pow_fundamental {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (u : PellSolutionGroup d) (hux : 0 < u.x) (huy : 0 ≤ u.y) :
    ∃! k : ℕ, u = fundamentalPellSolution hd hns ^ k := by
  have hfund := isFundamental_fundamentalPellSolution hd hns
  obtain ⟨k, rfl⟩ := hfund.eq_pow_of_nonneg hux huy
  refine ⟨k, rfl, fun j hj ↦ ?_⟩
  have hz : (fundamentalPellSolution hd hns ^ (j : ℤ)).y =
      (fundamentalPellSolution hd hns ^ (k : ℤ)).y := by
    simp only [zpow_natCast, ← hj]
  exact Int.ofNat.inj (hfund.y_strictMono.injective hz)

/-- Every integer Pell solution is uniquely of the form `±ε₁ ^ n` for a sign `Bool` and
exponent `n : ℤ`. -/
theorem pell_allSolutions_eq_pm_zpow_fundamental {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (u : PellSolutionGroup d) :
    ∃! p : Bool × ℤ,
      u = (if p.1 then 1 else -1) * fundamentalPellSolution hd hns ^ p.2 := by
  have hfund := isFundamental_fundamentalPellSolution hd hns
  obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow u
  · refine ⟨(true, n), by simp [hn], ?_⟩
    rintro ⟨b, m⟩ hbm
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hbm
      exact False.elim (hfund.zpow_ne_neg_zpow (hn.symm.trans hbm))
    · simp only [↓reduceIte, one_mul] at hbm
      refine Prod.ext rfl (hfund.y_strictMono.injective ?_)
      dsimp only
      rw [← hbm, hn]
  · refine ⟨(false, n), by simp [hn], ?_⟩
    rintro ⟨b, m⟩ hbm
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hbm
      refine Prod.ext rfl (hfund.y_strictMono.injective ?_)
      dsimp only
      rw [neg_inj.mp (hbm.symm.trans hn)]
    · simp only [↓reduceIte, one_mul] at hbm
      exact False.elim (hfund.zpow_ne_neg_zpow (hbm.symm.trans hn))

/-- The real value of any positive Pell solution is uniquely a positive natural power of the real
value of the fundamental solution. -/
theorem pell_realVal_eq_pow_fundamental {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    {u : PellSolutionGroup d} (hux : 0 < u.x) (huy : 0 < u.y) :
    ∃! k : ℕ, 1 ≤ k ∧ pellRealVal d u = pellRealVal d (fundamentalPellSolution hd hns) ^ k := by
  obtain ⟨k, ⟨hk1, rfl⟩, _⟩ := pell_allPositive_eq_pow_fundamental hd hns u hux huy
  refine ⟨k, ⟨hk1, pellRealVal_pow hd.le _ k⟩, fun j ⟨_, hj⟩ ↦ ?_⟩
  have hgt := one_lt_pellRealVal_fundamentalPellSolution hd hns
  exact (pow_right_strictMono₀ hgt).injective (hj.symm.trans (pellRealVal_pow hd.le _ k))

/-- The `y`-coordinates of the natural powers of the fundamental Pell solution are strictly
increasing. -/
theorem pell_y_strictMono_pow {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    StrictMono fun k : ℕ ↦ (fundamentalPellSolution hd hns ^ k).y := by
  intro a b hab
  simpa only [zpow_natCast] using
    (isFundamental_fundamentalPellSolution hd hns).y_strictMono (Int.ofNat_lt.mpr hab)

/-- The `x`-coordinates of the natural powers of the fundamental Pell solution are strictly
increasing. -/
theorem pell_x_strictMono_pow {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    StrictMono fun k : ℕ ↦ (fundamentalPellSolution hd hns ^ k).x := by
  intro a b hab
  have hfund := isFundamental_fundamentalPellSolution hd hns
  have hya_nn : 0 ≤ (fundamentalPellSolution hd hns ^ a).y := by
    simpa using (pell_y_strictMono_pow hd hns).monotone (Nat.zero_le a)
  have hy_lt := pell_y_strictMono_pow hd hns hab
  have hy_sq : (fundamentalPellSolution hd hns ^ a).y ^ 2 <
      (fundamentalPellSolution hd hns ^ b).y ^ 2 := by nlinarith
  have hxa_pos := Pell.Solution₁.x_pow_pos hfund.x_pos a
  have hxb_pos := Pell.Solution₁.x_pow_pos hfund.x_pos b
  have hpa := (fundamentalPellSolution hd hns ^ a).prop_x
  have hpb := (fundamentalPellSolution hd hns ^ b).prop_x
  have hsq : (fundamentalPellSolution hd hns ^ a).x ^ 2 <
      (fundamentalPellSolution hd hns ^ b).x ^ 2 := by nlinarith
  nlinarith

/-! ### Private Helpers for `√d` Irrationality, Legendre Bounds, and Continued-Fraction Shifts -/

private lemma two_le_of_pos_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) : 2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by omega
  subst hd1
  exact hns ⟨1, by norm_num⟩

private lemma irrational_sqrt_intCast {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Irrational (Real.sqrt (d : ℝ)) := by
  have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hns_nat : ¬IsSquare d.toNat := by
    rintro ⟨r, hr⟩
    exact hns ⟨(r : ℤ), by exact_mod_cast (hd_eq.symm.trans (by exact_mod_cast hr))⟩
  rw [show (d : ℝ) = (d.toNat : ℝ) by exact_mod_cast hd_eq.symm]
  exact irrational_sqrt_natCast_iff.mpr hns_nat

private lemma signedPell_isCoprime {d x y : ℤ}
    (hsol : x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) : IsCoprime x y := by
  rcases hsol with h | h
  · exact ⟨x, -d * y, by linear_combination h⟩
  · exact ⟨-x, d * y, by linear_combination -h⟩

private lemma signedPell_abs_sqrt_sub_lt {d x y : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (hx : 0 < x) (hy : 0 < y)
    (hsol : x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) :
    |Real.sqrt (d : ℝ) - (x : ℝ) / (y : ℝ)| < 1 / (2 * (y : ℝ) ^ 2) := by
  have hd2 : 2 ≤ d := two_le_of_pos_not_isSquare hd hns
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (d : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hyR : (0 : ℝ) < (y : ℝ) := Int.cast_pos.mpr hy
  have hxR : (0 : ℝ) < (x : ℝ) := Int.cast_pos.mpr hx
  have hylex : y ≤ x := by
    have hsq : y ^ 2 ≤ x ^ 2 := by rcases hsol with h | h <;> nlinarith
    nlinarith
  have hylexR : (y : ℝ) ≤ (x : ℝ) := Int.cast_le.mpr hylex
  have hden_gt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < (y : ℝ) * ((x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ)) := by positivity
  have hsq_d : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  have hdiff_id : Real.sqrt (d : ℝ) - (x : ℝ) / (y : ℝ) =
      ((d : ℝ) * (y : ℝ) ^ 2 - (x : ℝ) ^ 2) /
        ((y : ℝ) * ((x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ))) := by
    field_simp [hyR.ne', hden_pos.ne']
    linear_combination (y : ℝ) ^ 2 * hsq_d
  have hnum_abs : |(d : ℝ) * (y : ℝ) ^ 2 - (x : ℝ) ^ 2| = 1 := by
    rcases hsol with h | h
    · have hR : (d : ℝ) * (y : ℝ) ^ 2 - (x : ℝ) ^ 2 = -1 := by
        have : (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 = 1 := by exact_mod_cast h
        linarith
      rw [hR]; norm_num
    · have hR : (d : ℝ) * (y : ℝ) ^ 2 - (x : ℝ) ^ 2 = 1 := by
        have : (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 = -1 := by exact_mod_cast h
        linarith
      rw [hR]; norm_num
  rw [hdiff_id, abs_div, hnum_abs, abs_of_pos hden_pos, one_div_lt_one_div hden_pos (by positivity)]
  nlinarith

/-! ### Section 4: Legendre Realization via Continued-Fraction Convergents of `√d` -/

/-- Every positive integer solution `(x, y)` of Pell's equation `x ^ 2 - d * y ^ 2 = 1`
for non-square `d > 0` appears as a convergent of the regular continued fraction of `√d`. -/
theorem pell_positive_isConvergent_of_sqrt {d x y : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (hx : 0 < x) (hy : 0 < y) (hsol : x ^ 2 - d * y ^ 2 = 1) :
    ∃ n : ℕ,
      (GenContFract.of (Real.sqrt d)).nums n = x ∧
      (GenContFract.of (Real.sqrt d)).dens n = y ∧
      (Real.sqrt d).convergent n = (x : ℚ) / y := by
  have hirr := irrational_sqrt_intCast hd hns
  obtain ⟨n, hnum, hden⟩ :=
    PaperLib.NumberTheory.ContinuedFractionPell.legendre_coprime_nums_dens_eq hy
      (signedPell_isCoprime (Or.inl hsol)) (signedPell_abs_sqrt_sub_lt hd hns hx hy (Or.inl hsol))
  refine ⟨n, hnum, hden, ?_⟩
  have hcn : PaperLib.Dynamics.convNum (Real.sqrt d) n = x := by
    have h1 := PaperLib.Dynamics.genContFract_of_nums_eq_convNum hirr n
    rw [hnum] at h1; exact_mod_cast h1.symm
  have hcd : (Dynamics.convDen (Real.sqrt d) n : ℤ) = y := by
    have h1 := Dynamics.genContFract_of_dens_eq_convDen hirr n
    rw [hden] at h1; exact_mod_cast h1.symm
  have hqnum : ((Real.sqrt d).convergent n).num = x := by
    rw [← PaperLib.Dynamics.convNum_eq_num_convergent hirr n, hcn]
  have hqden : (((Real.sqrt d).convergent n).den : ℤ) = y := by
    rw [Dynamics.den_convergent_eq_convDen hirr n, hcd]
  rw [← Rat.num_div_den ((Real.sqrt d).convergent n), hqnum]
  congr 1; exact_mod_cast hqden

/-! ### Section 5: Periodic Continued Fraction of `√d` & Negative Pell Odd-Period Criterion -/

private lemma isQuadraticIrrational_sqrt {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Real.IsQuadraticIrrational (Real.sqrt (d : ℝ)) := by
  refine ⟨irrational_sqrt_intCast hd hns, 1, 0, -d, one_ne_zero, ?_⟩
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  push_cast; linarith

private lemma one_le_floor_sqrt {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    (1 : ℤ) ≤ ⌊Real.sqrt (d : ℝ)⌋ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast two_le_of_pos_not_isSquare hd hns
  have hgt : (1 : ℝ) < Real.sqrt (d : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  exact Int.le_floor.mpr (by exact_mod_cast hgt.le)

/-- For every non-square positive integer `d`, the shifted quadratic irrational `√d + ⌊√d⌋` has
a purely periodic regular continued fraction. -/
theorem isPurelyPeriodic_sqrt_add_floor {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Real.IsPurelyPeriodic (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) := by
  have hqs := isQuadraticIrrational_sqrt hd hns
  have hqw := hqs.add_intCast ⌊Real.sqrt d⌋
  rw [Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo hqw]
  have hconj_s : hqs.conj = -Real.sqrt d := by
    have heq : ((1 : ℤ) : ℝ) * Real.sqrt d ^ 2 + ((0 : ℤ) : ℝ) * Real.sqrt d +
        ((-d : ℤ) : ℝ) = 0 := by
      have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
      push_cast; linarith
    simpa using hqs.conj_eq_neg_div_sub one_ne_zero heq
  have hconj_w : hqw.conj = -Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ) := by
    rw [hqs.conj_add_intCast ⌊Real.sqrt d⌋, hconj_s]
  have hfl : (1 : ℝ) ≤ (⌊Real.sqrt d⌋ : ℝ) := by exact_mod_cast one_le_floor_sqrt hd hns
  have hgt1 : (1 : ℝ) < Real.sqrt d := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast two_le_of_pos_not_isSquare hd hns
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hfr_pos : 0 < Int.fract (Real.sqrt d) := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hmem : Real.sqrt d = (⌊Real.sqrt d⌋ : ℝ) := by linarith [Int.fract_add_floor (Real.sqrt d)]
    exact irrational_sqrt_intCast hd hns ⟨⌊Real.sqrt d⌋, by simpa using hmem.symm⟩
  have hfr_lt : Int.fract (Real.sqrt d) < 1 := Int.fract_lt_one _
  have hfr_eq : hqw.conj = -Int.fract (Real.sqrt d) := by rw [hconj_w, Int.fract]; ring
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The primitive period of the regular continued fraction of `√d` (defined as the primitive
period of the purely periodic continued fraction of `√d + ⌊√d⌋` when `0 < d ∧ ¬IsSquare d`,
and `0` otherwise). -/
noncomputable def sqrtCFPeriod (d : ℤ) : ℕ :=
  @dite ℕ (0 < d ∧ ¬IsSquare d) (Classical.dec _)
    (fun h ↦ (isPurelyPeriodic_sqrt_add_floor h.1 h.2).minPeriod) (fun _ ↦ 0)

/-- Definitional unfolding of `sqrtCFPeriod`. -/
theorem sqrtCFPeriod_def (d : ℤ) :
    sqrtCFPeriod d =
      @dite ℕ (0 < d ∧ ¬IsSquare d) (Classical.dec _)
        (fun h ↦ (isPurelyPeriodic_sqrt_add_floor h.1 h.2).minPeriod) (fun _ ↦ 0) := by
  rfl

/-- For non-square `d > 0`, the continued-fraction period of `√d` is at least `1`. -/
theorem sqrtCFPeriod_pos {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    1 ≤ sqrtCFPeriod d := by
  rw [sqrtCFPeriod_def, dite_eq_left_of_eq_true (eq_true ⟨hd, hns⟩)]
  exact (isPurelyPeriodic_sqrt_add_floor hd hns).minPeriod_pos

/-- `√d + ⌊√d⌋` is purely periodic with period `sqrtCFPeriod d`. -/
theorem isPurelyPeriodicWith_sqrt_add_floor {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Real.IsPurelyPeriodicWith (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) := by
  rw [sqrtCFPeriod_def, dite_eq_left_of_eq_true (eq_true ⟨hd, hns⟩)]
  exact (isPurelyPeriodic_sqrt_add_floor hd hns).isPurelyPeriodicWith_minPeriod

/-- `sqrtCFPeriod d` is the primitive period of `√d + ⌊√d⌋`. -/
theorem isPrimitivePeriod_sqrt_add_floor {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Real.IsPrimitivePeriod (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) := by
  rw [sqrtCFPeriod_def, dite_eq_left_of_eq_true (eq_true ⟨hd, hns⟩)]
  exact (isPurelyPeriodic_sqrt_add_floor hd hns).isPrimitivePeriod_minPeriod

private lemma cfIter_add_intCast_succ (α : ℝ) (m : ℤ) (k : ℕ) :
    Dynamics.cfIter (α + (m : ℝ)) (k + 1) = Dynamics.cfIter α (k + 1) := by
  rw [Dynamics.cfIter_succ_eq_cfIter_inv_fract, Dynamics.cfIter_succ_eq_cfIter_inv_fract,
    Int.fract_add_intCast]

private lemma cfPartQuot_add_intCast_succ (α : ℝ) (m : ℤ) (k : ℕ) :
    Dynamics.cfPartQuot (α + (m : ℝ)) (k + 1) = Dynamics.cfPartQuot α (k + 1) := by
  rw [Dynamics.cfPartQuot_def, Dynamics.cfPartQuot_def, cfIter_add_intCast_succ]

private lemma cfPartQuotNat_add_intCast_succ (α : ℝ) (m : ℤ) (k : ℕ) :
    Dynamics.cfPartQuotNat (α + (m : ℝ)) (k + 1) = Dynamics.cfPartQuotNat α (k + 1) := by
  rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuotNat_def, cfPartQuot_add_intCast_succ]

private lemma convDen_add_intCast (α : ℝ) (m : ℤ) (k : ℕ) :
    Dynamics.convDen (α + (m : ℝ)) k = Dynamics.convDen α k := by
  rw [Dynamics.convDen_def, Dynamics.convDen_def]
  exact GenContFract.cfDen_congr fun j _ ↦ cfPartQuotNat_add_intCast_succ α m j

private lemma convDenPred_add_intCast (α : ℝ) (m : ℤ) (k : ℕ) :
    Dynamics.convDenPred (α + (m : ℝ)) k = Dynamics.convDenPred α k := by
  cases k with
  | zero => rfl
  | succ k => simp [Dynamics.convDenPred_succ, convDen_add_intCast]

private lemma convNum_add_intCast {α : ℝ} (hα : Irrational α) (m : ℤ) :
    ∀ k : ℕ, PaperLib.Dynamics.convNum (α + (m : ℝ)) k =
      PaperLib.Dynamics.convNum α k + m * (Dynamics.convDen α k : ℤ)
  | 0 => by
    simp [PaperLib.Dynamics.convNum_zero, Dynamics.cfPartQuot_zero, Dynamics.convDen_zero,
      Int.floor_add_intCast]
  | 1 => by
    have h1 := Dynamics.one_le_cfPartQuot_succ hα 0
    have hnat : (Dynamics.cfPartQuotNat α 1 : ℤ) = Dynamics.cfPartQuot α 1 := by
      rw [Dynamics.cfPartQuotNat_def]; exact Int.toNat_of_nonneg (le_trans zero_le_one h1)
    simp only [PaperLib.Dynamics.convNum_one, Dynamics.cfPartQuot_zero, Int.floor_add_intCast,
      cfPartQuot_add_intCast_succ, Dynamics.convDen_one, hnat]
    ring
  | k + 2 => by
    have h1 := Dynamics.one_le_cfPartQuot_succ hα (k + 1)
    have hnat : (Dynamics.cfPartQuotNat α (k + 2) : ℤ) = Dynamics.cfPartQuot α (k + 2) := by
      rw [Dynamics.cfPartQuotNat_def]; exact Int.toNat_of_nonneg (le_trans zero_le_one h1)
    rw [PaperLib.Dynamics.convNum_add_two, PaperLib.Dynamics.convNum_add_two,
      Dynamics.convDen_add_two, cfPartQuot_add_intCast_succ,
      convNum_add_intCast hα m (k + 1), convNum_add_intCast hα m k]
    push_cast; rw [hnat]; ring

private lemma convNumPred_add_intCast {α : ℝ} (hα : Irrational α) (m : ℤ) (k : ℕ) :
    PaperLib.Dynamics.convNumPred (α + (m : ℝ)) k =
      PaperLib.Dynamics.convNumPred α k + m * (Dynamics.convDenPred α k : ℤ) := by
  cases k with
  | zero => simp [PaperLib.Dynamics.convNumPred_zero, Dynamics.convDenPred_zero]
  | succ k =>
    simp [PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ, convNum_add_intCast hα]

private lemma isPurelyPeriodicWith_cfIter_of_isPurelyPeriodicWith {α : ℝ} {N : ℕ}
    (h : Real.IsPurelyPeriodicWith α N) (k : ℕ) :
    Real.IsPurelyPeriodicWith (Dynamics.cfIter α k) N := by
  rw [Real.isPurelyPeriodicWith_def]
  refine ⟨Dynamics.irrational_cfIter h.irrational k, h.period_pos, fun n ↦ ?_⟩
  rw [← Dynamics.cfPartQuot_add, ← Dynamics.cfPartQuot_add, ← add_assoc, h.period_eq]

private lemma isPurelyPeriodicWith_mul {α : ℝ} {N k : ℕ} (h : Real.IsPurelyPeriodicWith α N)
    (hk : 1 ≤ k) : Real.IsPurelyPeriodicWith α (k * N) := by
  rw [Real.isPurelyPeriodicWith_def]
  refine ⟨h.irrational, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
    (by have := h.period_pos; omega)), fun n ↦ h.add_mul k n⟩

/-- The first complete quotient `cfIter (√d) 1` is purely periodic with period `sqrtCFPeriod d`. -/
theorem isPurelyPeriodicWith_cfIter_sqrt_one {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Real.IsPurelyPeriodicWith (Dynamics.cfIter (Real.sqrt d) 1) (sqrtCFPeriod d) := by
  have h1 := isPurelyPeriodicWith_cfIter_of_isPurelyPeriodicWith
    (isPurelyPeriodicWith_sqrt_add_floor hd hns) 1
  rwa [cfIter_add_intCast_succ] at h1

/-- `sqrtCFPeriod d` is the primitive period of the first complete quotient `cfIter (√d) 1`. -/
theorem isPrimitivePeriod_cfIter_sqrt_one {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Real.IsPrimitivePeriod (Dynamics.cfIter (Real.sqrt d) 1) (sqrtCFPeriod d) := by
  rw [Real.isPrimitivePeriod_def]
  refine ⟨isPurelyPeriodicWith_cfIter_sqrt_one hd hns, fun M hM ↦ ?_⟩
  have hprim := (Real.isPrimitivePeriod_def _ _).mp (isPrimitivePeriod_sqrt_add_floor hd hns)
  apply hprim.2 M
  set ω : ℝ := Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)
  have hω_per := isPurelyPeriodicWith_sqrt_add_floor hd hns
  rw [Real.isPurelyPeriodicWith_iff_cfIter_eq hω_per.irrational hM.period_pos]
  have hiter_eq : Dynamics.cfIter ω (M + 1) = Dynamics.cfIter ω 1 := by
    have h1 := hM.cfIter_eq_self
    rw [← cfIter_add_intCast_succ (Real.sqrt d) ⌊Real.sqrt d⌋ 0,
      ← Dynamics.cfIter_add, add_comm 1 M] at h1
    exact h1
  have hfr_eq : Int.fract (Dynamics.cfIter ω M) = Int.fract ω :=
    inv_injective (by simpa [Dynamics.cfIter_succ, Dynamics.cfIter_zero] using hiter_eq)
  set m : ℤ := ⌊Dynamics.cfIter ω M⌋ - ⌊ω⌋
  have hshift : Dynamics.cfIter ω M = ω + (m : ℝ) := by
    push_cast [m]; linarith [Int.fract_add_floor (Dynamics.cfIter ω M), Int.fract_add_floor ω]
  have hω_q := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨sqrtCFPeriod d, hω_per⟩
  have hγ_per : Real.IsPurelyPeriodic (Dynamics.cfIter ω M) :=
    ⟨sqrtCFPeriod d, isPurelyPeriodicWith_cfIter_of_isPurelyPeriodicWith hω_per M⟩
  have hγ_q := hω_q.cfIter M
  have hω_red := Real.IsPurelyPeriodic.conj_mem_Ioo ⟨sqrtCFPeriod d, hω_per⟩ hω_q
  have hγ_red := hγ_per.conj_mem_Ioo hγ_q
  have hconj_eq : hγ_q.conj = hω_q.conj + (m : ℝ) := by
    rw [Real.IsQuadraticIrrational.conj_eq_of_eq hγ_q (hω_q.add_intCast m) hshift,
      hω_q.conj_add_intCast m]
  have hm0 : m = 0 := by
    have hlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith)
    have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < (1 : ℝ) by linarith)
    omega
  rw [hshift, hm0, Int.cast_zero, add_zero]

private lemma int_add_int_mul_sqrt_eq_zero {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) {A B : ℤ}
    (h : (A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ) = 0) : A = 0 ∧ B = 0 := by
  have hB : B = 0 := by
    by_contra hB0
    have hBR : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB0
    have hrat : Real.sqrt (d : ℝ) = (((-A : ℚ) / (B : ℚ) : ℚ) : ℝ) := by
      push_cast; field_simp [hBR]; linarith
    exact irrational_sqrt_intCast hd hns ⟨(-A : ℚ) / (B : ℚ), hrat.symm⟩
  subst hB
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

/-- **Convergent norm identity at period multiples**: for every `k ≥ 1`, the `(k * L - 1)`-th
convergent of `√d` satisfies `p_{k L - 1} ^ 2 - d * q_{k L - 1} ^ 2 = (-1) ^ (k * L)`. -/
theorem convergent_sqrt_sq_sub_eq_neg_one_pow {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.Dynamics.convNum (Real.sqrt d) (k * sqrtCFPeriod d - 1) ^ 2 -
        d * (Dynamics.convDen (Real.sqrt d) (k * sqrtCFPeriod d - 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (k * sqrtCFPeriod d) := by
  set α : ℝ := Real.sqrt d
  set a₀ : ℤ := ⌊α⌋
  set ω : ℝ := α + (a₀ : ℝ)
  set N : ℕ := k * sqrtCFPeriod d
  have hirr : Irrational α := irrational_sqrt_intCast hd hns
  have hL : 1 ≤ sqrtCFPeriod d := sqrtCFPeriod_pos hd hns
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hquad :=
    (isPurelyPeriodicWith_mul (isPurelyPeriodicWith_sqrt_add_floor hd hns) hk).quad_eq_zero
  set p : ℤ := PaperLib.Dynamics.convNum α (N - 1)
  set q : ℤ := (Dynamics.convDen α (N - 1) : ℤ)
  set p' : ℤ := PaperLib.Dynamics.convNumPred α (N - 1)
  set q' : ℤ := (Dynamics.convDenPred α (N - 1) : ℤ)
  have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  have hqω : (Dynamics.convDenPred ω N : ℝ) = (q : ℝ) := by
    rw [← hN_eq, Dynamics.convDenPred_succ, convDen_add_intCast]; rfl
  have hq'ω : (Dynamics.convDenPred ω (N - 1) : ℤ) = q' := by rw [convDenPred_add_intCast]
  have hpω : PaperLib.Dynamics.convNumPred ω N = p + a₀ * q := by
    rw [← hN_eq, PaperLib.Dynamics.convNumPred_succ, convNum_add_intCast hirr]
  have hp'ω : PaperLib.Dynamics.convNumPred ω (N - 1) = p' + a₀ * q' := by
    rw [convNumPred_add_intCast hirr]
  rw [hqω, hq'ω, hpω, hp'ω] at hquad
  push_cast [ω] at hquad
  have hsq : α ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hlin : ((d * q - a₀ * p - p' : ℤ) : ℝ) + ((q' - p + a₀ * q : ℤ) : ℝ) * α = 0 := by
    push_cast; linear_combination hquad - (q : ℝ) * hsq
  obtain ⟨hA, hB⟩ := int_add_int_mul_sqrt_eq_zero hd hns hlin
  have hcass : p' * q - q' * p = (-1 : ℤ) ^ (N - 1) :=
    PaperLib.Dynamics.convNumPred_mul_convDen_sub hirr (N - 1)
  have hneg : -(p ^ 2 - d * q ^ 2) = (-1 : ℤ) ^ (N - 1) := by
    linear_combination hcass + q * hA + p * hB
  have hpow : (-1 : ℤ) ^ N = -((-1 : ℤ) ^ (N - 1)) := by
    conv_lhs => rw [← hN_eq]
    rw [pow_succ]; ring
  linarith

/-- **Exact characterization of positive signed Pell solutions**: for non-square `d > 0` and
positive integers `x, y`, `x ^ 2 - d * y ^ 2 = ±1` if and only if `(x, y)` is the
`(k * L - 1)`-th convergent of `√d` for some `k ≥ 1`. -/
theorem signedPell_pos_iff_convergent_period_multiple {d x y : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (hx : 0 < x) (hy : 0 < y) :
    (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) ↔
      ∃ k : ℕ, 1 ≤ k ∧
        x = PaperLib.Dynamics.convNum (Real.sqrt d) (k * sqrtCFPeriod d - 1) ∧
        y = (Dynamics.convDen (Real.sqrt d) (k * sqrtCFPeriod d - 1) : ℤ) := by
  constructor
  · intro hsol
    set α : ℝ := Real.sqrt d
    set a₀ : ℤ := ⌊α⌋
    set ω : ℝ := α + (a₀ : ℝ)
    have hirr : Irrational α := irrational_sqrt_intCast hd hns
    obtain ⟨m, hnum, hden⟩ :=
      PaperLib.NumberTheory.ContinuedFractionPell.legendre_coprime_nums_dens_eq hy
        (signedPell_isCoprime hsol) (signedPell_abs_sqrt_sub_lt hd hns hx hy hsol)
    have hx_eq : PaperLib.Dynamics.convNum α m = x := by
      have h1 := PaperLib.Dynamics.genContFract_of_nums_eq_convNum hirr m
      rw [hnum] at h1; exact_mod_cast h1.symm
    have hy_eq : (Dynamics.convDen α m : ℤ) = y := by
      have h1 := Dynamics.genContFract_of_dens_eq_convDen hirr m
      rw [hden] at h1; exact_mod_cast h1.symm
    set ξ : ℝ := Dynamics.cfIter α (m + 1)
    set p' : ℤ := PaperLib.Dynamics.convNumPred α m
    set q' : ℤ := (Dynamics.convDenPred α m : ℤ)
    have hmob := Dynamics.self_eq_mobius_cfIter hirr m
    have hξ1 : 1 < ξ := Dynamics.one_lt_cfIter_succ hirr m
    have hden_pos : 0 < ξ * (Dynamics.convDen α m : ℝ) + (Dynamics.convDenPred α m : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (Dynamics.convDen α m : ℝ) := by
        exact_mod_cast Dynamics.one_le_convDen hirr m
      have hq'0 : (0 : ℝ) ≤ (Dynamics.convDenPred α m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcross : α * (ξ * (y : ℝ) + (q' : ℝ)) = ξ * (x : ℝ) + (p' : ℝ) := by
      have h1 : α * (ξ * (Dynamics.convDen α m : ℝ) + (Dynamics.convDenPred α m : ℝ)) =
          ξ * (PaperLib.Dynamics.convNum α m : ℝ) +
            (PaperLib.Dynamics.convNumPred α m : ℝ) := by
        have hm := congrArg
          (· * (ξ * (Dynamics.convDen α m : ℝ) + (Dynamics.convDenPred α m : ℝ))) hmob
        rwa [div_mul_cancel₀ _ hden_pos.ne'] at hm
      have hyR : (Dynamics.convDen α m : ℝ) = (y : ℝ) := by exact_mod_cast hy_eq
      have hxR : (PaperLib.Dynamics.convNum α m : ℝ) = (x : ℝ) := by exact_mod_cast hx_eq
      have hq'R : (Dynamics.convDenPred α m : ℝ) = (q' : ℝ) := by simp [q']
      rwa [hyR, hxR, hq'R] at h1
    have hcass : p' * y - q' * x = (-1 : ℤ) ^ m := by
      simpa only [hx_eq, hy_eq, p', q'] using
        PaperLib.Dynamics.convNumPred_mul_convDen_sub hirr m
    set ε : ℤ := x ^ 2 - d * y ^ 2
    have hε_sq : ε ^ 2 = 1 := by rcases hsol with h | h <;> simp [ε, h]
    set c : ℤ := -ε * (p' * x - d * q' * y)
    set s : ℤ := -ε * (-1 : ℤ) ^ m
    have hs_sq : s ^ 2 = 1 := by
      have h1 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc s ^ 2 = ε ^ 2 * ((-1 : ℤ) ^ m) ^ 2 := by ring
        _ = 1 := by rw [hε_sq, h1, mul_one]
    have hsq_α : α ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    have hξ_eq : ξ = (c : ℝ) + (s : ℝ) * α := by
      have hmul : -((ε : ℝ) * ξ) =
          ((p' * x - d * q' * y : ℤ) : ℝ) + ((p' * y - q' * x : ℤ) : ℝ) * α := by
        push_cast [ε]
        linear_combination ((y : ℝ) * α + (x : ℝ)) * hcross -
          (ξ * (y : ℝ) ^ 2 + (q' : ℝ) * (y : ℝ)) * hsq_α
      rw [hcass] at hmul
      push_cast at hmul
      have hεR : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε_sq
      push_cast [c, s]
      linear_combination -(ε : ℝ) * hmul - ξ * hεR
    have hω_per := isPurelyPeriodicWith_sqrt_add_floor hd hns
    have hξ_iter : ξ = Dynamics.cfIter ω (m + 1) := (cfIter_add_intCast_succ α a₀ m).symm
    have hξ_per : Real.IsPurelyPeriodic ξ := by
      rw [hξ_iter]
      exact ⟨sqrtCFPeriod d, isPurelyPeriodicWith_cfIter_of_isPurelyPeriodicWith hω_per (m + 1)⟩
    have hξ_q := hξ_per.isQuadraticIrrational
    have hξ_red := hξ_per.conj_mem_Ioo hξ_q
    have hξ_quad : ((1 : ℤ) : ℝ) * ξ ^ 2 + ((-2 * c : ℤ) : ℝ) * ξ +
        ((c ^ 2 - d : ℤ) : ℝ) = 0 := by
      have hsR : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs_sq
      push_cast; rw [hξ_eq]; linear_combination (s : ℝ) ^ 2 * hsq_α + (d : ℝ) * hsR
    have hξ_conj : hξ_q.conj = (c : ℝ) - (s : ℝ) * α := by
      have hc := hξ_q.conj_eq_neg_div_sub one_ne_zero hξ_quad
      push_cast at hc; linarith [hc, hξ_eq]
    have hs1 : s = 1 := by
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (Int.cast_pos.mpr hd)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by nlinarith [hξ_red.1, hξ_red.2.2]
      have hsZ : 0 < s := by exact_mod_cast hs_pos
      nlinarith
    rw [hs1, Int.cast_one, one_mul] at hξ_eq hξ_conj
    have hc_eq : c = a₀ := by
      symm; rw [Int.floor_eq_iff]
      exact ⟨by linarith [hξ_red.2.2], by linarith [hξ_red.2.1]⟩
    have hm_per : Real.IsPurelyPeriodicWith ω (m + 1) :=
      (Real.isPurelyPeriodicWith_iff_cfIter_eq hω_per.irrational (Nat.succ_pos m)).mpr
        (by rw [← hξ_iter, hξ_eq, hc_eq]; ring)
    obtain ⟨k, hk_eq⟩ :=
      (isPrimitivePeriod_sqrt_add_floor hd hns).dvd_of_isPurelyPeriodicWith hm_per
    have hk1 : 1 ≤ k := by
      by_contra hk0; have : k = 0 := by omega
      subst this; simp at hk_eq
    have hm_eq : m = k * sqrtCFPeriod d - 1 := by rw [mul_comm] at hk_eq; omega
    exact ⟨k, hk1, by rw [← hm_eq, hx_eq], by rw [← hm_eq, hy_eq]⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    have h := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns hk
    rcases Nat.even_or_odd (k * sqrtCFPeriod d) with he | ho
    · left; rw [h, he.neg_one_pow]
    · right; rw [h, ho.neg_one_pow]

private lemma convNum_sqrt_pos {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    ∀ n : ℕ, 0 < PaperLib.Dynamics.convNum (Real.sqrt d) n := by
  have hirr := irrational_sqrt_intCast hd hns
  have ha0 : 1 ≤ Dynamics.cfPartQuot (Real.sqrt d) 0 := by
    simpa [Dynamics.cfPartQuot_zero] using one_le_floor_sqrt hd hns
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [PaperLib.Dynamics.convNum_zero]; omega
    | 1 =>
      rw [PaperLib.Dynamics.convNum_one]; have := Dynamics.one_le_cfPartQuot_succ hirr 0; nlinarith
    | k + 2 =>
      rw [PaperLib.Dynamics.convNum_add_two]
      have := Dynamics.one_le_cfPartQuot_succ hirr (k + 1)
      have := ih (k + 1) (by omega); have := ih k (by omega); nlinarith

private lemma convNum_sqrt_strictMono {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    StrictMono (PaperLib.Dynamics.convNum (Real.sqrt d)) := by
  have hirr := irrational_sqrt_intCast hd hns
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero =>
    rw [PaperLib.Dynamics.convNum_zero, PaperLib.Dynamics.convNum_one]
    have ha0 : 1 ≤ Dynamics.cfPartQuot (Real.sqrt d) 0 := by
      simpa [Dynamics.cfPartQuot_zero] using one_le_floor_sqrt hd hns
    have := Dynamics.one_le_cfPartQuot_succ hirr 0; nlinarith
  | succ k =>
    rw [PaperLib.Dynamics.convNum_add_two]
    have := Dynamics.one_le_cfPartQuot_succ hirr (k + 1)
    have := convNum_sqrt_pos hd hns (k + 1); have := convNum_sqrt_pos hd hns k; nlinarith

private lemma convDen_sqrt_monotone {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    Monotone (Dynamics.convDen (Real.sqrt d)) :=
  monotone_nat_of_le_succ (PaperLib.Dynamics.convDen_le_succ (irrational_sqrt_intCast hd hns))

private lemma convDen_sqrt_pos_int {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) (n : ℕ) :
    (0 : ℤ) < (Dynamics.convDen (Real.sqrt d) n : ℤ) := by
  have h1 := Dynamics.one_le_convDen (irrational_sqrt_intCast hd hns) n
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1

/-- When `sqrtCFPeriod d` is even, the fundamental Pell solution is given directly by the
`(L - 1)`-th convergent of `√d`. -/
theorem fundamentalPellSolution_eq_convergent_evenPeriod {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (heven : Even (sqrtCFPeriod d)) :
    (fundamentalPellSolution hd hns).x =
      PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ∧
    (fundamentalPellSolution hd hns).y =
      (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) := by
  set f := fundamentalPellSolution hd hns
  obtain ⟨k, hk, hkx, hky⟩ := (signedPell_pos_iff_convergent_period_multiple hd hns
    (isFundamental_fundamentalPellSolution hd hns).x_pos
    (y_pos_fundamentalPellSolution hd hns)).mp (Or.inl f.prop)
  have hu_sol : PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) ^ 2 = 1 := by
    simpa [heven.neg_one_pow] using convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
  let u : PellSolutionGroup d := Pell.Solution₁.mk _ _ hu_sol
  have huy : 0 < u.y := convDen_sqrt_pos_int hd hns (sqrtCFPeriod d - 1)
  have hux : 1 < u.x := by
    have hpos : 0 < u.x := convNum_sqrt_pos hd hns (sqrtCFPeriod d - 1)
    nlinarith [u.prop_x]
  have hle1 : f.x ≤ u.x := fundamentalPellSolution_minimal_x hd hns hux
  have hle2 : u.x ≤ f.x := by
    rw [hkx]
    have hidx : sqrtCFPeriod d - 1 ≤ k * sqrtCFPeriod d - 1 := by
      have : 1 * sqrtCFPeriod d ≤ k * sqrtCFPeriod d := Nat.mul_le_mul_right _ hk
      omega
    exact (convNum_sqrt_strictMono hd hns).monotone hidx
  have heq_idx :=
    (convNum_sqrt_strictMono hd hns).injective (hkx.symm.trans (le_antisymm hle1 hle2))
  exact ⟨by rw [hkx, heq_idx], by rw [hky, heq_idx]⟩

/-- When `sqrtCFPeriod d` is odd, the fundamental Pell solution is given directly by the
`(2 * L - 1)`-th convergent of `√d`. -/
theorem fundamentalPellSolution_eq_convergent_oddPeriod {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (hodd : Odd (sqrtCFPeriod d)) :
    (fundamentalPellSolution hd hns).x =
      PaperLib.Dynamics.convNum (Real.sqrt d) (2 * sqrtCFPeriod d - 1) ∧
    (fundamentalPellSolution hd hns).y =
      (Dynamics.convDen (Real.sqrt d) (2 * sqrtCFPeriod d - 1) : ℤ) := by
  set f := fundamentalPellSolution hd hns
  obtain ⟨k, hk, hkx, hky⟩ := (signedPell_pos_iff_convergent_period_multiple hd hns
    (isFundamental_fundamentalPellSolution hd hns).x_pos
    (y_pos_fundamentalPellSolution hd hns)).mp (Or.inl f.prop)
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    subst hk1
    have h1 := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
    rw [one_mul, hodd.neg_one_pow] at h1
    have hf1 := f.prop; rw [hkx, hky, one_mul] at hf1; omega
  have hu_sol : PaperLib.Dynamics.convNum (Real.sqrt d) (2 * sqrtCFPeriod d - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (2 * sqrtCFPeriod d - 1) : ℤ) ^ 2 = 1 := by
    have hev : Even (2 * sqrtCFPeriod d) := even_two_mul _
    simpa [hev.neg_one_pow] using convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 2) (by decide)
  let u : PellSolutionGroup d := Pell.Solution₁.mk _ _ hu_sol
  have huy : 0 < u.y := convDen_sqrt_pos_int hd hns (2 * sqrtCFPeriod d - 1)
  have hux : 1 < u.x := by
    have hpos : 0 < u.x := convNum_sqrt_pos hd hns (2 * sqrtCFPeriod d - 1)
    nlinarith [u.prop_x]
  have hle1 : f.x ≤ u.x := fundamentalPellSolution_minimal_x hd hns hux
  have hle2 : u.x ≤ f.x := by
    rw [hkx]
    have hidx : 2 * sqrtCFPeriod d - 1 ≤ k * sqrtCFPeriod d - 1 := by
      have : 2 * sqrtCFPeriod d ≤ k * sqrtCFPeriod d := Nat.mul_le_mul_right _ hk2
      omega
    exact (convNum_sqrt_strictMono hd hns).monotone hidx
  have heq_idx :=
    (convNum_sqrt_strictMono hd hns).injective (hkx.symm.trans (le_antisymm hle1 hle2))
  exact ⟨by rw [hkx, heq_idx], by rw [hky, heq_idx]⟩

/-- **Negative Pell odd-period criterion**: for non-square `d > 0`, the negative Pell equation
`x ^ 2 - d * y ^ 2 = -1` has an integer solution if and only if `sqrtCFPeriod d` is odd. -/
theorem negativePell_solvable_oddPeriod_bridge {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d) :
    (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ↔ Odd (sqrtCFPeriod d) := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hd2 : 2 ≤ d := two_le_of_pos_not_isSquare hd hns
    have hay : 0 < |y| := by
      rw [abs_pos]; intro hy0; subst hy0; nlinarith
    have hax : 0 < |x| := by
      rw [abs_pos]; intro hx0; subst hx0
      have hy1 : 1 ≤ y ^ 2 := by
        have hne : y ≠ 0 := abs_pos.mp hay
        have : 1 ≤ |y| := by omega
        nlinarith [sq_abs y]
      nlinarith
    have habs : |x| ^ 2 - d * |y| ^ 2 = -1 := by simpa [sq_abs] using hxy
    obtain ⟨k, hk, hkx, hky⟩ :=
      (signedPell_pos_iff_convergent_period_multiple hd hns hax hay).mp (Or.inr habs)
    have hpow := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns hk
    rw [← hkx, ← hky, habs] at hpow
    by_contra hnotodd
    have hevk : Even (k * sqrtCFPeriod d) := (Nat.not_odd_iff_even.mp hnotodd).mul_left k
    rw [hevk.neg_one_pow] at hpow; omega
  · intro hodd
    refine ⟨PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1),
      (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ), ?_⟩
    simpa [hodd.neg_one_pow] using convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl

/-- When `sqrtCFPeriod d` is odd, the `(L - 1)`-th convergent `(p₀, q₀)` of `√d` solves
`p₀ ^ 2 - d * q₀ ^ 2 = -1`, and its square in `ℤ√d` equals the fundamental Pell solution. -/
theorem negativePell_fundamental_convergent_of_oddPeriod {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (hodd : Odd (sqrtCFPeriod d)) :
    PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ^ 2 -
        d * (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) ^ 2 = -1 ∧
    (fundamentalPellSolution hd hns).x =
      PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ^ 2 +
        d * (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) ^ 2 ∧
    (fundamentalPellSolution hd hns).y =
      2 * PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) *
        (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) := by
  set p₀ : ℤ := PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1)
  set q₀ : ℤ := (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ)
  have hneg : p₀ ^ 2 - d * q₀ ^ 2 = -1 := by
    simpa [hodd.neg_one_pow] using convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
  refine ⟨hneg, ?_⟩
  have hu_sol : (p₀ ^ 2 + d * q₀ ^ 2) ^ 2 - d * (2 * p₀ * q₀) ^ 2 = 1 := by
    linear_combination (p₀ ^ 2 - d * q₀ ^ 2 - 1) * hneg
  let u : PellSolutionGroup d := Pell.Solution₁.mk (p₀ ^ 2 + d * q₀ ^ 2) (2 * p₀ * q₀) hu_sol
  have hp0 : 0 < p₀ := convNum_sqrt_pos hd hns (sqrtCFPeriod d - 1)
  have hq0 : 0 < q₀ := convDen_sqrt_pos_int hd hns (sqrtCFPeriod d - 1)
  have hux : 0 < u.x := by dsimp [u]; nlinarith [sq_nonneg p₀, sq_nonneg q₀]
  have huy : 0 < u.y := by dsimp [u]; nlinarith
  obtain ⟨k, ⟨hk1, huk⟩, _⟩ := pell_allPositive_eq_pow_fundamental hd hns u hux huy
  set f := fundamentalPellSolution hd hns
  have hf_eq := fundamentalPellSolution_eq_convergent_oddPeriod hd hns hodd
  have hL : 1 ≤ sqrtCFPeriod d := sqrtCFPeriod_pos hd hns
  have hidx_lt : sqrtCFPeriod d - 1 < 2 * sqrtCFPeriod d - 1 := by omega
  have hp_lt : p₀ < f.x := by rw [hf_eq.1]; exact convNum_sqrt_strictMono hd hns hidx_lt
  have hq_le : q₀ ≤ f.y := by
    rw [hf_eq.2]; exact Int.ofNat_le.mpr (convDen_sqrt_monotone hd hns hidx_lt.le)
  set η : ℝ := (p₀ : ℝ) + (q₀ : ℝ) * Real.sqrt d
  have hη_pos : 0 < η := by
    have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Int.cast_pos.mpr hd)
    have : (0 : ℝ) < (p₀ : ℝ) := Int.cast_pos.mpr hp0
    have : (0 : ℝ) < (q₀ : ℝ) := Int.cast_pos.mpr hq0
    nlinarith
  have hη_lt_f : η < pellRealVal d f := by
    rw [pellRealVal_def]
    have : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have : (p₀ : ℝ) < (f.x : ℝ) := Int.cast_lt.mpr hp_lt
    have : (q₀ : ℝ) ≤ (f.y : ℝ) := Int.cast_le.mpr hq_le
    nlinarith
  have hu_real : pellRealVal d u = η ^ 2 := by
    rw [pellRealVal_def]
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    simp only [u, pellSolutionGroup_x_mk, pellSolutionGroup_y_mk, η]
    push_cast; linear_combination -(q₀ : ℝ) ^ 2 * hsq
  have hf_pow_real : pellRealVal d u = pellRealVal d f ^ k := by
    rw [huk, pellRealVal_pow hd.le]
  have hk_eq1 : k = 1 := by
    by_contra hk_ne; have hk2 : 2 ≤ k := by omega
    have hf1 := one_lt_pellRealVal_fundamentalPellSolution hd hns
    have hle_pow := pow_le_pow_right₀ hf1.le hk2
    have hsq_lt : η ^ 2 < pellRealVal d f ^ 2 := by nlinarith
    linarith
  rw [hk_eq1, pow_one] at huk
  exact ⟨congrArg Pell.Solution₁.x huk.symm, congrArg Pell.Solution₁.y huk.symm⟩

private lemma zsqrtd_norm_pow {d : ℤ} (z : ℤ√d) : ∀ n : ℕ, (z ^ n).norm = z.norm ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, Zsqrtd.norm_mul, zsqrtd_norm_pow z n]

/-- When `sqrtCFPeriod d` is odd, the positive integer solutions of the negative Pell equation
`x ^ 2 - d * y ^ 2 = -1` are precisely the odd natural powers `z₀ ^ (2 * m + 1)` in `ℤ√d` of the
fundamental negative Pell solution `z₀ = ⟨p_{L - 1}, q_{L - 1}⟩`. -/
theorem negativePell_allSolutions_oddPowers {d : ℤ} (hd : 0 < d) (hns : ¬IsSquare d)
    (hodd : Odd (sqrtCFPeriod d)) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 - d * y ^ 2 = -1 ↔
      ∃ m : ℕ,
        (⟨x, y⟩ : ℤ√d) =
          ⟨PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1),
            (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ)⟩ ^ (2 * m + 1) := by
  set p₀ : ℤ := PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1)
  set q₀ : ℤ := (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ)
  set z₀ : ℤ√d := ⟨p₀, q₀⟩
  obtain ⟨hneg, hfx, hfy⟩ := negativePell_fundamental_convergent_of_oddPeriod hd hns hodd
  have hz0_norm : z₀.norm = -1 := by rw [Zsqrtd.norm_def]; linear_combination hneg
  have hz0_sq : z₀ ^ 2 = (fundamentalPellSolution hd hns : ℤ√d) := by
    apply Zsqrtd.ext
    · rw [sq, Zsqrtd.re_mul]
      change p₀ * p₀ + d * q₀ * q₀ = (fundamentalPellSolution hd hns).x
      rw [hfx]; ring
    · rw [sq, Zsqrtd.im_mul]
      change p₀ * q₀ + q₀ * p₀ = (fundamentalPellSolution hd hns).y
      rw [hfy]; ring
  constructor
  · intro hxy
    set z : ℤ√d := ⟨x, y⟩
    have hp0 : 0 < p₀ := convNum_sqrt_pos hd hns (sqrtCFPeriod d - 1)
    have hq0 : 0 < q₀ := convDen_sqrt_pos_int hd hns (sqrtCFPeriod d - 1)
    have hprod_sol : (x * p₀ + d * (y * q₀)) ^ 2 - d * (x * q₀ + y * p₀) ^ 2 = 1 := by
      have hb := brahmagupta_composition d x y p₀ q₀
      rw [hxy, hneg] at hb; linarith
    let u : PellSolutionGroup d := Pell.Solution₁.mk _ _ hprod_sol
    have hux : 0 < u.x := by dsimp [u]; nlinarith [mul_pos hx hp0, mul_pos hy hq0]
    have huy : 0 < u.y := by dsimp [u]; nlinarith
    obtain ⟨k, ⟨hk1, huk⟩, _⟩ := pell_allPositive_eq_pow_fundamental hd hns u hux huy
    have hzz0 : z * z₀ = (u : ℤ√d) := by
      apply Zsqrtd.ext <;> simp [z, z₀, u, mul_assoc]
    have hpow_coe : ∀ n : ℕ, ((fundamentalPellSolution hd hns ^ n : PellSolutionGroup d) : ℤ√d) =
        ((fundamentalPellSolution hd hns : ℤ√d)) ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ]
        change ((fundamentalPellSolution hd hns ^ n : PellSolutionGroup d) : ℤ√d) *
            (fundamentalPellSolution hd hns : ℤ√d) = _
        rw [ih]
    have hmul_eq : z * z₀ = z₀ ^ (2 * k) := by rw [hzz0, huk, hpow_coe, ← hz0_sq, ← pow_mul]
    set m : ℕ := k - 1
    have h2k : 2 * k = (2 * m + 1) + 1 := by omega
    rw [h2k, pow_succ] at hmul_eq
    have hz0_inv : z₀ * (⟨-p₀, q₀⟩ : ℤ√d) = 1 := by
      apply Zsqrtd.ext
      · simp only [z₀, Zsqrtd.re_mul, Zsqrtd.re_one]; linear_combination -hneg
      · simp only [z₀, Zsqrtd.im_mul, Zsqrtd.im_one]; ring
    refine ⟨m, ?_⟩
    calc z = z * (z₀ * ⟨-p₀, q₀⟩) := by rw [hz0_inv, mul_one]
      _ = (z * z₀) * ⟨-p₀, q₀⟩ := by rw [mul_assoc]
      _ = (z₀ ^ (2 * m + 1) * z₀) * ⟨-p₀, q₀⟩ := by rw [hmul_eq]
      _ = z₀ ^ (2 * m + 1) * (z₀ * ⟨-p₀, q₀⟩) := by rw [mul_assoc]
      _ = z₀ ^ (2 * m + 1) := by rw [hz0_inv, mul_one]
  · rintro ⟨m, hm⟩
    have hnorm := congrArg Zsqrtd.norm hm
    rw [zsqrtd_norm_pow, hz0_norm, Odd.neg_one_pow ⟨m, rfl⟩, Zsqrtd.norm_def] at hnorm
    linear_combination hnorm

/-! ### Section 6: Concrete Non-Degenerate Witnesses (`d = 2`, `d = 3`, `d = 5`) -/

private lemma floor_sqrt_two : ⌊Real.sqrt (2 : ℝ)⌋ = 1 := by
  rw [Int.floor_eq_iff]; push_cast
  exact ⟨by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma floor_sqrt_three : ⌊Real.sqrt (3 : ℝ)⌋ = 1 := by
  rw [Int.floor_eq_iff]; push_cast
  exact ⟨by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma floor_sqrt_five : ⌊Real.sqrt (5 : ℝ)⌋ = 2 := by
  rw [Int.floor_eq_iff]; push_cast
  exact ⟨by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Concrete non-degenerate witness for `d = 2`: `sqrtCFPeriod 2 = 1` (odd), the fundamental
Pell solution is `(3, 2)`, and the negative Pell equation `x ^ 2 - 2 * y ^ 2 = -1` is solvable. -/
theorem pell_d2_witness :
    sqrtCFPeriod 2 = 1 ∧
    (∃ hns : ¬IsSquare (2 : ℤ),
      (fundamentalPellSolution (by decide : (0 : ℤ) < 2) hns).x = 3 ∧
      (fundamentalPellSolution (by decide : (0 : ℤ) < 2) hns).y = 2) ∧
    (∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = -1) := by
  have hd : (0 : ℤ) < 2 := by decide
  have hns : ¬IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r 1 with hle | hge
    · rcases le_or_gt (-1) r with hge' | hle' <;> nlinarith
    · nlinarith
  have hper1 : Real.IsPurelyPeriodicWith (Real.sqrt 2 + (⌊Real.sqrt 2⌋ : ℝ)) 1 := by
    simpa [floor_sqrt_two, add_comm] using Real.one_add_sqrt_two_isPurelyPeriodicWith_one
  have hL : sqrtCFPeriod 2 = 1 := by
    have hge := sqrtCFPeriod_pos hd hns
    have hprim := (Real.isPrimitivePeriod_def _ _).mp (isPrimitivePeriod_sqrt_add_floor hd hns)
    have hle := hprim.2 1 hper1
    omega
  have hf_eq := negativePell_fundamental_convergent_of_oddPeriod hd hns (by rw [hL]; exact odd_one)
  rw [hL, Nat.sub_self, PaperLib.Dynamics.convNum_zero, Dynamics.cfPartQuot_zero,
    Dynamics.convDen_zero] at hf_eq
  have hfl : ⌊Real.sqrt ((2 : ℤ) : ℝ)⌋ = 1 := by simpa using floor_sqrt_two
  rw [hfl] at hf_eq
  refine ⟨hL, ⟨hns, ?_, ?_⟩, ⟨1, 1, by norm_num⟩⟩
  · simpa using hf_eq.2.1
  · simpa using hf_eq.2.2

/-- Concrete non-degenerate witness for `d = 3`: `sqrtCFPeriod 3 = 2` (even), the fundamental
Pell solution is `(2, 1)`, and the negative Pell equation `x ^ 2 - 3 * y ^ 2 = -1` has no
integer solution. -/
theorem pell_d3_witness :
    sqrtCFPeriod 3 = 2 ∧
    (∃ hns : ¬IsSquare (3 : ℤ),
      (fundamentalPellSolution (by decide : (0 : ℤ) < 3) hns).x = 2 ∧
      (fundamentalPellSolution (by decide : (0 : ℤ) < 3) hns).y = 1) ∧
    ¬(∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = -1) := by
  have hd : (0 : ℤ) < 3 := by decide
  have hns : ¬IsSquare (3 : ℤ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r 1 with hle | hge
    · rcases le_or_gt (-1) r with hge' | hle' <;> nlinarith
    · nlinarith
  have hfl : ⌊Real.sqrt ((3 : ℤ) : ℝ)⌋ = 1 := by simpa using floor_sqrt_three
  set ω : ℝ := Real.sqrt 3 + (⌊Real.sqrt 3⌋ : ℝ)
  have hω_eq : ω = Real.sqrt 3 + 1 := by simp [ω, floor_sqrt_three]
  have hfr0 : Int.fract ω = Real.sqrt 3 - 1 := by
    rw [hω_eq, Int.fract]
    have : ⌊Real.sqrt 3 + 1⌋ = 2 := by
      rw [show Real.sqrt 3 + 1 = Real.sqrt 3 + ((1 : ℤ) : ℝ) by norm_num,
        Int.floor_add_intCast, floor_sqrt_three]; norm_num
    rw [this]; push_cast; ring
  have hne1_3 : Real.sqrt 3 - 1 ≠ 0 := by
    have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have hit1 : Dynamics.cfIter ω 1 = (Real.sqrt 3 + 1) / 2 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, hfr0]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hne1_3]; linarith
  have hfl1 : ⌊(Real.sqrt 3 + 1) / 2⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast
    have h1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have h2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hfr1 : Int.fract (Dynamics.cfIter ω 1) = (Real.sqrt 3 - 1) / 2 := by
    rw [hit1, Int.fract, hfl1]; push_cast; ring
  have hit2 : Dynamics.cfIter ω 2 = ω := by
    rw [Dynamics.cfIter_succ, hfr1, hω_eq]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hne1_3]; linarith
  have hper2 : Real.IsPurelyPeriodicWith ω 2 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq
      (isPurelyPeriodicWith_sqrt_add_floor hd hns).irrational (by decide)).mpr hit2
  have hne1 : sqrtCFPeriod 3 ≠ 1 := by
    intro h1
    have hp := isPurelyPeriodicWith_sqrt_add_floor hd hns
    rw [h1] at hp
    have hself : Dynamics.cfIter ω 1 = ω := by simpa [ω] using hp.cfIter_eq_self
    rw [hit1, hω_eq] at hself
    have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have hL : sqrtCFPeriod 3 = 2 := by
    have hge := sqrtCFPeriod_pos hd hns
    have hprim := (Real.isPrimitivePeriod_def _ _).mp (isPrimitivePeriod_sqrt_add_floor hd hns)
    have hle := hprim.2 2 (by simpa [ω] using hper2)
    omega
  have hf_eq := fundamentalPellSolution_eq_convergent_evenPeriod hd hns (by rw [hL]; exact even_two)
  have hpq1 : Dynamics.cfPartQuot (Real.sqrt ((3 : ℤ) : ℝ)) 1 = 1 := by
    rw [Dynamics.cfPartQuot_def]
    have h1 : Dynamics.cfIter (Real.sqrt ((3 : ℤ) : ℝ)) 1 = Dynamics.cfIter ω 1 := by
      simp [ω, Dynamics.cfIter_succ, Dynamics.cfIter_zero]
    rw [h1, hit1, hfl1]
  rw [hL, show (2 : ℕ) - 1 = 1 by rfl, PaperLib.Dynamics.convNum_one, Dynamics.cfPartQuot_zero,
    Dynamics.convDen_one, Dynamics.cfPartQuotNat_def, hpq1, hfl] at hf_eq
  refine ⟨hL, ⟨hns, by simpa using hf_eq.1, by simpa using hf_eq.2⟩, ?_⟩
  rw [negativePell_solvable_oddPeriod_bridge hd hns, hL]; decide

/-- Concrete non-degenerate witness for `d = 5`: `sqrtCFPeriod 5 = 1` (odd), the fundamental
Pell solution is `(9, 4)`, and the negative Pell equation `x ^ 2 - 5 * y ^ 2 = -1` is solvable. -/
theorem pell_d5_witness :
    sqrtCFPeriod 5 = 1 ∧
    (∃ hns : ¬IsSquare (5 : ℤ),
      (fundamentalPellSolution (by decide : (0 : ℤ) < 5) hns).x = 9 ∧
      (fundamentalPellSolution (by decide : (0 : ℤ) < 5) hns).y = 4) ∧
    (∃ x y : ℤ, x ^ 2 - 5 * y ^ 2 = -1) := by
  have hd : (0 : ℤ) < 5 := by decide
  have hns : ¬IsSquare (5 : ℤ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r 2 with hle | hge
    · rcases le_or_gt (-2) r with hge' | hle' <;> nlinarith
    · nlinarith
  have hfl : ⌊Real.sqrt ((5 : ℤ) : ℝ)⌋ = 2 := by simpa using floor_sqrt_five
  set ω : ℝ := Real.sqrt 5 + (⌊Real.sqrt 5⌋ : ℝ)
  have hω_eq : ω = Real.sqrt 5 + 2 := by simp [ω, floor_sqrt_five]
  have hfr0 : Int.fract ω = Real.sqrt 5 - 2 := by
    rw [hω_eq, Int.fract]
    have : ⌊Real.sqrt 5 + 2⌋ = 4 := by
      rw [show Real.sqrt 5 + 2 = Real.sqrt 5 + ((2 : ℤ) : ℝ) by norm_num,
        Int.floor_add_intCast, floor_sqrt_five]; norm_num
    rw [this]; push_cast; ring
  have hit1 : Dynamics.cfIter ω 1 = ω := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, hfr0, hω_eq]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 5 - 2 ≠ 0 := by
      have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    field_simp [hne]; linarith
  have hper1 : Real.IsPurelyPeriodicWith ω 1 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq
      (isPurelyPeriodicWith_sqrt_add_floor hd hns).irrational le_rfl).mpr hit1
  have hL : sqrtCFPeriod 5 = 1 := by
    have hge := sqrtCFPeriod_pos hd hns
    have hprim := (Real.isPrimitivePeriod_def _ _).mp (isPrimitivePeriod_sqrt_add_floor hd hns)
    have hle := hprim.2 1 (by simpa [ω] using hper1)
    omega
  have hf_eq := negativePell_fundamental_convergent_of_oddPeriod hd hns (by rw [hL]; exact odd_one)
  rw [hL, Nat.sub_self, PaperLib.Dynamics.convNum_zero, Dynamics.cfPartQuot_zero,
    Dynamics.convDen_zero, hfl] at hf_eq
  refine ⟨hL, ⟨hns, ?_, ?_⟩, ⟨2, 1, by norm_num⟩⟩
  · simpa using hf_eq.2.1
  · simpa using hf_eq.2.2

end NumberTheory.ContinuedFractionPell

end
