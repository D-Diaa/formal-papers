module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Quadratic Density-Increment Calculus and Extremal Cap Numbers over `ZMod m`

This module develops two foundational pillars for the quantitative theory of subsets without
nontrivial three-term arithmetic progressions (cap sets) in finite affine modules `Fin n → ZMod m`:

1. **Quadratic density-increment recurrence calculus**: We define Meshulam's quantitative upper
   bound `meshulamDensityBound n = 8 / (n + 8)` and prove the polynomial-versus-exponential
   domination inequality `((n : ℝ) + 8) ^ 2 < 32 * 3 ^ n` for all `1 ≤ n` (together with its
   sharpness at `n = 0`), the residual-error absorption bound `2 / m ^ (k + 1) < α ^ 2` for
   `3 ≤ m`, the quadratic step closure `meshulamDensityBound k < α + α ^ 2 / 4`, the reusable
   inductive engine `density_bound_of_quadratic_step`, and the general reciprocal-iteration
   comparison calculus `(c / (1 + c)) * T ≤ (α 0)⁻¹ - (α T)⁻¹` and
   `α 0 ≤ (1 + c) / (1 + c + c * T)` for quadratic density increments `α_t + c * α_t ^ 2 ≤ α_{t+1}`.
2. **Extremal combinatorics of cap numbers `capNumber m n`**: Built atop Mathlib's `ThreeAPFree`
   and `addRothNumber`, we establish attainment, coordinate-slice submultiplicativity
   `capNumber m (n + 1) ≤ m * capNumber m n`, Cartesian-product supermultiplicativity
   `capNumber m n₁ * capNumber m n₂ ≤ capNumber m (n₁ + n₂)`, antitone cap-density behavior,
   characteristic-two collapse `capNumber 2 n = 1`, no-carry lifting and binary-cube lower bounds
   `2 ^ n ≤ capNumber m n` for `3 ≤ m`, and the exact low-dimensional ternary cap numbers
   `capNumber 3 0 = 1`, `capNumber 3 1 = 2`, and `capNumber 3 2 = 4`, together with an explicit
   9-point anisotropic paraboloid cap in `Fin 3 → ZMod 3` proving strict supermultiplicativity
   `2 ^ 3 < 9 ≤ capNumber 3 3` and block-power amplification `9 ^ k ≤ capNumber 3 (3 * k)`.

All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

* `meshulamDensityBound`: Meshulam's quantitative density bound `8 / ((n : ℝ) + 8)`.
* `add_eight_sq_lt_thirty_two_mul_three_pow`, `two_div_pow_lt_sq_of_meshulamDensityBound_lt`,
  `half_sq_lt_sq_sub_inv_pow_of_meshulamDensityBound_lt`: exponential domination and residual
  absorption for `3 ≤ m`.
* `meshulamDensityBound_lt_add_quarter_sq`, `density_bound_of_quadratic_step`: quadratic recurrence
  closure and abstract inductive density-bound engine.
* `reciprocal_step_of_quadratic_increment`, `inv_sub_inv_ge_of_quadratic_iteration`,
  `initial_le_of_quadratic_iteration`: reciprocal-iteration comparison inequalities.
* `capNumber`, `capDensity`: extremal cap size and relative cap density on `Fin n → ZMod m`.
* `capNumber_succ_le`, `capNumber_mul_le_capNumber_add`, `two_pow_le_capNumber`,
  `capNumber_two_left`: slice upper bound, product supermultiplicativity, binary-cube lower bound,
  and modulus-two collapse.
* `capNumber_three_zero`, `capNumber_three_one`, `capNumber_three_two`, `paraboloidCap`,
  `nine_le_capNumber_three_three`, `two_pow_three_lt_capNumber_three_three`: exact ternary cap
  numbers in dimensions `0, 1, 2` and strict supermultiplicativity in dimension `3`.

## Source correspondence

Labels refer to the paired textbook exposition:
* `\label{odd-cap:def-meshulam-bound}` through `\label{odd-cap:thm-reciprocal-iter}`: quadratic
  density-increment calculus and reciprocal comparison.
* `\label{odd-cap:def-cap-number}` through `\label{odd-cap:cor-ternary-dim-four}`: extremal cap
  numbers, supermultiplicativity, binary cubes, and exact ternary cap geometry.

## References

* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A **71** (1995), no. 1, 168–170.
* G. Pellegrino, *Sul massimo ordine delle calotte in $S_{4,3}$*, Matematiche (Catania) **25**
  (1971), 142–157.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics,
  vol. 105, Cambridge University Press, Cambridge, 2006, Chapter 10.
-/

@[expose] public section

namespace MeshulamCapSet.OddModulusCap

open Finset
open scoped Pointwise

/-! ### Meshulam's quantitative density bound `8 / (n + 8)` -/

section MeshulamDensityBound

/-- Meshulam's quantitative upper bound `8 / (n + 8)` on the maximum density of a subset without
nontrivial three-term arithmetic progressions in dimension `n`. -/
noncomputable def meshulamDensityBound (n : ℕ) : ℝ :=
  8 / ((n : ℝ) + 8)

/-- Unfolding formula for `meshulamDensityBound`. -/
theorem meshulamDensityBound_def (n : ℕ) :
    meshulamDensityBound n = 8 / ((n : ℝ) + 8) := rfl

/-- At dimension `0`, Meshulam's density bound equals the trivial upper bound `1`. -/
@[scoped simp]
theorem meshulamDensityBound_zero : meshulamDensityBound 0 = 1 := by
  rw [meshulamDensityBound_def]
  norm_num

/-- The denominator `(n : ℝ) + 8` of `meshulamDensityBound n` is strictly positive. -/
private lemma cast_add_eight_pos (n : ℕ) : 0 < (n : ℝ) + 8 := by
  positivity

/-- Meshulam's density bound `8 / (n + 8)` is strictly positive in every dimension `n`. -/
theorem meshulamDensityBound_pos (n : ℕ) : 0 < meshulamDensityBound n := by
  rw [meshulamDensityBound_def]
  positivity

/-- Meshulam's density bound `8 / (n + 8)` is nonnegative in every dimension `n`. -/
theorem meshulamDensityBound_nonneg (n : ℕ) : 0 ≤ meshulamDensityBound n :=
  (meshulamDensityBound_pos n).le

/-- Meshulam's density bound is never zero. -/
theorem meshulamDensityBound_ne_zero (n : ℕ) : meshulamDensityBound n ≠ 0 :=
  (meshulamDensityBound_pos n).ne'

/-- Meshulam's density bound never exceeds `1`. -/
theorem meshulamDensityBound_le_one (n : ℕ) : meshulamDensityBound n ≤ 1 := by
  rw [meshulamDensityBound_def, div_le_one (cast_add_eight_pos n)]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- For every positive dimension `1 ≤ n`, Meshulam's density bound is strictly less than `1`. -/
theorem meshulamDensityBound_lt_one {n : ℕ} (hn : 1 ≤ n) : meshulamDensityBound n < 1 := by
  rw [meshulamDensityBound_def, div_lt_one (cast_add_eight_pos n)]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Exact formula for the reciprocal `(meshulamDensityBound n)⁻¹ = (n + 8) / 8`. -/
theorem inv_meshulamDensityBound (n : ℕ) :
    (meshulamDensityBound n)⁻¹ = ((n : ℝ) + 8) / 8 := by
  rw [meshulamDensityBound_def, inv_div]

/-- Strict antitonicity of `meshulamDensityBound`: higher dimensions enforce strictly smaller
density bounds. -/
theorem meshulamDensityBound_lt_meshulamDensityBound {n₁ n₂ : ℕ} (h : n₁ < n₂) :
    meshulamDensityBound n₂ < meshulamDensityBound n₁ := by
  rw [meshulamDensityBound_def, meshulamDensityBound_def]
  have hcast : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast h
  exact div_lt_div_of_pos_left (by norm_num) (cast_add_eight_pos n₁) (by linarith)

/-- `meshulamDensityBound` is strictly antitone on `ℕ`. -/
theorem meshulamDensityBound_strictAnti : StrictAnti meshulamDensityBound :=
  fun _ _ h ↦ meshulamDensityBound_lt_meshulamDensityBound h

/-- `meshulamDensityBound` is antitone on `ℕ`. -/
theorem meshulamDensityBound_antitone : Antitone meshulamDensityBound :=
  meshulamDensityBound_strictAnti.antitone

/-- Quantitative Archimedean vanishing of `meshulamDensityBound`: as soon as `8 / ε < n`, the
bound `meshulamDensityBound n` drops strictly below `ε`. -/
theorem meshulamDensityBound_lt_of_div_lt {ε : ℝ} {n : ℕ}
    (hε : 0 < ε) (hn : 8 / ε < (n : ℝ)) :
    meshulamDensityBound n < ε := by
  rw [meshulamDensityBound_def]
  rw [div_lt_iff₀ (cast_add_eight_pos n)]
  have hmul : 8 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  nlinarith

end MeshulamDensityBound

/-! ### Exponential domination and Meshulam's quadratic step calculus -/

section QuadraticStepCalculus

/-- Sharpness of the hypothesis `1 ≤ n` in exponential domination: at `n = 0`, we have
`(0 + 8) ^ 2 = 64`, which is not less than `32 * 3 ^ 0 = 32`. -/
theorem not_add_eight_sq_lt_thirty_two_mul_three_pow_zero :
    ¬ ((0 + 8 : ℕ) ^ 2 < 32 * 3 ^ 0) := by
  norm_num

/-- Natural-number polynomial-versus-exponential domination: for every `n ≥ 1`,
`(n + 8) ^ 2 < 32 * 3 ^ n`. -/
theorem nat_add_eight_sq_lt_thirty_two_mul_three_pow {n : ℕ} (hn : 1 ≤ n) :
    (n + 8) ^ 2 < 32 * 3 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => norm_num
  | succ k ih =>
    have hexp : 3 * (1 + k + 8) ^ 2 = (1 + (k + 1) + 8) ^ 2 + (2 * k ^ 2 + 34 * k + 143) := by
      ring
    have hstep : (1 + (k + 1) + 8) ^ 2 < 3 * (1 + k + 8) ^ 2 := by omega
    have hmul : 3 * (1 + k + 8) ^ 2 < 3 * (32 * 3 ^ (1 + k)) :=
      Nat.mul_lt_mul_of_pos_left ih (by positivity)
    have hpow : 3 * (32 * 3 ^ (1 + k)) = 32 * 3 ^ (1 + (k + 1)) := by ring
    exact lt_of_lt_of_le (lt_trans hstep hmul) hpow.le

/-- Real-valued exponential domination: for all `n : ℕ` with `1 ≤ n`,
`((n : ℝ) + 8) ^ 2 < 32 * 3 ^ n`. -/
theorem add_eight_sq_lt_thirty_two_mul_three_pow {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 8) ^ 2 < 32 * (3 : ℝ) ^ n := by
  exact_mod_cast nat_add_eight_sq_lt_thirty_two_mul_three_pow hn

/-- Monotonicity extension of exponential domination to any modulus `m ≥ 3` and dimension
`n ≥ 1`: `((n : ℝ) + 8) ^ 2 < 32 * (m : ℝ) ^ n`. -/
theorem add_eight_sq_lt_thirty_two_mul_pow {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ((n : ℝ) + 8) ^ 2 < 32 * (m : ℝ) ^ n := by
  have h3 := add_eight_sq_lt_thirty_two_mul_three_pow hn
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : (3 : ℝ) ^ n ≤ (m : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hm_real n
  linarith

/-- For every modulus `m ≥ 3` and dimension `n ≥ 1`, the threshold `2 / m ^ n` lies strictly
below `(meshulamDensityBound n) ^ 2`. -/
theorem two_div_pow_lt_meshulamDensityBound_sq {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    2 / ((m : ℝ) ^ n) < (meshulamDensityBound n) ^ 2 := by
  rw [meshulamDensityBound_def, div_pow]
  have hexp := add_eight_sq_lt_thirty_two_mul_pow hm hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_lt_div_iff₀ (pow_pos hm_pos n) (sq_pos_of_pos (cast_add_eight_pos n))]
  linarith

/-- If `3 ≤ m` and `meshulamDensityBound (k + 1) < α`, then `2 / m ^ (k + 1) < α ^ 2`. -/
theorem two_div_pow_lt_sq_of_meshulamDensityBound_lt {m k : ℕ} {α : ℝ}
    (hm : 3 ≤ m) (hα : meshulamDensityBound (k + 1) < α) :
    2 / ((m : ℝ) ^ (k + 1)) < α ^ 2 := by
  have hlow := two_div_pow_lt_meshulamDensityBound_sq hm (Nat.succ_le_succ (Nat.zero_le k))
  have hb_pos := meshulamDensityBound_pos (k + 1)
  exact lt_trans hlow (by nlinarith)

/-- Residual-error absorption: when `3 ≤ m` and `meshulamDensityBound (k + 1) < α`, we have
`α ^ 2 / 2 < α ^ 2 - (m ^ (k + 1))⁻¹`. -/
theorem half_sq_lt_sq_sub_inv_pow_of_meshulamDensityBound_lt {m k : ℕ} {α : ℝ}
    (hm : 3 ≤ m) (hα : meshulamDensityBound (k + 1) < α) :
    α ^ 2 / 2 < α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹ := by
  have hdiv := two_div_pow_lt_sq_of_meshulamDensityBound_lt hm hα
  have hrew : 2 / ((m : ℝ) ^ (k + 1)) = 2 * ((m : ℝ) ^ (k + 1))⁻¹ := div_eq_mul_inv _ _
  linarith

/-- Exact algebraic closure at the boundary `β = meshulamDensityBound (k + 1)`:
`meshulamDensityBound k < β + β ^ 2 / 4` holds for every `k : ℕ`, since
`(8 * k + 88) * (k + 8) - 8 * (k + 9) ^ 2 = 8 * k + 56 > 0`. -/
theorem meshulamDensityBound_lt_succ_add_quarter_sq (k : ℕ) :
    meshulamDensityBound k <
      meshulamDensityBound (k + 1) + (meshulamDensityBound (k + 1)) ^ 2 / 4 := by
  rw [meshulamDensityBound_def, meshulamDensityBound_def]
  push_cast
  have hk8 : 0 < (k : ℝ) + 8 := cast_add_eight_pos k
  have hk9 : 0 < (k : ℝ) + 1 + 8 := by positivity
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcomb :
      8 / ((k : ℝ) + 1 + 8) + (8 / ((k : ℝ) + 1 + 8)) ^ 2 / 4 =
        (8 * (k : ℝ) + 88) / ((k : ℝ) + 1 + 8) ^ 2 := by
    field_simp [hk9.ne']
    ring
  rw [hcomb]
  rw [div_lt_div_iff₀ hk8 (sq_pos_of_pos hk9)]
  have hpoly :
      (8 * (k : ℝ) + 88) * ((k : ℝ) + 8) - 8 * ((k : ℝ) + 1 + 8) ^ 2 =
        8 * (k : ℝ) + 56 := by
    ring
  linarith

/-- Quadratic step closure: for all `k : ℕ`, if `meshulamDensityBound (k + 1) < α`, then
`meshulamDensityBound k < α + α ^ 2 / 4`. -/
theorem meshulamDensityBound_lt_add_quarter_sq {k : ℕ} {α : ℝ}
    (hα : meshulamDensityBound (k + 1) < α) :
    meshulamDensityBound k < α + α ^ 2 / 4 := by
  have hbase := meshulamDensityBound_lt_succ_add_quarter_sq k
  have hb_pos : 0 < meshulamDensityBound (k + 1) :=
    meshulamDensityBound_pos (k + 1)
  have hmono :
      meshulamDensityBound (k + 1) + (meshulamDensityBound (k + 1)) ^ 2 / 4 <
        α + α ^ 2 / 4 := by
    nlinarith
  exact lt_trans hbase hmono

/-- Combined Meshulam increment comparison: if `3 ≤ m` and `meshulamDensityBound (k + 1) < α`,
then `meshulamDensityBound k < α + (α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹) / 2`. -/
theorem meshulamDensityBound_lt_meshulam_step {m k : ℕ} {α : ℝ}
    (hm : 3 ≤ m) (hα : meshulamDensityBound (k + 1) < α) :
    meshulamDensityBound k < α + (α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹) / 2 := by
  have hquarter : meshulamDensityBound k < α + α ^ 2 / 4 :=
    meshulamDensityBound_lt_add_quarter_sq hα
  have habsorb : α ^ 2 / 2 < α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹ :=
    half_sq_lt_sq_sub_inv_pow_of_meshulamDensityBound_lt hm hα
  linarith

/-- **Abstract Meshulam Induction Engine**: Let `3 ≤ m` and let `P : ℕ → ℝ → Prop` be any
dimension-indexed density relation bounded above by `1` such that whenever `P (k + 1) α` holds
with `2 / m ^ (k + 1) < α ^ 2`, there exists `α'` satisfying `P k α'` and
`α + (α ^ 2 - (m ^ (k + 1))⁻¹) / 2 ≤ α'`. Then `P n α` implies `α ≤ meshulamDensityBound n`
(`= 8 / (n + 8)`) for every `n : ℕ` and `α : ℝ`. -/
theorem density_bound_of_quadratic_step {m : ℕ} {P : ℕ → ℝ → Prop}
    (hm : 3 ≤ m)
    (hbase : ∀ n α, P n α → α ≤ 1)
    (hstep : ∀ k α, P (k + 1) α → 2 / ((m : ℝ) ^ (k + 1)) < α ^ 2 →
      ∃ α', P k α' ∧ α + (α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹) / 2 ≤ α')
    (n : ℕ) (α : ℝ) (hP : P n α) :
    α ≤ meshulamDensityBound n := by
  induction n generalizing α with
  | zero =>
    rw [meshulamDensityBound_zero]
    exact hbase 0 α hP
  | succ k ih =>
    by_contra hnot
    have hlt : meshulamDensityBound (k + 1) < α := lt_of_not_ge hnot
    have hthresh : 2 / ((m : ℝ) ^ (k + 1)) < α ^ 2 :=
      two_div_pow_lt_sq_of_meshulamDensityBound_lt hm hlt
    obtain ⟨α', hP', hinc⟩ := hstep k α hP hthresh
    have hupper : α' ≤ meshulamDensityBound k := ih α' hP'
    have hlower : meshulamDensityBound k < α + (α ^ 2 - ((m : ℝ) ^ (k + 1))⁻¹) / 2 :=
      meshulamDensityBound_lt_meshulam_step hm hlt
    linarith

/-- Concrete non-vacuity check for `density_bound_of_quadratic_step`: the harmonic family
`P n α := (α = 1 / ((n : ℝ) + 1))` with modulus `m = 3` satisfies both `hbase` and `hstep`
globally on `ℕ` while strictly activating the threshold `2 / 3 ^ 4 < (1 / 5) ^ 2` at `k = 3`. -/
theorem harmonic_family_satisfies_quadratic_step :
    let P : ℕ → ℝ → Prop := fun n α ↦ α = 1 / ((n : ℝ) + 1)
    (∀ n α, P n α → α ≤ 1) ∧
    (∀ k α, P (k + 1) α → 2 / ((3 : ℝ) ^ (k + 1)) < α ^ 2 →
      ∃ α', P k α' ∧ α + (α ^ 2 - ((3 : ℝ) ^ (k + 1))⁻¹) / 2 ≤ α') ∧
    (P 4 (1 / 5) ∧ 2 / ((3 : ℝ) ^ 4) < (1 / 5 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n α hα
    rw [hα]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_one hpos]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro k α hα _hthresh
    refine ⟨1 / ((k : ℝ) + 1), rfl, ?_⟩
    rw [hα]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpow_nonneg : (0 : ℝ) ≤ ((3 : ℝ) ^ (k + 1))⁻¹ := by positivity
    have hdrop :
        1 / ((k : ℝ) + 1 + 1) +
            ((1 / ((k : ℝ) + 1 + 1)) ^ 2 - ((3 : ℝ) ^ (k + 1))⁻¹) / 2 ≤
          1 / ((k : ℝ) + 1 + 1) + (1 / ((k : ℝ) + 1 + 1)) ^ 2 / 2 := by
      linarith
    have hcomb :
        1 / ((k : ℝ) + 1 + 1) + (1 / ((k : ℝ) + 1 + 1)) ^ 2 / 2 =
          (2 * (k : ℝ) + 5) / (2 * ((k : ℝ) + 1 + 1) ^ 2) := by
      field_simp [hk2.ne']
      ring
    have hrat :
        (2 * (k : ℝ) + 5) / (2 * ((k : ℝ) + 1 + 1) ^ 2) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hk1]
      nlinarith
    exact le_trans hdrop (hcomb.le.trans hrat)
  · refine ⟨?_, ?_⟩
    · norm_num
    · norm_num

end QuadraticStepCalculus

/-! ### General reciprocal-iteration comparison calculus -/

section ReciprocalIteration

/-- Exact algebraic identity for the reciprocal drop under a quadratic step `α ↦ α + c * α ^ 2`:
for `0 < α` and `0 ≤ c`, we have `α⁻¹ - (α + c * α ^ 2)⁻¹ = c / (1 + c * α)`. -/
theorem inv_sub_inv_add_mul_sq {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    α⁻¹ - (α + c * α ^ 2)⁻¹ = c / (1 + c * α) := by
  have h1 : 0 < 1 + c * α := by positivity
  have hsum : 0 < α + c * α ^ 2 := by positivity
  field_simp [hα.ne', h1.ne', hsum.ne']
  ring

/-- Single-step reciprocal drop (Tao–Vu Lemma 10.14 step): if `0 < α ≤ 1`, `0 ≤ c`, and
`α + c * α ^ 2 ≤ β`, then `c / (1 + c) ≤ α⁻¹ - β⁻¹`. -/
theorem reciprocal_step_of_quadratic_increment {α β c : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ c) (hstep : α + c * α ^ 2 ≤ β) :
    c / (1 + c) ≤ α⁻¹ - β⁻¹ := by
  have hmid_pos : 0 < α + c * α ^ 2 := by positivity
  have hinv_le : β⁻¹ ≤ (α + c * α ^ 2)⁻¹ :=
    inv_anti₀ hmid_pos hstep
  have hdiff : α⁻¹ - (α + c * α ^ 2)⁻¹ ≤ α⁻¹ - β⁻¹ := by linarith
  rw [inv_sub_inv_add_mul_sq hα hc] at hdiff
  have h1c : 0 < 1 + c := by linarith
  have h1cα : 0 < 1 + c * α := by positivity
  have hden : 1 + c * α ≤ 1 + c := by nlinarith
  have hfrac : c / (1 + c) ≤ c / (1 + c * α) := by
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · exact (div_le_div_iff_of_pos_left hc_pos h1c h1cα).mpr hden
  exact le_trans hfrac hdiff

/-- Positivity and monotonicity along any finite trajectory satisfying a quadratic density
increment `α t + c * (α t) ^ 2 ≤ α (t + 1)` with `0 ≤ c` and `0 < α 0`. -/
theorem pos_and_mono_of_quadratic_iteration {c : ℝ} {α : ℕ → ℝ} {T : ℕ}
    (hc : 0 ≤ c) (h0 : 0 < α 0)
    (hstep : ∀ t < T, α t + c * (α t) ^ 2 ≤ α (t + 1)) :
    (∀ t ≤ T, 0 < α t) ∧ ∀ ⦃t₁ t₂⦄, t₁ ≤ t₂ → t₂ ≤ T → α t₁ ≤ α t₂ := by
  have hpos : ∀ t ≤ T, 0 < α t := by
    intro t ht
    induction t with
    | zero =>
      exact h0
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le ht
      have hk_pos : 0 < α k := ih hkT.le
      have hinc : α k + c * (α k) ^ 2 ≤ α (k + 1) := hstep k hkT
      have hnn : 0 ≤ c * (α k) ^ 2 := by positivity
      linarith
  refine ⟨hpos, ?_⟩
  intro t₁ t₂ h12 h2T
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero =>
    simp
  | succ k ih =>
    have hkT : t₁ + k < T := Nat.lt_of_succ_le h2T
    have hprev : α t₁ ≤ α (t₁ + k) := ih hkT.le
    have hinc : α (t₁ + k) + c * (α (t₁ + k)) ^ 2 ≤ α (t₁ + (k + 1)) := by
      have hrew : t₁ + (k + 1) = (t₁ + k) + 1 := by omega
      rw [hrew]
      exact hstep (t₁ + k) hkT
    have hnn : 0 ≤ c * (α (t₁ + k)) ^ 2 := by positivity
    linarith

/-- Telescoped `T`-step reciprocal inequality (Tao–Vu Lemma 10.14): if `0 < c`, `0 < α 0`,
`α T ≤ 1`, and `α t + c * (α t) ^ 2 ≤ α (t + 1)` for all `t < T`, then
`(c / (1 + c)) * T ≤ (α 0)⁻¹ - (α T)⁻¹`. -/
theorem inv_sub_inv_ge_of_quadratic_iteration {c : ℝ} {α : ℕ → ℝ} {T : ℕ}
    (hc : 0 < c) (h0 : 0 < α 0) (hT : α T ≤ 1)
    (hstep : ∀ t < T, α t + c * (α t) ^ 2 ≤ α (t + 1)) :
    (c / (1 + c)) * (T : ℝ) ≤ (α 0)⁻¹ - (α T)⁻¹ := by
  induction T with
  | zero =>
    simp
  | succ k ih =>
    have hpm := pos_and_mono_of_quadratic_iteration hc.le h0 hstep
    have hk_pos : 0 < α k := hpm.1 k (Nat.le_succ k)
    have hk_le_succ : α k ≤ α (k + 1) := hpm.2 (Nat.le_succ k) le_rfl
    have hk1 : α k ≤ 1 := le_trans hk_le_succ hT
    have hprev : (c / (1 + c)) * (k : ℝ) ≤ (α 0)⁻¹ - (α k)⁻¹ :=
      ih hk1 (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
    have hlast : c / (1 + c) ≤ (α k)⁻¹ - (α (k + 1))⁻¹ :=
      reciprocal_step_of_quadratic_increment hk_pos hk1 hc.le (hstep k (Nat.lt_succ_self k))
    push_cast
    linarith

/-- Initial-density upper bound from `T` steps of quadratic density increment (Tao–Vu Lemma 10.14):
under `0 < c`, `0 < α 0`, `α T ≤ 1`, and `α t + c * (α t) ^ 2 ≤ α (t + 1)` for all `t < T`,
we have `α 0 ≤ (1 + c) / (1 + c + c * T)`. -/
theorem initial_le_of_quadratic_iteration {c : ℝ} {α : ℕ → ℝ} {T : ℕ}
    (hc : 0 < c) (h0 : 0 < α 0) (hT : α T ≤ 1)
    (hstep : ∀ t < T, α t + c * (α t) ^ 2 ≤ α (t + 1)) :
    α 0 ≤ (1 + c) / (1 + c + c * (T : ℝ)) := by
  have hpm := pos_and_mono_of_quadratic_iteration hc.le h0 hstep
  have hT_pos : 0 < α T := hpm.1 T le_rfl
  have hT_inv : 1 ≤ (α T)⁻¹ := one_le_inv₀ hT_pos |>.mpr hT
  have htel : (c / (1 + c)) * (T : ℝ) ≤ (α 0)⁻¹ - (α T)⁻¹ :=
    inv_sub_inv_ge_of_quadratic_iteration hc h0 hT hstep
  have hsum : 1 + (c / (1 + c)) * (T : ℝ) ≤ (α 0)⁻¹ := by linarith
  have h1c : 0 < 1 + c := by linarith
  have hden_pos : 0 < 1 + c + c * (T : ℝ) := by positivity
  have hcomb :
      (1 + c + c * (T : ℝ)) / (1 + c) = 1 + (c / (1 + c)) * (T : ℝ) := by
    field_simp [h1c.ne']
  have hbound : (1 + c + c * (T : ℝ)) / (1 + c) ≤ (α 0)⁻¹ :=
    hcomb.le.trans hsum
  have hinv := inv_anti₀ (div_pos hden_pos h1c) hbound
  rw [inv_inv, inv_div] at hinv
  exact hinv

/-- Explicit upper bound on the number of quadratic density-increment steps `T` before exceeding
density `1`: `(T : ℝ) ≤ ((1 + c) / c) * ((α 0)⁻¹ - 1)`. -/
theorem step_count_le_of_quadratic_iteration {c : ℝ} {α : ℕ → ℝ} {T : ℕ}
    (hc : 0 < c) (h0 : 0 < α 0) (hT : α T ≤ 1)
    (hstep : ∀ t < T, α t + c * (α t) ^ 2 ≤ α (t + 1)) :
    (T : ℝ) ≤ ((1 + c) / c) * ((α 0)⁻¹ - 1) := by
  have hpm := pos_and_mono_of_quadratic_iteration hc.le h0 hstep
  have hT_pos : 0 < α T := hpm.1 T le_rfl
  have hT_inv : 1 ≤ (α T)⁻¹ := (one_le_inv₀ hT_pos).mpr hT
  have htel : (c / (1 + c)) * (T : ℝ) ≤ (α 0)⁻¹ - (α T)⁻¹ :=
    inv_sub_inv_ge_of_quadratic_iteration hc h0 hT hstep
  have h1 : (c / (1 + c)) * (T : ℝ) ≤ (α 0)⁻¹ - 1 := by linarith
  have h1c : 0 < 1 + c := by linarith
  have hpos : 0 < (1 + c) / c := div_pos h1c hc
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  have hcancel : ((1 + c) / c) * ((c / (1 + c)) * (T : ℝ)) = (T : ℝ) := by
    field_simp [hc.ne', h1c.ne']
  linarith

end ReciprocalIteration

/-! ### Additive equivalences and extremal cap numbers `capNumber m n` -/

section CapNumberBasics

/-- Pushing a finite subset forward along an additive equivalence preserves `ThreeAPFree`. -/
theorem threeAPFree_map_addEquiv {G₁ G₂ : Type*} [AddMonoid G₁] [AddMonoid G₂]
    (e : G₁ ≃+ G₂) (A : Finset G₁) :
    ThreeAPFree ((A.map e.toEmbedding : Finset G₂) : Set G₂) ↔
      ThreeAPFree (A : Set G₁) := by
  constructor
  · intro hmap a ha b hb c hc habc
    have ha' : e a ∈ (A.map e.toEmbedding : Finset G₂) :=
      mem_map_of_mem e.toEmbedding ha
    have hb' : e b ∈ (A.map e.toEmbedding : Finset G₂) :=
      mem_map_of_mem e.toEmbedding hb
    have hc' : e c ∈ (A.map e.toEmbedding : Finset G₂) :=
      mem_map_of_mem e.toEmbedding hc
    have heq : e a + e c = e b + e b := by
      rw [← map_add, ← map_add, habc]
    exact e.injective (hmap ha' hb' hc' heq)
  · intro hA x hx y hy z hz hxyz
    rcases mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases mem_map.mp hy with ⟨b, hb, rfl⟩
    rcases mem_map.mp hz with ⟨c, hc, rfl⟩
    have habc : a + c = b + b := by
      apply e.injective
      rw [map_add, map_add]
      exact hxyz
    exact congrArg e (hA ha hb hc habc)

/-- Additive equivalences between finite additive monoids preserve the global additive Roth
number `addRothNumber Finset.univ`. -/
theorem addRothNumber_univ_congr {G₁ G₂ : Type*}
    [Fintype G₁] [DecidableEq G₁] [AddMonoid G₁]
    [Fintype G₂] [DecidableEq G₂] [AddMonoid G₂]
    (e : G₁ ≃+ G₂) :
    addRothNumber (Finset.univ : Finset G₁) =
      addRothNumber (Finset.univ : Finset G₂) := by
  apply le_antisymm
  · obtain ⟨A, _, hcard, hA⟩ := addRothNumber_spec (Finset.univ : Finset G₁)
    rw [← hcard, ← card_map e.toEmbedding]
    have hmap : ThreeAPFree ((A.map e.toEmbedding : Finset G₂) : Set G₂) :=
      (threeAPFree_map_addEquiv e A).mpr hA
    exact hmap.le_addRothNumber (subset_univ _)
  · obtain ⟨B, _, hcard, hB⟩ := addRothNumber_spec (Finset.univ : Finset G₂)
    rw [← hcard, ← card_map e.symm.toEmbedding]
    have hmap : ThreeAPFree ((B.map e.symm.toEmbedding : Finset G₁) : Set G₁) :=
      (threeAPFree_map_addEquiv e.symm B).mpr hB
    exact hmap.le_addRothNumber (subset_univ _)

/-- Canonical additive equivalence splitting `(Fin (n₁ + n₂) → G)` into `(Fin n₁ → G) ×
(Fin n₂ → G)`. -/
def finAddPiAddEquiv (G : Type*) [AddMonoid G] (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → G) ≃+ (Fin n₁ → G) × (Fin n₂ → G) where
  toFun x := (fun i ↦ x (Fin.castAdd n₂ i), fun j ↦ x (Fin.natAdd n₁ j))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  right_inv p := by
    ext i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  map_add' _ _ := rfl

/-- The extremal cap number `capNumber m n` is the maximum cardinality of a `ThreeAPFree` subset
(cap set) of the finite affine module `Fin n → ZMod m`. -/
noncomputable def capNumber (m n : ℕ) [NeZero m] : ℕ :=
  addRothNumber (Finset.univ : Finset (Fin n → ZMod m))

/-- Unfolding identity for `capNumber m n`. -/
theorem capNumber_def (m n : ℕ) [NeZero m] :
    capNumber m n = addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) := rfl

/-- Attainment of `capNumber m n`: there exists a `ThreeAPFree` subset `A ⊆ Fin n → ZMod m` of
cardinality equal to `capNumber m n`. -/
theorem exists_threeAPFree_card_eq_capNumber (m n : ℕ) [NeZero m] :
    ∃ A : Finset (Fin n → ZMod m),
      ThreeAPFree (A : Set (Fin n → ZMod m)) ∧ A.card = capNumber m n := by
  obtain ⟨A, _, hcard, hA⟩ := addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod m))
  exact ⟨A, hA, hcard⟩

/-- Extremal upper-bound property of `capNumber m n`: every `ThreeAPFree` subset of
`Fin n → ZMod m` has cardinality at most `capNumber m n`. -/
theorem card_le_capNumber {m n : ℕ} [NeZero m]
    {A : Finset (Fin n → ZMod m)} (hA : ThreeAPFree (A : Set (Fin n → ZMod m))) :
    A.card ≤ capNumber m n :=
  hA.le_addRothNumber (subset_univ A)

/-- Upper-bound criterion for `capNumber m n`: if every `k`-element subset of `Fin n → ZMod m`
contains a nontrivial three-term arithmetic progression, then `capNumber m n < k`. -/
theorem capNumber_lt_of_forall_card_eq {m n k : ℕ} [NeZero m]
    (h : ∀ A : Finset (Fin n → ZMod m), A.card = k → ¬ ThreeAPFree (A : Set (Fin n → ZMod m))) :
    capNumber m n < k := by
  obtain ⟨A, hA, hcard⟩ := exists_threeAPFree_card_eq_capNumber m n
  by_contra hge
  obtain ⟨B, hBA, hBcard⟩ := exists_subset_card_eq (by omega : k ≤ A.card)
  exact h B hBcard (hA.mono (Finset.coe_subset.mpr hBA))

/-- Trivial volume upper bound: `capNumber m n ≤ m ^ n`. -/
theorem capNumber_le_pow (m n : ℕ) [NeZero m] : capNumber m n ≤ m ^ n := by
  have hle := addRothNumber_le (Finset.univ : Finset (Fin n → ZMod m))
  have hcard : (Finset.univ : Finset (Fin n → ZMod m)).card = m ^ n := by simp [ZMod.card]
  exact hle.trans hcard.le

/-- Every nonempty module `Fin n → ZMod m` contains `{0}`, so `1 ≤ capNumber m n`. -/
theorem one_le_capNumber (m n : ℕ) [NeZero m] : 1 ≤ capNumber m n := by
  have h0 : ThreeAPFree (({0} : Finset (Fin n → ZMod m)) : Set (Fin n → ZMod m)) := by
    rw [coe_singleton]
    exact threeAPFree_singleton 0
  simpa using card_le_capNumber h0

/-- `capNumber m n` is strictly positive for all `m` (`[NeZero m]`) and `n`. -/
theorem capNumber_pos (m n : ℕ) [NeZero m] : 0 < capNumber m n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_capNumber m n)

/-- In dimension `0`, the ambient space `Fin 0 → ZMod m` is a singleton, so `capNumber m 0 = 1`. -/
@[scoped simp]
theorem capNumber_zero_right (m : ℕ) [NeZero m] : capNumber m 0 = 1 :=
  le_antisymm (by simpa using capNumber_le_pow m 0) (one_le_capNumber m 0)

/-- Over the trivial ring `ZMod 1`, `capNumber 1 n = 1` in every dimension `n`. -/
@[scoped simp]
theorem capNumber_one_left (n : ℕ) : capNumber 1 n = 1 :=
  le_antisymm (by simpa using capNumber_le_pow 1 n) (one_le_capNumber 1 n)

/-- For every modulus `m ≥ 3` and positive dimension `n ≥ 1`, `capNumber m n < m ^ n`. -/
theorem capNumber_lt_pow {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 1 ≤ n) :
    capNumber m n < m ^ n := by
  refine lt_of_le_of_ne (capNumber_le_pow m n) fun heq ↦ ?_
  obtain ⟨A, hA, hcard⟩ := exists_threeAPFree_card_eq_capNumber m n
  have huniv_card : (Finset.univ : Finset (Fin n → ZMod m)).card = m ^ n := by simp [ZMod.card]
  have hAuniv : A = Finset.univ := eq_univ_of_card A (hcard.trans (heq.trans huniv_card.symm))
  let i₀ : Fin n := ⟨0, hn⟩
  let a : Fin n → ZMod m := 0
  let b : Fin n → ZMod m := fun i ↦ if i = i₀ then 1 else 0
  let c : Fin n → ZMod m := fun i ↦ if i = i₀ then 2 else 0
  have hap : a + c = b + b := by
    funext i
    simp only [a, b, c, Pi.zero_apply, Pi.add_apply, zero_add]
    split_ifs
    · exact (one_add_one_eq_two (R := ZMod m)).symm
    · simp
  have hab : a = b := hA (by simp [hAuniv]) (by simp [hAuniv]) (by simp [hAuniv]) hap
  have h01 : (0 : ZMod m) = 1 := by simpa [a, b, i₀] using congr_fun hab i₀
  have hval := congrArg ZMod.val h01
  rw [ZMod.val_zero, ZMod.val_one'' (by omega : m ≠ 1)] at hval
  exact Nat.zero_ne_one hval

end CapNumberBasics

/-! ### Coordinate-slice submultiplicativity, product supermultiplicativity, and cap density -/

section CapBoundsAndDensity

/-- Coordinate-zero hyperplane slice `{y : Fin n → ZMod m | Fin.cons c y ∈ A}` of a subset
`A ⊆ Fin (n + 1) → ZMod m` at fiber value `c : ZMod m`. -/
def coordZeroSlice {m n : ℕ} [NeZero m]
    (A : Finset (Fin (n + 1) → ZMod m)) (c : ZMod m) : Finset (Fin n → ZMod m) :=
  Finset.univ.filter (fun y : Fin n → ZMod m ↦ Fin.cons c y ∈ A)

/-- Membership in `coordZeroSlice A c` holds if and only if `Fin.cons c y ∈ A`. -/
@[scoped simp]
theorem mem_coordZeroSlice {m n : ℕ} [NeZero m]
    {A : Finset (Fin (n + 1) → ZMod m)} {c : ZMod m} {y : Fin n → ZMod m} :
    y ∈ coordZeroSlice A c ↔ Fin.cons c y ∈ A := by
  simp [coordZeroSlice]

/-- Every coordinate-zero hyperplane slice of a `ThreeAPFree` set in `Fin (n + 1) → ZMod m` is
`ThreeAPFree` in `Fin n → ZMod m`. -/
theorem threeAPFree_coordZeroSlice {m n : ℕ} [NeZero m]
    {A : Finset (Fin (n + 1) → ZMod m)}
    (hA : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m))) (c : ZMod m) :
    ThreeAPFree ((coordZeroSlice A c : Finset (Fin n → ZMod m)) : Set (Fin n → ZMod m)) := by
  intro y₁ hy₁ y₂ hy₂ y₃ hy₃ hy
  have hcons_ap :
      (Fin.cons c y₁ : Fin (n + 1) → ZMod m) + (Fin.cons c y₃ : Fin (n + 1) → ZMod m) =
        (Fin.cons c y₂ : Fin (n + 1) → ZMod m) + (Fin.cons c y₂ : Fin (n + 1) → ZMod m) := by
    funext k
    refine Fin.cases (by simp) (fun i ↦ ?_) k
    simpa only [Pi.add_apply, Fin.cons_succ] using congr_fun hy i
  have hcons_eq :
      (Fin.cons c y₁ : Fin (n + 1) → ZMod m) = (Fin.cons c y₂ : Fin (n + 1) → ZMod m) :=
    hA (mem_coordZeroSlice.mp hy₁) (mem_coordZeroSlice.mp hy₂) (mem_coordZeroSlice.mp hy₃) hcons_ap
  funext i
  simpa only [Fin.cons_succ] using congr_fun hcons_eq i.succ

/-- Fiberwise decomposition of the cardinality of `A ⊆ Fin (n + 1) → ZMod m` across its `m`
coordinate-zero hyperplane slices. -/
theorem card_eq_sum_card_coordZeroSlice {m n : ℕ} [NeZero m]
    (A : Finset (Fin (n + 1) → ZMod m)) :
    A.card = ∑ c : ZMod m, (coordZeroSlice A c).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin (n + 1) → ZMod m ↦ x 0)
    (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun c _ ↦ card_bij (fun x _ ↦ Fin.tail x) ?_ ?_ ?_
  · intro x hx
    rcases mem_filter.mp hx with ⟨hxA, hx0⟩
    rwa [mem_coordZeroSlice, ← hx0, Fin.cons_self_tail]
  · intro x₁ hx₁ x₂ hx₂ htail
    rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂,
      (mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2, htail]
  · intro y hy
    exact ⟨Fin.cons c y, mem_filter.mpr ⟨mem_coordZeroSlice.mp hy, rfl⟩, by simp⟩

/-- Coordinate-slice upper bound: `capNumber m (n + 1) ≤ m * capNumber m n`. -/
theorem capNumber_succ_le (m n : ℕ) [NeZero m] :
    capNumber m (n + 1) ≤ m * capNumber m n := by
  obtain ⟨A, hA, hcard⟩ := exists_threeAPFree_card_eq_capNumber m (n + 1)
  rw [← hcard, card_eq_sum_card_coordZeroSlice A]
  have hsum := sum_le_sum (s := (Finset.univ : Finset (ZMod m)))
    (fun c _ ↦ card_le_capNumber (threeAPFree_coordZeroSlice hA c))
  have hconst : (∑ _c : ZMod m, capNumber m n) = m * capNumber m n := by simp [ZMod.card]
  exact hsum.trans hconst.le

/-- Iterated coordinate-slice upper bound: `capNumber m (n + d) ≤ m ^ d * capNumber m n`. -/
theorem capNumber_add_le_pow_mul (m n d : ℕ) [NeZero m] :
    capNumber m (n + d) ≤ m ^ d * capNumber m n := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : capNumber m (n + (k + 1)) = capNumber m ((n + k) + 1) := by ring_nf
    rw [h1]
    have hpow : m * (m ^ k * capNumber m n) = m ^ (k + 1) * capNumber m n := by ring
    exact le_trans (capNumber_succ_le m (n + k)) ((Nat.mul_le_mul_left m ih).trans hpow.le)

/-- **Product supermultiplicativity of cap numbers**: for every modulus `m` (`[NeZero m]`) and
dimensions `n₁, n₂ : ℕ`, we have `capNumber m n₁ * capNumber m n₂ ≤ capNumber m (n₁ + n₂)`. -/
theorem capNumber_mul_le_capNumber_add (m n₁ n₂ : ℕ) [NeZero m] :
    capNumber m n₁ * capNumber m n₂ ≤ capNumber m (n₁ + n₂) := by
  rw [capNumber_def m (n₁ + n₂), addRothNumber_univ_congr (finAddPiAddEquiv (ZMod m) n₁ n₂)]
  exact le_addRothNumber_product _ _

/-- Dimension monotonicity of `capNumber m`: `n₁ ≤ n₂ → capNumber m n₁ ≤ capNumber m n₂`. -/
theorem capNumber_mono (m : ℕ) [NeZero m] : Monotone (fun n ↦ capNumber m n) := by
  intro n₁ n₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 := Nat.mul_le_mul_left (capNumber m n₁) (one_le_capNumber m d)
  simpa using le_trans h1 (capNumber_mul_le_capNumber_add m n₁ d)

/-- Tensor-power lower bound: `(capNumber m n) ^ k ≤ capNumber m (n * k)`. -/
theorem capNumber_pow_le_capNumber_mul (m n k : ℕ) [NeZero m] :
    (capNumber m n) ^ k ≤ capNumber m (n * k) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_succ]
    exact le_trans (Nat.mul_le_mul_right (capNumber m n) ih)
      (capNumber_mul_le_capNumber_add m (n * j) n)

/-- One-dimensional tensor-power lower bound: `(capNumber m 1) ^ n ≤ capNumber m n`. -/
theorem capNumber_one_pow_le (m n : ℕ) [NeZero m] :
    (capNumber m 1) ^ n ≤ capNumber m n := by
  simpa using capNumber_pow_le_capNumber_mul m 1 n

/-- The extremal cap density `capDensity m n = capNumber m n / m ^ n` in `Fin n → ZMod m`. -/
noncomputable def capDensity (m n : ℕ) [NeZero m] : ℝ :=
  (capNumber m n : ℝ) / ((m : ℝ) ^ n)

/-- Unfolding identity for `capDensity m n`. -/
theorem capDensity_def (m n : ℕ) [NeZero m] :
    capDensity m n = (capNumber m n : ℝ) / ((m : ℝ) ^ n) := rfl

/-- At dimension `0`, `capDensity m 0 = 1`. -/
@[scoped simp]
theorem capDensity_zero (m : ℕ) [NeZero m] : capDensity m 0 = 1 := by
  rw [capDensity_def, capNumber_zero_right]
  simp

/-- `capDensity m n` is strictly positive in every dimension `n`. -/
theorem capDensity_pos (m n : ℕ) [NeZero m] : 0 < capDensity m n := by
  rw [capDensity_def]
  have hnum : (0 : ℝ) < (capNumber m n : ℝ) := by exact_mod_cast capNumber_pos m n
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  exact div_pos hnum (pow_pos hm_pos n)

/-- `capDensity m n` is bounded above by `1`. -/
theorem capDensity_le_one (m n : ℕ) [NeZero m] : capDensity m n ≤ 1 := by
  rw [capDensity_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [div_le_one (pow_pos hm_pos n)]
  exact_mod_cast capNumber_le_pow m n

/-- `capDensity m` is antitone in the dimension `n`: slicing forces
`capDensity m (n + 1) ≤ capDensity m n`. -/
theorem capDensity_antitone (m : ℕ) [NeZero m] : Antitone (fun n ↦ capDensity m n) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [capDensity_def, capDensity_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm_pos n
  rw [div_le_div_iff₀ (pow_pos hm_pos (n + 1)) hpow_pos]
  have hslice : (capNumber m (n + 1) : ℝ) ≤ (m : ℝ) * (capNumber m n : ℝ) := by
    exact_mod_cast capNumber_succ_le m n
  have hcalc : ((m : ℝ) * (capNumber m n : ℝ)) * (m : ℝ) ^ n =
      (capNumber m n : ℝ) * (m : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    ring
  exact (mul_le_mul_of_nonneg_right hslice hpow_pos.le).trans hcalc.le

/-- Supermultiplicativity of `capDensity m`:
`capDensity m n₁ * capDensity m n₂ ≤ capDensity m (n₁ + n₂)`. -/
theorem capDensity_mul_le_capDensity_add (m n₁ n₂ : ℕ) [NeZero m] :
    capDensity m n₁ * capDensity m n₂ ≤ capDensity m (n₁ + n₂) := by
  rw [capDensity_def, capDensity_def, capDensity_def, div_mul_div_comm, ← pow_add]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine div_le_div_of_nonneg_right ?_ (pow_pos hm_pos (n₁ + n₂)).le
  exact_mod_cast capNumber_mul_le_capNumber_add m n₁ n₂

end CapBoundsAndDensity

/-! ### Characteristic-two collapse (`m = 2`) and no-carry `{0, 1}` binary cubes (`3 ≤ m`) -/

section ModulusTwoAndBinaryCube

/-- Over `ZMod 2`, every element satisfies `x + x = 0`, hence any `ThreeAPFree` subset of
`Fin n → ZMod 2` has at most one element (`a + a = 0 = b + b` forces `a = b`). -/
theorem subsingleton_of_threeAPFree_zmod_two {n : ℕ}
    {A : Set (Fin n → ZMod 2)} (hA : ThreeAPFree A) :
    A.Subsingleton := by
  intro a ha b hb
  have hdouble : ∀ x : Fin n → ZMod 2, x + x = 0 := by
    intro x
    funext i
    change x i + x i = 0
    exact CharTwo.add_self_eq_zero (x i)
  have hap : a + a = b + b := by
    rw [hdouble a, hdouble b]
  exact hA ha hb ha hap

/-- Sharpness of `3 ≤ m` (and odd-modulus hypotheses): `capNumber 2 n = 1` for every dimension
`n : ℕ`. -/
@[scoped simp]
theorem capNumber_two_left (n : ℕ) :
    capNumber 2 n = 1 := by
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_threeAPFree_card_eq_capNumber 2 n
    rw [← hcard]
    exact Finset.card_le_one.mpr (fun a ha b hb ↦
      subsingleton_of_threeAPFree_zmod_two hA ha hb)
  · exact one_le_capNumber 2 n

/-- No-wraparound lifting from `ℕ` to `ZMod m`: if `S ⊆ ℕ` is `ThreeAPFree` and every `x ∈ S`
satisfies `2 * x < m`, then its image in `ZMod m` is `ThreeAPFree`. -/
theorem threeAPFree_natCast_image_zmod {m : ℕ} {S : Finset ℕ}
    (hS : ThreeAPFree (S : Set ℕ)) (hbound : ∀ x ∈ S, 2 * x < m) :
    ThreeAPFree ((S.image (Nat.cast : ℕ → ZMod m) : Finset (ZMod m)) : Set (ZMod m)) := by
  intro x hx y hy z hz hxyz
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases mem_image.mp hy with ⟨b, hb, rfl⟩
  rcases mem_image.mp hz with ⟨c, hc, rfl⟩
  have ha_bound : 2 * a < m := hbound a ha
  have hb_bound : 2 * b < m := hbound b hb
  have hc_bound : 2 * c < m := hbound c hc
  have hac_lt : a + c < m := by omega
  have hbb_lt : b + b < m := by omega
  have hcast : ((a + c : ℕ) : ZMod m) = ((b + b : ℕ) : ZMod m) := by
    simpa only [Nat.cast_add] using hxyz
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hac_lt, ZMod.val_natCast_of_lt hbb_lt] at hval
  exact congrArg Nat.cast (hS ha hb hc hval)

/-- Lower bound relating `capNumber m 1` to the integer Roth number
`rothNumberNat ((m + 1) / 2)`. -/
theorem rothNumberNat_half_le_capNumber_one (m : ℕ) [NeZero m] :
    rothNumberNat ((m + 1) / 2) ≤ capNumber m 1 := by
  obtain ⟨S, hSrange, hScard, hS⟩ := rothNumberNat_spec ((m + 1) / 2)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hbound : ∀ x ∈ S, 2 * x < m := by
    intro x hx
    have hxlt : x < (m + 1) / 2 := mem_range.mp (hSrange hx)
    omega
  have himg_ap :
      ThreeAPFree ((S.image (Nat.cast : ℕ → ZMod m) : Finset (ZMod m)) : Set (ZMod m)) :=
    threeAPFree_natCast_image_zmod hS hbound
  have hinj : (S : Set ℕ).InjOn (Nat.cast : ℕ → ZMod m) := by
    intro a ha b hb hab
    have hal : a < m := by
      have := hbound a ha
      omega
    have hbl : b < m := by
      have := hbound b hb
      omega
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at hval
  let e1 : ZMod m ≃+ (Fin 1 → ZMod m) :=
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ rfl
      map_add' := fun _ _ ↦ rfl }
  let A : Finset (Fin 1 → ZMod m) :=
    (S.image (Nat.cast : ℕ → ZMod m)).map e1.toEmbedding
  have hA : ThreeAPFree (A : Set (Fin 1 → ZMod m)) :=
    (threeAPFree_map_addEquiv e1 _).mpr himg_ap
  have hAcard : A.card = rothNumberNat ((m + 1) / 2) := by
    rw [card_map, card_image_of_injOn hinj, hScard]
  rw [← hAcard]
  exact card_le_capNumber hA

/-- For every modulus `m ≥ 3`, `{0, 1} ⊆ ZMod m` is `ThreeAPFree` with no modular carry. -/
theorem threeAPFree_zero_one_zmod {m : ℕ} (hm : 3 ≤ m) :
    ThreeAPFree (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
  have hS : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc habc
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb hc
    omega
  have hbound : ∀ x ∈ ({0, 1} : Finset ℕ), 2 * x < m := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    omega
  have himg := threeAPFree_natCast_image_zmod (m := m) hS hbound
  have heq : (({0, 1} : Finset ℕ).image (Nat.cast : ℕ → ZMod m)) = ({0, 1} : Finset (ZMod m)) := by
    ext z
    simp
  rwa [heq] at himg

/-- The binary hypercube `{0, 1} ^ n` embedded inside `Fin n → ZMod m`. -/
def binaryCube (m n : ℕ) : Finset (Fin n → ZMod m) :=
  Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset (ZMod m)))

/-- Membership characterization for `binaryCube m n`. -/
@[scoped simp]
theorem mem_binaryCube {m n : ℕ} {x : Fin n → ZMod m} :
    x ∈ binaryCube m n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  simp [binaryCube]

/-- For every modulus `m ≥ 3`, `binaryCube m n` has cardinality `2 ^ n`. -/
theorem card_binaryCube {m : ℕ} (n : ℕ) (hm : 3 ≤ m) :
    (binaryCube m n).card = 2 ^ n := by
  rw [binaryCube, Fintype.card_piFinset_const]
  have h01 : (0 : ZMod m) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    have hm1 : 1 < m := by omega
    rw [ZMod.val_zero, ZMod.val_one'' hm1.ne'] at hv
    exact Nat.zero_ne_one hv
  rw [card_pair h01]

/-- For every modulus `m ≥ 3` and dimension `n : ℕ`, the binary hypercube `binaryCube m n` is
`ThreeAPFree` in `Fin n → ZMod m`. -/
theorem threeAPFree_binaryCube {m : ℕ} (n : ℕ) (hm : 3 ≤ m) :
    ThreeAPFree ((binaryCube m n : Finset (Fin n → ZMod m)) : Set (Fin n → ZMod m)) := by
  have h01 := threeAPFree_zero_one_zmod hm
  intro a ha b hb c hc habc
  funext i
  have hai : a i ∈ (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    simpa using (mem_binaryCube.mp ha) i
  have hbi : b i ∈ (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    simpa using (mem_binaryCube.mp hb) i
  have hci : c i ∈ (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
    simpa using (mem_binaryCube.mp hc) i
  exact h01 hai hbi hci (congr_fun habc i)

/-- For every modulus `m ≥ 3`, `2 ≤ capNumber m 1`. -/
theorem two_le_capNumber_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    2 ≤ capNumber m 1 := by
  have hle := card_le_capNumber (threeAPFree_binaryCube 1 hm)
  rw [card_binaryCube 1 hm, pow_one] at hle
  exact hle

/-- Exponential binary-cube lower bound: for every modulus `m ≥ 3` and dimension `n : ℕ`,
`2 ^ n ≤ capNumber m n`. -/
theorem two_pow_le_capNumber {m : ℕ} (n : ℕ) [NeZero m] (hm : 3 ≤ m) :
    2 ^ n ≤ capNumber m n := by
  have hle := card_le_capNumber (threeAPFree_binaryCube n hm)
  rwa [card_binaryCube n hm] at hle

end ModulusTwoAndBinaryCube

/-! ### Exact low-dimensional ternary cap values (`m = 3`) and the 9-point paraboloid cap -/

section TernaryCapGeometry

private lemma mul_self_eq_one_zmod3 {a : ZMod 3} (ha : a ≠ 0) : a * a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · decide
  · decide

private lemma add_self_eq_neg_zmod3 (a : ZMod 3) : a + a = -a := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc
    a + a = (3 : ZMod 3) * a - a := by ring
    _ = 0 * a - a := by rw [h3]
    _ = -a := by ring

private lemma eq_zero_of_sq_add_sq_eq_zero_zmod3 {u v : ZMod 3} (h : u ^ 2 + v ^ 2 = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hu : u = 0
  · refine ⟨hu, ?_⟩
    by_cases hv : v = 0
    · exact hv
    · have hv2 : v ^ 2 = 1 := sq v ▸ mul_self_eq_one_zmod3 hv
      rw [hu, hv2] at h
      exact absurd h (by decide)
  · exfalso
    have hu2 : u ^ 2 = 1 := sq u ▸ mul_self_eq_one_zmod3 hu
    by_cases hv : v = 0
    · rw [hu2, hv] at h
      exact (by decide : (1 : ZMod 3) + 0 ^ 2 ≠ 0) h
    · have hv2 : v ^ 2 = 1 := sq v ▸ mul_self_eq_one_zmod3 hv
      rw [hu2, hv2] at h
      exact (by decide : (1 : ZMod 3) + 1 ≠ 0) h

/-- Symmetric zero-sum characterization of `ThreeAPFree` over `ZMod 3`: a subset
`A ⊆ Fin n → ZMod 3` is `ThreeAPFree` if and only if `x + y + z = 0` in `A` forces
`x = y` and `y = z`. -/
theorem threeAPFree_zmod_three_iff {n : ℕ} {A : Set (Fin n → ZMod 3)} :
    ThreeAPFree A ↔
      ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃z⦄, z ∈ A → x + y + z = 0 → x = y ∧ y = z := by
  constructor
  · intro hA x hx y hy z hz hsum
    have hap : x + z = y + y := by
      funext i
      have hi : x i + y i + z i = 0 := congr_fun hsum i
      change x i + z i = y i + y i
      rw [add_self_eq_neg_zmod3 (y i)]
      calc
        x i + z i = (x i + y i + z i) - y i := by ring
        _ = 0 - y i := by rw [hi]
        _ = -y i := by ring
    have hxy : x = y := hA hx hy hz hap
    refine ⟨hxy, ?_⟩
    rw [hxy] at hap
    exact (add_left_cancel hap).symm
  · intro h x hx y hy z hz hap
    have hsum : x + y + z = 0 := by
      funext i
      have hi : x i + z i = y i + y i := congr_fun hap i
      change x i + y i + z i = 0
      calc
        x i + y i + z i = (x i + z i) + y i := by ring
        _ = (y i + y i) + y i := by rw [hi]
        _ = -(y i) + y i := by rw [add_self_eq_neg_zmod3 (y i)]
        _ = 0 := neg_add_cancel (y i)
    exact (h hx hy hz hsum).1

/-- Exact ternary cap number in dimension `0`: `capNumber 3 0 = 1`. -/
@[scoped simp]
theorem capNumber_three_zero : capNumber 3 0 = 1 :=
  capNumber_zero_right 3

/-- Exact ternary cap number in dimension `1`: `capNumber 3 1 = 2`. -/
@[scoped simp]
theorem capNumber_three_one : capNumber 3 1 = 2 := by
  have hlow : 2 ≤ capNumber 3 1 := two_le_capNumber_one (by norm_num)
  have hlt : capNumber 3 1 < 3 ^ 1 := capNumber_lt_pow (by norm_num) (by norm_num)
  omega

private lemma exists_addEquiv_prod_zmod3_of_ne_zero {v : ZMod 3 × ZMod 3} (hv : v ≠ 0) :
    ∃ φ : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3), φ (1, 0) = v := by
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext hv1 h2)
    have hsq2 : v.2 * v.2 = 1 := mul_self_eq_one_zmod3 hv2
    refine ⟨?_, ?_⟩
    · exact
        { toFun := fun p ↦ (p.2, p.1 * v.2)
          invFun := fun q ↦ (q.2 * v.2, q.1)
          left_inv := fun p ↦ by
            ext
            · calc
                p.1 * v.2 * v.2 = p.1 * (v.2 * v.2) := by ring
                _ = p.1 * 1 := by rw [hsq2]
                _ = p.1 := mul_one p.1
            · rfl
          right_inv := fun q ↦ by
            ext
            · rfl
            · calc
                q.2 * v.2 * v.2 = q.2 * (v.2 * v.2) := by ring
                _ = q.2 * 1 := by rw [hsq2]
                _ = q.2 := mul_one q.2
          map_add' := fun p q ↦ by
            ext
            · rfl
            · dsimp only [Prod.fst_add, Prod.snd_add]
              ring }
    · exact Prod.ext hv1.symm (one_mul v.2)
  · have hsq1 : v.1 * v.1 = 1 := mul_self_eq_one_zmod3 hv1
    refine ⟨?_, ?_⟩
    · exact
        { toFun := fun p ↦ (p.1 * v.1, p.1 * v.2 + p.2)
          invFun := fun q ↦ (q.1 * v.1, q.2 - q.1 * v.1 * v.2)
          left_inv := fun p ↦ by
            ext
            · calc
                p.1 * v.1 * v.1 = p.1 * (v.1 * v.1) := by ring
                _ = p.1 * 1 := by rw [hsq1]
                _ = p.1 := mul_one p.1
            · calc
                p.1 * v.2 + p.2 - p.1 * v.1 * v.1 * v.2 =
                    p.2 + p.1 * v.2 * (1 - v.1 * v.1) := by ring
                _ = p.2 + p.1 * v.2 * (1 - 1) := by rw [hsq1]
                _ = p.2 := by ring
          right_inv := fun q ↦ by
            ext
            · calc
                q.1 * v.1 * v.1 = q.1 * (v.1 * v.1) := by ring
                _ = q.1 * 1 := by rw [hsq1]
                _ = q.1 := mul_one q.1
            · dsimp only
              ring
          map_add' := fun p q ↦ by
            ext
            · dsimp only [Prod.fst_add]
              ring
            · dsimp only [Prod.fst_add, Prod.snd_add]
              ring }
    · ext
      · exact one_mul v.1
      · change 1 * v.2 + 0 = v.2
        ring

private lemma row_card_le_one_of_normalizedCap {T : Finset (ZMod 3 × ZMod 3)}
    (hT : ThreeAPFree (T : Set (ZMod 3 × ZMod 3)))
    (h00 : ((0 : ZMod 3), (0 : ZMod 3)) ∈ T)
    (h10 : ((1 : ZMod 3), (0 : ZMod 3)) ∈ T)
    {y : ZMod 3} (hy : y ≠ 0)
    (hne : (Finset.univ.filter (fun x : ZMod 3 ↦ (x, y + y) ∈ T)).Nonempty) :
    (Finset.univ.filter (fun x : ZMod 3 ↦ (x, y) ∈ T)).card ≤ 1 := by
  rcases hne with ⟨x, hx⟩
  have hxT : (x, y + y) ∈ (T : Set (ZMod 3 × ZMod 3)) := (mem_filter.mp hx).2
  have hnotA : -x ∉ Finset.univ.filter (fun u : ZMod 3 ↦ (u, y) ∈ T) := by
    intro hm
    have hmT : (-x, y) ∈ (T : Set (ZMod 3 × ZMod 3)) := (mem_filter.mp hm).2
    have hap : ((0 : ZMod 3), (0 : ZMod 3)) + (x, y + y) = (-x, y) + (-x, y) := by
      ext
      · dsimp only [Prod.fst_add]
        rw [add_self_eq_neg_zmod3 (-x), neg_neg, zero_add]
      · simp
    exact hy (congrArg Prod.snd (hT h00 hmT hxT hap)).symm
  have hnotB : -(1 + x) ∉ Finset.univ.filter (fun u : ZMod 3 ↦ (u, y) ∈ T) := by
    intro hm
    have hmT : (-(1 + x), y) ∈ (T : Set (ZMod 3 × ZMod 3)) := (mem_filter.mp hm).2
    have hap : ((1 : ZMod 3), (0 : ZMod 3)) + (x, y + y) = (-(1 + x), y) + (-(1 + x), y) := by
      ext
      · dsimp only [Prod.fst_add]
        rw [add_self_eq_neg_zmod3 (-(1 + x)), neg_neg]
      · simp
    exact hy (congrArg Prod.snd (hT h10 hmT hxT hap)).symm
  have hneAB : (-x : ZMod 3) ≠ -(1 + x) := by
    intro heq
    have h1 : x = 1 + x := neg_injective heq
    have h01 : (0 : ZMod 3) = 1 := by
      calc
        (0 : ZMod 3) = x - x := (sub_self x).symm
        _ = (1 + x) - x := by nth_rw 1 [h1]
        _ = 1 := add_sub_cancel_right 1 x
    exact (by decide : (0 : ZMod 3) ≠ 1) h01
  have hdisj :
      Disjoint (Finset.univ.filter (fun u : ZMod 3 ↦ (u, y) ∈ T))
        ({-x, -(1 + x)} : Finset (ZMod 3)) := by
    rw [disjoint_insert_right, disjoint_singleton_right]
    exact ⟨hnotA, hnotB⟩
  have hunion := card_union_of_disjoint hdisj
  have hle3 :
      (Finset.univ.filter (fun u : ZMod 3 ↦ (u, y) ∈ T) ∪ {-x, -(1 + x)}).card ≤ 3 :=
    (card_le_univ _).trans (by simp [ZMod.card])
  rw [hunion, card_pair hneAB] at hle3
  omega

/-- Every `ThreeAPFree` subset of the ternary affine plane `Fin 2 → ZMod 3` has cardinality at
most `4`. -/
theorem card_le_four_of_threeAPFree_fin2_zmod3
    {A : Finset (Fin 2 → ZMod 3)} (hA : ThreeAPFree (A : Set (Fin 2 → ZMod 3))) :
    A.card ≤ 4 := by
  let e2 : (Fin 2 → ZMod 3) ≃+ ZMod 3 × ZMod 3 :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ funext fun i ↦ by
        fin_cases i
        · rfl
        · rfl
      right_inv := fun p ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ rfl }
  let S : Finset (ZMod 3 × ZMod 3) := A.map e2.toEmbedding
  have hS : ThreeAPFree (S : Set (ZMod 3 × ZMod 3)) :=
    (threeAPFree_map_addEquiv e2 A).mpr hA
  rw [← card_map e2.toEmbedding]
  change S.card ≤ 4
  by_cases hle1 : S.card ≤ 1
  · omega
  · obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < S.card)
    let S₁ : Finset (ZMod 3 × ZMod 3) := S.map (addLeftEmbedding (-p))
    have hS₁ : ThreeAPFree (S₁ : Set (ZMod 3 × ZMod 3)) := by
      rw [coe_map]
      exact hS.vadd_set
    have hv_ne : -p + q ≠ 0 := fun hz ↦ hpq (neg_add_eq_zero.mp hz)
    obtain ⟨φ, hφ⟩ := exists_addEquiv_prod_zmod3_of_ne_zero hv_ne
    let T : Finset (ZMod 3 × ZMod 3) := S₁.map φ.symm.toEmbedding
    have hTcard : T.card = S.card := (card_map _).trans (card_map _)
    have hT : ThreeAPFree (T : Set (ZMod 3 × ZMod 3)) :=
      (threeAPFree_map_addEquiv φ.symm S₁).mpr hS₁
    have h00 : ((0 : ZMod 3), (0 : ZMod 3)) ∈ T :=
      mem_map.mpr ⟨0, mem_map.mpr ⟨p, hp, neg_add_cancel p⟩, map_zero φ.symm⟩
    have h10 : ((1 : ZMod 3), (0 : ZMod 3)) ∈ T :=
      mem_map.mpr ⟨-p + q, mem_map_of_mem _ hq, by simpa using congrArg φ.symm hφ.symm⟩
    let row : ZMod 3 → Finset (ZMod 3) :=
      fun y ↦ Finset.univ.filter (fun x ↦ (x, y) ∈ T)
    have hrow_sum : T.card = (row 0).card + (row 1).card + (row 2).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
      have hbij : ∀ y : ZMod 3, (T.filter (fun u ↦ u.2 = y)).card = (row y).card := by
        intro y
        refine card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
        · intro u hu
          rcases mem_filter.mp hu with ⟨huT, huy⟩
          simp only [row, mem_filter, mem_univ, true_and]
          rwa [← huy]
        · intro u₁ hu₁ u₂ hu₂ hf
          exact Prod.ext hf ((mem_filter.mp hu₁).2.trans (mem_filter.mp hu₂).2.symm)
        · intro x hx
          exact ⟨(x, y), mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩
      have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [huniv3]
      simp only [sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
        sum_pair (by decide : (1 : ZMod 3) ≠ 2), hbij]
      ring
    have hrow_le_two : ∀ y : ZMod 3, (row y).card ≤ 2 := by
      intro y
      by_contra hgt2
      have hcard3 : (Finset.univ : Finset (ZMod 3)).card = 3 := by simp [ZMod.card]
      have hle3 : (row y).card ≤ 3 := (card_le_univ _).trans hcard3.le
      have huniv : row y = Finset.univ :=
        eq_univ_of_card _ ((by omega : (row y).card = 3).trans hcard3.symm)
      have hm0 : ((0 : ZMod 3), y) ∈ (T : Set (ZMod 3 × ZMod 3)) :=
        (mem_filter.mp (by simp [huniv] : (0 : ZMod 3) ∈ row y)).2
      have hm1 : ((1 : ZMod 3), y) ∈ (T : Set (ZMod 3 × ZMod 3)) :=
        (mem_filter.mp (by simp [huniv] : (1 : ZMod 3) ∈ row y)).2
      have hm2 : ((2 : ZMod 3), y) ∈ (T : Set (ZMod 3 × ZMod 3)) :=
        (mem_filter.mp (by simp [huniv] : (2 : ZMod 3) ∈ row y)).2
      have hap : ((0 : ZMod 3), y) + ((2 : ZMod 3), y) =
          ((1 : ZMod 3), y) + ((1 : ZMod 3), y) :=
        Prod.ext (by decide : (0 : ZMod 3) + 2 = 1 + 1) rfl
      exact (by decide : (0 : ZMod 3) ≠ 1) (congrArg Prod.fst (hT hm0 hm1 hm2 hap))
    have hrow12 : (row 1).card + (row 2).card ≤ 2 := by
      rcases (row 2).eq_empty_or_nonempty with h2e | h2ne
      · rw [h2e, card_empty]
        have := hrow_le_two 1
        omega
      · rcases (row 1).eq_empty_or_nonempty with h1e | h1ne
        · rw [h1e, card_empty]
          have := hrow_le_two 2
          omega
        · have hr1 : (row 1).card ≤ 1 :=
            row_card_le_one_of_normalizedCap hT h00 h10 (by decide : (1 : ZMod 3) ≠ 0) h2ne
          have h22 : (2 : ZMod 3) + 2 = 1 := by decide
          have hr2 : (row 2).card ≤ 1 :=
            row_card_le_one_of_normalizedCap hT h00 h10 (by decide : (2 : ZMod 3) ≠ 0)
              (h22.symm ▸ h1ne)
          omega
    have hr0 := hrow_le_two 0
    omega

/-- Exact ternary cap number in dimension `2` (the affine plane `AG(2, 3)`):
`capNumber 3 2 = 4`. -/
@[scoped simp]
theorem capNumber_three_two : capNumber 3 2 = 4 := by
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_threeAPFree_card_eq_capNumber 3 2
    rw [← hcard]
    exact card_le_four_of_threeAPFree_fin2_zmod3 hA
  · simpa using two_pow_le_capNumber (m := 3) 2 (by norm_num)

/-- Coordinate map `(x, y) ↦ (x, y, x ^ 2 + y ^ 2)` of the anisotropic paraboloid in
`Fin 3 → ZMod 3`. -/
def paraboloidVec (p : ZMod 3 × ZMod 3) (i : Fin 3) : ZMod 3 :=
  if i = 0 then p.1 else if i = 1 then p.2 else p.1 ^ 2 + p.2 ^ 2

/-- Anisotropic paraboloid embedding `(x, y) ↦ (x, y, x ^ 2 + y ^ 2)` into `Fin 3 → ZMod 3`. -/
def paraboloidEmbedding : ZMod 3 × ZMod 3 ↪ (Fin 3 → ZMod 3) where
  toFun := paraboloidVec
  inj' p q hpq := by
    have h0 : p.1 = q.1 := by simpa [paraboloidVec] using congr_fun hpq 0
    have h1 : p.2 = q.2 := by simpa [paraboloidVec] using congr_fun hpq 1
    exact Prod.ext h0 h1

/-- Explicit 9-point cap set in `Fin 3 → ZMod 3` given by the affine paraboloid
`{(x, y, x ^ 2 + y ^ 2) | x, y ∈ ZMod 3}` (Pellegrino 1971). -/
def paraboloidCap : Finset (Fin 3 → ZMod 3) :=
  (Finset.univ : Finset (ZMod 3 × ZMod 3)).map paraboloidEmbedding

/-- The paraboloid cap in `Fin 3 → ZMod 3` has exact cardinality `9`. -/
@[scoped simp]
theorem card_paraboloidCap : paraboloidCap.card = 9 := by
  rw [paraboloidCap, card_map]
  simp [ZMod.card]

/-- The 9-point paraboloid `paraboloidCap` is `ThreeAPFree` in `Fin 3 → ZMod 3`. -/
theorem threeAPFree_paraboloidCap :
    ThreeAPFree (paraboloidCap : Set (Fin 3 → ZMod 3)) := by
  intro x hx y hy z hz hxyz
  rcases mem_map.mp hx with ⟨p, _, rfl⟩
  rcases mem_map.mp hy with ⟨q, _, rfl⟩
  rcases mem_map.mp hz with ⟨r, _, rfl⟩
  have h0 : p.1 + r.1 = q.1 + q.1 := congr_fun hxyz 0
  have h1 : p.2 + r.2 = q.2 + q.2 := congr_fun hxyz 1
  have h2 : (p.1 ^ 2 + p.2 ^ 2) + (r.1 ^ 2 + r.2 ^ 2) =
      (q.1 ^ 2 + q.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2) := congr_fun hxyz 2
  have hr1 : r.1 = q.1 + q.1 - p.1 := eq_sub_of_add_eq' h0
  have hr2 : r.2 = q.2 + q.2 - p.2 := eq_sub_of_add_eq' h1
  have hdiff : 2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
    calc
      2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) =
          (p.1 ^ 2 + p.2 ^ 2 + ((q.1 + q.1 - p.1) ^ 2 + (q.2 + q.2 - p.2) ^ 2)) -
            ((q.1 ^ 2 + q.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2)) := by ring
      _ = ((p.1 ^ 2 + p.2 ^ 2) + (r.1 ^ 2 + r.2 ^ 2)) -
            ((q.1 ^ 2 + q.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2)) := by rw [← hr1, ← hr2]
      _ = 0 := sub_eq_zero.mpr h2
  have hsum_sq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by
    have hmul := congrArg (fun t : ZMod 3 ↦ (2 : ZMod 3) * t) hdiff
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    calc
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 =
          ((2 : ZMod 3) * 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rw [h22, one_mul]
      _ = (2 : ZMod 3) * (2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) := by ring
      _ = (2 : ZMod 3) * 0 := hmul
      _ = 0 := mul_zero _
  obtain ⟨hsub1, hsub2⟩ := eq_zero_of_sq_add_sq_eq_zero_zmod3 hsum_sq
  exact congrArg paraboloidEmbedding
    (Prod.ext (sub_eq_zero.mp hsub1) (sub_eq_zero.mp hsub2))

/-- Explicit lower bound `9 ≤ capNumber 3 3` in `Fin 3 → ZMod 3`. -/
theorem nine_le_capNumber_three_three : 9 ≤ capNumber 3 3 := by
  have hle := card_le_capNumber threeAPFree_paraboloidCap
  rwa [card_paraboloidCap] at hle

/-- Coordinate-slice upper bound `capNumber 3 3 ≤ 12` derived from `capNumber 3 2 = 4`. -/
theorem capNumber_three_three_le_twelve : capNumber 3 3 ≤ 12 := by
  have hslice := capNumber_succ_le 3 2
  rw [capNumber_three_two] at hslice
  exact hslice

/-- **Strict supermultiplicativity in dimension `3`**: `2 ^ 3 = 8 < 9 ≤ capNumber 3 3`, hence
`capNumber 3 1 * capNumber 3 2 < capNumber 3 3`. -/
theorem two_pow_three_lt_capNumber_three_three :
    2 ^ 3 < capNumber 3 3 ∧ capNumber 3 1 * capNumber 3 2 < capNumber 3 3 := by
  have h9 := nine_le_capNumber_three_three
  rw [capNumber_three_one, capNumber_three_two]
  omega

/-- Exponential block-power lower bound `9 ^ k ≤ capNumber 3 (3 * k)`, strictly improving upon
the binary-cube bound `2 ^ (3 * k) = 8 ^ k` for every `k ≥ 1`. -/
theorem nine_pow_le_capNumber_three_mul (k : ℕ) : 9 ^ k ≤ capNumber 3 (3 * k) :=
  le_trans (Nat.pow_le_pow_left nine_le_capNumber_three_three k)
    (capNumber_pow_le_capNumber_mul 3 3 k)

end TernaryCapGeometry

end MeshulamCapSet.OddModulusCap
