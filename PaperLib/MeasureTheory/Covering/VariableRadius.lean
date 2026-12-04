module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Variable-Radius Cupini–Fornaro Covering Theorem

On a finite-dimensional real normed space `E`, classical Besicovitch covering requires a uniform
upper bound on ball radii. In elliptic regularity and Calderón–Zygmund theory on unbounded
domains with spatially varying local scales (Cupini–Fornaro, *Differentiability results for higher
order elliptic systems*), one works instead with an unbounded positive Lipschitz radius function
`ρ : E → ℝ` satisfying `LipschitzWith κ ρ` with Lipschitz constant `κ < 1 / 2`.

This module develops the unbounded-radius Cupini–Fornaro variable-radius covering theorem under
standard Lean axioms
:

1. **Doubled-ball radius comparison**: Whenever `LipschitzWith κ ρ` and
   `y ∈ closedBall x (2 * ρ x)` (in particular `y ∈ ball x (2 * ρ x)`), the Lipschitz bound
   controls `ρ y` bilaterally by `(1 - 2 * κ) * ρ x ≤ ρ y ≤ (1 + 2 * κ) * ρ x`, with strict
   inequalities whenever `0 < κ` and `y ∈ ball x (2 * ρ x)`. Thus `ρ y` and `ρ x` are mutually
   comparable up to constants depending solely on `κ < 1 / 2`.
2. **Dyadic Besicovitch extraction and finite doubled-ball overlap**: Partitioning `E` into dyadic
   radius shells `S k = {x | 2 ^ k ≤ ρ x < 2 ^ (k + 1)}` (`k : ℤ`) gives bounded radii on each
   shell, to which the finite-dimensional Besicovitch covering theorem
   (`Besicovitch.exist_disjoint_covering_families`) applies at reduced radius `(3 / 4) * ρ x`
   (whose closed ball lies inside `Metric.ball x (ρ x)`). Taking the union over all dyadic shells
   and Besicovitch colors yields a countable subset `s ⊆ E` whose open balls
   `{Metric.ball x (ρ x) | x ∈ s}` cover `E`, while for every `y ∈ E` the set
   `{x ∈ s | y ∈ Metric.ball x (2 * ρ x)}` is finite with cardinality uniformly bounded by an
   explicit geometric constant `ξ` depending only on `dim E` and `κ` — independently of `ρ`,
   with no boundedness assumption on `ρ`.
3. **Indexed coverings and overlap integral bounds**: Packaging `s` as an injective countable
   family `x : ι → E`, together with pointwise indicator-sum and `lintegral` overlap inequalities
   `∑' i, ∫⁻ y in ball (x i) (2 * ρ (x i)), f y ∂μ ≤ ξ * ∫⁻ y, f y ∂μ` for arbitrary measures `μ`.
4. **Sharpness and non-vacuity witnesses**: Explicit nontrivial positive witnesses (`ρ ≡ 1` with
   `κ = 0` and the unbounded linearly growing radius `ρ x = (1 / 4) * ‖x‖ + 1` with `κ = 1 / 4`),
   contrasted with a sharpness counterexample at the critical threshold `κ = 1 / 2`
   (`ρ x = (1 / 2) * ‖x‖ + 1` on `ℝ`) where the origin `0` belongs to `ball x (2 * ρ x)` for
   every `x ∈ ℝ`, showing that any covering of `ℝ` by `ball x (ρ x)` has infinitely many doubled
   balls containing `0`.

## Main declarations

- `Besicovitch.variableRadiusShellSpan`, `Besicovitch.variableRadiusOverlapBound`: explicit dyadic
  shell-span and geometric overlap multiplicity bounds depending only on `finrank ℝ E` and
  `κ < 1 / 2`.
- `Besicovitch.one_sub_two_mul_le_of_mem_closedBall_two_mul`,
  `Besicovitch.le_one_add_two_mul_of_mem_closedBall_two_mul`,
  `Besicovitch.radius_bounds_of_mem_closedBall_two_mul`,
  `Besicovitch.one_sub_two_mul_le_of_mem_ball_two_mul`,
  `Besicovitch.le_one_add_two_mul_of_mem_ball_two_mul`,
  `Besicovitch.radius_bounds_of_mem_ball_two_mul`,
  `Besicovitch.one_sub_two_mul_lt_of_mem_ball_two_mul`,
  `Besicovitch.lt_one_add_two_mul_of_mem_ball_two_mul`,
  `Besicovitch.radius_strict_bounds_of_mem_ball_two_mul`: bilateral radius comparison on doubled
  balls `Metric.closedBall x (2 * ρ x)` and `Metric.ball x (2 * ρ x)` for `LipschitzWith κ ρ`.
- `Besicovitch.exists_countable_covering_ball_doubled_overlap_le`,
  `Besicovitch.exists_countable_covering_ball_doubled_overlap`: set-based variable-radius covering
  theorem with explicit and existential uniform doubled-ball overlap multiplicity `ξ`.
- `Besicovitch.exists_countable_indexed_covering_ball_doubled_overlap`: injective countable
  indexed form of the variable-radius covering theorem.
- `Besicovitch.tsum_indicator_ball_le`, `Besicovitch.lintegral_sum_ball_le`,
  `Besicovitch.lintegral_sum_ball_indexed_le`: pointwise indicator-sum and `lintegral` overlap
  inequalities for finite-multiplicity ball families.
- `Besicovitch.exists_variableRadius_const_witness`,
  `Besicovitch.exists_variableRadius_unbounded_witness`,
  `Besicovitch.variableRadius_critical_lipschitz_counterexample`: nontrivial positive witnesses
  (constant and unbounded radii) and sharpness counterexample at `κ = 1 / 2`.
-/

@[expose] public section

universe u

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace Besicovitch

/-! ### Bilateral radius comparison on doubled balls -/

section RadiusComparison

variable {X : Type*} [PseudoMetricSpace X]

/-- If `ρ : X → ℝ` is `κ`-Lipschitz and `y ∈ closedBall x (2 * ρ x)`, then
`(1 - 2 * κ) * ρ x ≤ ρ y`. -/
theorem one_sub_two_mul_le_of_mem_closedBall_two_mul {κ : ℝ≥0} {ρ : X → ℝ}
    (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ closedBall x (2 * ρ x)) :
    (1 - 2 * (κ : ℝ)) * ρ x ≤ ρ y := by
  have hdist : dist y x ≤ 2 * ρ x := mem_closedBall.mp hy
  have hlip : |ρ y - ρ x| ≤ (κ : ℝ) * dist y x := by
    simpa only [Real.dist_eq] using hρ.dist_le_mul y x
  have hsub : ρ x - ρ y ≤ (κ : ℝ) * dist y x := by
    have := neg_le_abs (ρ y - ρ x)
    linarith
  have hmul : (κ : ℝ) * dist y x ≤ (κ : ℝ) * (2 * ρ x) :=
    mul_le_mul_of_nonneg_left hdist κ.coe_nonneg
  linarith

/-- If `ρ : X → ℝ` is `κ`-Lipschitz and `y ∈ closedBall x (2 * ρ x)`, then
`ρ y ≤ (1 + 2 * κ) * ρ x`. -/
theorem le_one_add_two_mul_of_mem_closedBall_two_mul {κ : ℝ≥0} {ρ : X → ℝ}
    (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ closedBall x (2 * ρ x)) :
    ρ y ≤ (1 + 2 * (κ : ℝ)) * ρ x := by
  have hdist : dist y x ≤ 2 * ρ x := mem_closedBall.mp hy
  have hlip : |ρ y - ρ x| ≤ (κ : ℝ) * dist y x := by
    simpa only [Real.dist_eq] using hρ.dist_le_mul y x
  have hsub : ρ y - ρ x ≤ (κ : ℝ) * dist y x := (le_abs_self _).trans hlip
  have hmul : (κ : ℝ) * dist y x ≤ (κ : ℝ) * (2 * ρ x) :=
    mul_le_mul_of_nonneg_left hdist κ.coe_nonneg
  linarith

/-- Bilateral comparison of a `κ`-Lipschitz radius function across a closed doubled ball:
if `y ∈ closedBall x (2 * ρ x)`, then
`(1 - 2 * κ) * ρ x ≤ ρ y ∧ ρ y ≤ (1 + 2 * κ) * ρ x`. -/
theorem radius_bounds_of_mem_closedBall_two_mul {κ : ℝ≥0} {ρ : X → ℝ}
    (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ closedBall x (2 * ρ x)) :
    (1 - 2 * (κ : ℝ)) * ρ x ≤ ρ y ∧ ρ y ≤ (1 + 2 * (κ : ℝ)) * ρ x :=
  ⟨one_sub_two_mul_le_of_mem_closedBall_two_mul hρ hy,
    le_one_add_two_mul_of_mem_closedBall_two_mul hρ hy⟩

/-- If `ρ : X → ℝ` is `κ`-Lipschitz and `y ∈ ball x (2 * ρ x)`, then
`(1 - 2 * κ) * ρ x ≤ ρ y`. -/
theorem one_sub_two_mul_le_of_mem_ball_two_mul {κ : ℝ≥0} {ρ : X → ℝ}
    (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ ball x (2 * ρ x)) :
    (1 - 2 * (κ : ℝ)) * ρ x ≤ ρ y :=
  one_sub_two_mul_le_of_mem_closedBall_two_mul hρ (ball_subset_closedBall hy)

/-- If `ρ : X → ℝ` is `κ`-Lipschitz and `y ∈ ball x (2 * ρ x)`, then
`ρ y ≤ (1 + 2 * κ) * ρ x`. -/
theorem le_one_add_two_mul_of_mem_ball_two_mul {κ : ℝ≥0} {ρ : X → ℝ}
    (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ ball x (2 * ρ x)) :
    ρ y ≤ (1 + 2 * (κ : ℝ)) * ρ x :=
  le_one_add_two_mul_of_mem_closedBall_two_mul hρ (ball_subset_closedBall hy)

/-- Bilateral comparison of a `κ`-Lipschitz radius function across an open doubled ball:
if `y ∈ ball x (2 * ρ x)`, then
`(1 - 2 * κ) * ρ x ≤ ρ y ∧ ρ y ≤ (1 + 2 * κ) * ρ x`. -/
theorem radius_bounds_of_mem_ball_two_mul {κ : ℝ≥0} {ρ : X → ℝ}
    (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ ball x (2 * ρ x)) :
    (1 - 2 * (κ : ℝ)) * ρ x ≤ ρ y ∧ ρ y ≤ (1 + 2 * (κ : ℝ)) * ρ x :=
  radius_bounds_of_mem_closedBall_two_mul hρ (ball_subset_closedBall hy)

/-- Strict lower comparison of a `κ`-Lipschitz radius function across an open doubled ball when
`0 < κ`: if `y ∈ ball x (2 * ρ x)`, then `(1 - 2 * κ) * ρ x < ρ y`. -/
theorem one_sub_two_mul_lt_of_mem_ball_two_mul {κ : ℝ≥0} (hκ : 0 < (κ : ℝ))
    {ρ : X → ℝ} (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ ball x (2 * ρ x)) :
    (1 - 2 * (κ : ℝ)) * ρ x < ρ y := by
  have hdist : dist y x < 2 * ρ x := mem_ball.mp hy
  have hlip : |ρ y - ρ x| ≤ (κ : ℝ) * dist y x := by
    simpa only [Real.dist_eq] using hρ.dist_le_mul y x
  have hsub : ρ x - ρ y ≤ (κ : ℝ) * dist y x := by
    have := neg_le_abs (ρ y - ρ x)
    linarith
  have hmul : (κ : ℝ) * dist y x < (κ : ℝ) * (2 * ρ x) :=
    mul_lt_mul_of_pos_left hdist hκ
  linarith

/-- Strict upper comparison of a `κ`-Lipschitz radius function across an open doubled ball when
`0 < κ`: if `y ∈ ball x (2 * ρ x)`, then `ρ y < (1 + 2 * κ) * ρ x`. -/
theorem lt_one_add_two_mul_of_mem_ball_two_mul {κ : ℝ≥0} (hκ : 0 < (κ : ℝ))
    {ρ : X → ℝ} (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ ball x (2 * ρ x)) :
    ρ y < (1 + 2 * (κ : ℝ)) * ρ x := by
  have hdist : dist y x < 2 * ρ x := mem_ball.mp hy
  have hlip : |ρ y - ρ x| ≤ (κ : ℝ) * dist y x := by
    simpa only [Real.dist_eq] using hρ.dist_le_mul y x
  have hsub : ρ y - ρ x ≤ (κ : ℝ) * dist y x := (le_abs_self _).trans hlip
  have hmul : (κ : ℝ) * dist y x < (κ : ℝ) * (2 * ρ x) :=
    mul_lt_mul_of_pos_left hdist hκ
  linarith

/-- Sharp strict bilateral comparison of a `κ`-Lipschitz radius function across an open doubled
ball when `0 < κ`: if `y ∈ ball x (2 * ρ x)`, then
`(1 - 2 * κ) * ρ x < ρ y ∧ ρ y < (1 + 2 * κ) * ρ x`. -/
theorem radius_strict_bounds_of_mem_ball_two_mul {κ : ℝ≥0} (hκ : 0 < (κ : ℝ))
    {ρ : X → ℝ} (hρ : LipschitzWith κ ρ) {x y : X} (hy : y ∈ ball x (2 * ρ x)) :
    (1 - 2 * (κ : ℝ)) * ρ x < ρ y ∧ ρ y < (1 + 2 * (κ : ℝ)) * ρ x :=
  ⟨one_sub_two_mul_lt_of_mem_ball_two_mul hκ hρ hy,
    lt_one_add_two_mul_of_mem_ball_two_mul hκ hρ hy⟩

end RadiusComparison

/-! ### Explicit overlap constant and geometric helpers -/

/-- Explicit upper bound on the number of dyadic radius shells `k : ℤ` that can contain a center
`x` whose doubled ball `ball x (2 * ρ x)` covers a given point `y`, for a `κ`-Lipschitz radius
function with `(κ : ℝ) < 1 / 2`. -/
noncomputable def variableRadiusShellSpan (κ : ℝ≥0) : ℕ :=
  Nat.ceil (Real.logb 2 ((1 + 2 * (κ : ℝ)) / (1 - 2 * (κ : ℝ)))) + 3

/-- Explicit geometric overlap multiplicity bound for the variable-radius covering theorem on a
finite-dimensional real normed space `E` with Lipschitz constant `κ < 1 / 2`:
at most `max 1 (multiplicity E * 8 ^ finrank ℝ E * variableRadiusShellSpan κ)`. -/
noncomputable def variableRadiusOverlapBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ≥0) : ℕ :=
  max 1 (multiplicity E * 8 ^ finrank ℝ E * variableRadiusShellSpan κ)

/-- Every positive real number `r` lies in a unique dyadic shell `[2 ^ k, 2 ^ (k + 1))` with
`k = ⌊log₂ r⌋`. -/
private lemma mem_dyadic_shell {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (⌊Real.logb 2 r⌋ : ℤ) ≤ r ∧
      r < (2 : ℝ) ^ (⌊Real.logb 2 r⌋ + 1 : ℤ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h2 hr]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h2 hr]
    exact_mod_cast Int.lt_floor_add_one (Real.logb 2 r)

/-- If `r ∈ [2 ^ k, 2 ^ (k + 1))` and `(1 - 2 * κ) * r ≤ yval ≤ (1 + 2 * κ) * r` with
`κ < 1 / 2`, then `k` lies between `⌊log₂(yval / (1 + 2κ))⌋` and `⌈log₂(yval / (1 - 2κ))⌉`. -/
private lemma zpow_shell_index_bounds {κ : ℝ≥0} (hκ : (κ : ℝ) < 1 / 2)
    {r yval : ℝ} {k : ℤ}
    (hr_lo : (2 : ℝ) ^ k ≤ r) (hr_hi : r < (2 : ℝ) ^ (k + 1))
    (hlo : (1 - 2 * (κ : ℝ)) * r ≤ yval) (hhi : yval ≤ (1 + 2 * (κ : ℝ)) * r) :
    ⌊Real.logb 2 (yval / (1 + 2 * (κ : ℝ)))⌋ ≤ k ∧
      k ≤ ⌈Real.logb 2 (yval / (1 - 2 * (κ : ℝ)))⌉ := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h1m : 0 < 1 - 2 * (κ : ℝ) := by linarith
  have h1p : 0 < 1 + 2 * (κ : ℝ) := by linarith [κ.coe_nonneg]
  have hr_pos : 0 < r := lt_of_lt_of_le (zpow_pos (by norm_num) k) hr_lo
  have hy_pos : 0 < yval := lt_of_lt_of_le (mul_pos h1m hr_pos) hlo
  constructor
  · have hlt1 : yval / (1 + 2 * (κ : ℝ)) < (2 : ℝ) ^ (k + 1) :=
      ((div_le_iff₀ h1p).mpr (by linarith)).trans_lt hr_hi
    have hlog1 : Real.logb 2 (yval / (1 + 2 * (κ : ℝ))) < ((k + 1 : ℤ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow h2 (div_pos hy_pos h1p), Real.rpow_intCast]
      exact hlt1
    have hfl : (⌊Real.logb 2 (yval / (1 + 2 * (κ : ℝ)))⌋ : ℝ) < ((k + 1 : ℤ) : ℝ) :=
      (Int.floor_le _).trans_lt hlog1
    have hfl_int : ⌊Real.logb 2 (yval / (1 + 2 * (κ : ℝ)))⌋ < k + 1 := by exact_mod_cast hfl
    omega
  · have hle2 : (2 : ℝ) ^ k ≤ yval / (1 - 2 * (κ : ℝ)) :=
      hr_lo.trans ((le_div_iff₀ h1m).mpr (by linarith))
    have hlog2 : (k : ℝ) ≤ Real.logb 2 (yval / (1 - 2 * (κ : ℝ))) := by
      rw [Real.le_logb_iff_rpow_le h2 (div_pos hy_pos h1m), Real.rpow_intCast]
      exact hle2
    have hcl : (k : ℝ) ≤ (⌈Real.logb 2 (yval / (1 - 2 * (κ : ℝ)))⌉ : ℝ) :=
      hlog2.trans (Int.le_ceil _)
    exact_mod_cast hcl

/-- Cardinality bound for the integer interval of admissible dyadic shell indices at any positive
scale `yval > 0`. -/
private lemma card_Icc_shell_indices_le {κ : ℝ≥0} (hκ : (κ : ℝ) < 1 / 2) {yval : ℝ}
    (hy : 0 < yval) :
    (Finset.Icc ⌊Real.logb 2 (yval / (1 + 2 * (κ : ℝ)))⌋
      ⌈Real.logb 2 (yval / (1 - 2 * (κ : ℝ)))⌉).card ≤ variableRadiusShellSpan κ := by
  have h1m : 0 < 1 - 2 * (κ : ℝ) := by linarith
  have h1p : 0 < 1 + 2 * (κ : ℝ) := by linarith [κ.coe_nonneg]
  have hdiff :
      Real.logb 2 (yval / (1 - 2 * (κ : ℝ))) - Real.logb 2 (yval / (1 + 2 * (κ : ℝ))) =
        Real.logb 2 ((1 + 2 * (κ : ℝ)) / (1 - 2 * (κ : ℝ))) := by
    rw [← Real.logb_div (div_pos hy h1m).ne' (div_pos hy h1p).ne']
    congr 1
    field_simp [hy.ne', h1m.ne', h1p.ne']
  set a : ℤ := ⌊Real.logb 2 (yval / (1 + 2 * (κ : ℝ)))⌋
  set b : ℤ := ⌈Real.logb 2 (yval / (1 - 2 * (κ : ℝ)))⌉
  have hceil_lt : (b : ℝ) < Real.logb 2 (yval / (1 - 2 * (κ : ℝ))) + 1 :=
    Int.ceil_lt_add_one _
  have hfloor_gt : Real.logb 2 (yval / (1 + 2 * (κ : ℝ))) - 1 < (a : ℝ) :=
    Int.sub_one_lt_floor _
  have hba_real : ((b + 1 - a : ℤ) : ℝ) <
      Real.logb 2 ((1 + 2 * (κ : ℝ)) / (1 - 2 * (κ : ℝ))) + 3 := by
    push_cast
    linarith [hdiff]
  have hba_le : b + 1 - a ≤ (variableRadiusShellSpan κ : ℤ) := by
    have hnat : Real.logb 2 ((1 + 2 * (κ : ℝ)) / (1 - 2 * (κ : ℝ))) ≤
        (Nat.ceil (Real.logb 2 ((1 + 2 * (κ : ℝ)) / (1 - 2 * (κ : ℝ)))) : ℝ) :=
      Nat.le_ceil _
    have hlt_cast : ((b + 1 - a : ℤ) : ℝ) < ((variableRadiusShellSpan κ + 1 : ℕ) : ℝ) := by
      unfold variableRadiusShellSpan
      push_cast
      linarith
    have hlt_int : b + 1 - a < (variableRadiusShellSpan κ : ℤ) + 1 := by exact_mod_cast hlt_cast
    omega
  rw [Int.card_Icc]
  omega

/-- Haar volume packing bound within a single dyadic shell `k` and a single Besicovitch family:
if `F` is a finite set of centers `x` with `2 ^ k ≤ ρ x < 2 ^ (k + 1)`, pairwise disjoint closed
balls `closedBall x ((3 / 4) * ρ x)`, and `y ∈ ball x (2 * ρ x)` for every `x ∈ F`, then
`F.card ≤ 8 ^ finrank ℝ E`. -/
private lemma card_shell_color_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ : E → ℝ} {k : ℤ} {y : E} (F : Finset E)
    (hlo : ∀ x ∈ F, (2 : ℝ) ^ k ≤ ρ x) (hhi : ∀ x ∈ F, ρ x < (2 : ℝ) ^ (k + 1))
    (hy : ∀ x ∈ F, y ∈ ball x (2 * ρ x))
    (hdisj : (F : Set E).PairwiseDisjoint fun x ↦ closedBall x ((3 / 4) * ρ x)) :
    F.card ≤ 8 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  set r₀ : ℝ := (3 / 4) * (2 : ℝ) ^ k
  set R : ℝ := 6 * (2 : ℝ) ^ k
  have hr₀_pos : 0 < r₀ := by positivity
  have hR_pos : 0 < R := by positivity
  have hsub_ball : ∀ x ∈ F, ball x r₀ ⊆ closedBall x ((3 / 4) * ρ x) := fun x hx ↦
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      have := hlo x hx
      dsimp [r₀]
      linarith))
  have hdisj_open : (F : Set E).PairwiseDisjoint fun x ↦ ball x r₀ :=
    fun a ha b hb hab ↦ (hdisj ha hb hab).mono (hsub_ball a ha) (hsub_ball b hb)
  have hsub_big : (⋃ x ∈ F, ball x r₀) ⊆ ball y R := by
    refine iUnion₂_subset fun x hx ↦ ?_
    refine ball_subset_ball' ?_
    have hxy : dist x y < 2 * ρ x := by
      simpa only [dist_comm] using mem_ball.mp (hy x hx)
    have hρx : ρ x < 2 * (2 : ℝ) ^ k := by
      simpa only [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using hhi x hx
    dsimp [r₀, R]
    linarith
  have hvol :
      (F.card : ℝ≥0∞) * ENNReal.ofReal (r₀ ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (R ^ finrank ℝ E) * μ (ball 0 1) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (r₀ ^ finrank ℝ E) * μ (ball 0 1)
        = μ (⋃ x ∈ F, ball x r₀) := by
          rw [measure_biUnion_finset hdisj_open fun _ _ ↦ measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hr₀_pos, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball y R) := measure_mono hsub_big
      _ = ENNReal.ofReal (R ^ finrank ℝ E) * μ (ball 0 1) := μ.addHaar_ball_of_pos y hR_pos
  have hvol' :
      (F.card : ℝ≥0∞) * ENNReal.ofReal (r₀ ^ finrank ℝ E) ≤
        ENNReal.ofReal (R ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hvol
  have hreal : (F.card : ℝ) * r₀ ^ finrank ℝ E ≤ R ^ finrank ℝ E := by
    have h := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR_pos.le _) hvol'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le _)] at h
  have hdiv : (F.card : ℝ) ≤ (R / r₀) ^ finrank ℝ E := by
    rw [div_pow, le_div_iff₀ (pow_pos hr₀_pos _)]
    exact hreal
  have hratio : R / r₀ = 8 := by
    dsimp [R, r₀]
    field_simp [h2k_pos.ne']
    norm_num
  rw [hratio] at hdiv
  exact mod_cast hdiv

/-! ### Variable-radius Cupini–Fornaro covering theorem -/

section CoveringTheorem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Variable-radius Cupini–Fornaro covering theorem with explicit overlap bound.**
On any finite-dimensional real normed space `E`, for any `κ : ℝ≥0` with `(κ : ℝ) < 1 / 2` and
any strictly positive `κ`-Lipschitz radius function `ρ : E → ℝ` (with no boundedness assumption
on `ρ`), there exists a countable subset `s : Set E` such that:
1. the open balls `{ball x (ρ x) | x ∈ s}` cover all of `E`;
2. for every `y : E`, the set `{x ∈ s | y ∈ ball x (2 * ρ x)}` of centers whose doubled ball
   contains `y` is finite with cardinality at most `variableRadiusOverlapBound E κ`. -/
theorem exists_countable_covering_ball_doubled_overlap_le {κ : ℝ≥0} (hκ : (κ : ℝ) < 1 / 2)
    {ρ : E → ℝ} (hρ_pos : ∀ x, 0 < ρ x) (hρ_lip : LipschitzWith κ ρ) :
    ∃ s : Set E, s.Countable ∧
      (∀ y : E, ∃ x ∈ s, y ∈ ball x (ρ x)) ∧
      (∀ y : E, {x ∈ s | y ∈ ball x (2 * ρ x)}.Finite ∧
        {x ∈ s | y ∈ ball x (2 * ρ x)}.ncard ≤ variableRadiusOverlapBound E κ) := by
  by_cases hsub : Subsingleton E
  · refine ⟨{0}, countable_singleton 0, ?_, ?_⟩
    · intro y
      refine ⟨0, mem_singleton 0, ?_⟩
      rw [Subsingleton.elim y 0]
      exact mem_ball_self (hρ_pos 0)
    · intro y
      have hfin : {x ∈ ({0} : Set E) | y ∈ ball x (2 * ρ x)}.Finite :=
        (finite_singleton 0).subset fun _ hx ↦ hx.1
      refine ⟨hfin, ?_⟩
      calc {x ∈ ({0} : Set E) | y ∈ ball x (2 * ρ x)}.ncard
          ≤ ({0} : Set E).ncard := ncard_le_ncard (fun _ hx ↦ hx.1) (finite_singleton 0)
        _ = 1 := ncard_singleton 0
        _ ≤ variableRadiusOverlapBound E κ := le_max_left 1 _
  · let M : ℕ := multiplicity E
    let τ : ℝ := goodτ E
    have hτ : 1 < τ := one_lt_goodτ E
    have hM : IsEmpty (SatelliteConfig E M τ) := isEmpty_satelliteConfig_multiplicity E
    let S : ℤ → Set E :=
      fun k ↦ {x : E | (2 : ℝ) ^ k ≤ ρ x ∧ ρ x < (2 : ℝ) ^ (k + 1)}
    let pkg : ∀ k : ℤ, BallPackage (S k) E := fun k ↦
      { c := fun x ↦ x.1
        r := fun x ↦ (3 / 4) * ρ x.1
        rpos := fun x ↦ by linarith [hρ_pos x.1]
        r_bound := (3 / 4) * (2 : ℝ) ^ (k + 1)
        r_le := fun x ↦ by linarith [x.2.2] }
    have hex : ∀ k : ℤ, ∃ u : Fin M → Set (S k),
        (∀ i : Fin M, (u i).PairwiseDisjoint fun x ↦ closedBall x.1 ((3 / 4) * ρ x.1)) ∧
        range (pkg k).c ⊆ ⋃ i : Fin M, ⋃ x ∈ u i, ball x.1 ((3 / 4) * ρ x.1) := fun k ↦
      exist_disjoint_covering_families hτ hM (pkg k)
    choose u hu_disj hu_cov using hex
    let f : ℤ → Fin M → Set E := fun k i ↦ Subtype.val '' u k i
    have hf_sub : ∀ k i, f k i ⊆ S k := by
      rintro k i _ ⟨x, _, rfl⟩
      exact x.2
    have hf_disj : ∀ k i, (f k i).PairwiseDisjoint fun x ↦ closedBall x ((3 / 4) * ρ x) := by
      rintro k i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hu_disj k i ha hb (fun h ↦ hab (congrArg Subtype.val h))
    have hf_count : ∀ k i, (f k i).Countable := fun k i ↦
      (hf_disj k i).countable_of_nonempty_interior fun x _ ↦
        (nonempty_ball.mpr (by linarith [hρ_pos x])).mono ball_subset_interior_closedBall
    let s : Set E := ⋃ k : ℤ, ⋃ i : Fin M, f k i
    refine ⟨s, countable_iUnion fun k ↦ countable_iUnion fun i ↦ hf_count k i, ?_, ?_⟩
    · intro y
      let k : ℤ := ⌊Real.logb 2 (ρ y)⌋
      have hy_mem : y ∈ S k := mem_dyadic_shell (hρ_pos y)
      have hy_range : y ∈ range (pkg k).c := ⟨⟨y, hy_mem⟩, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hu_cov k hy_range)
      obtain ⟨x, hx_u, hxy⟩ := mem_iUnion₂.mp hi
      refine ⟨x.1, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, ⟨x, hx_u, rfl⟩⟩⟩, ?_⟩
      exact ball_subset_ball (by linarith [hρ_pos x.1]) hxy
    · intro y
      let kmin : ℤ := ⌊Real.logb 2 (ρ y / (1 + 2 * (κ : ℝ)))⌋
      let kmax : ℤ := ⌈Real.logb 2 (ρ y / (1 - 2 * (κ : ℝ)))⌉
      let I : Finset ℤ := Finset.Icc kmin kmax
      let A : ℤ → Fin M → Set E := fun k i ↦ {x ∈ f k i | y ∈ ball x (2 * ρ x)}
      have hA_fin : ∀ k i, (A k i).Finite ∧ (A k i).ncard ≤ 8 ^ finrank ℝ E := by
        intro k i
        have hF_card : ∀ F : Finset E, (F : Set E) ⊆ A k i →
            F.card ≤ 8 ^ finrank ℝ E := by
          intro F hF
          exact card_shell_color_le F
            (fun x hx ↦ (hf_sub k i (hF hx).1).1)
            (fun x hx ↦ (hf_sub k i (hF hx).1).2)
            (fun x hx ↦ (hF hx).2)
            ((hf_disj k i).subset fun x hx ↦ (hF hx).1)
        have hfin : (A k i).Finite := by
          by_contra hinf
          obtain ⟨F, hFsub, hFcard⟩ :=
            Set.Infinite.exists_subset_card_eq hinf (8 ^ finrank ℝ E + 1)
          have := hF_card F hFsub
          omega
        refine ⟨hfin, ?_⟩
        rw [← hfin.coe_toFinset, ncard_coe_finset]
        exact hF_card hfin.toFinset (by simp)
      have hsub_union : {x ∈ s | y ∈ ball x (2 * ρ x)} ⊆
          ⋃ p ∈ (I ×ˢ (Finset.univ : Finset (Fin M))), A p.1 p.2 := by
        rintro x ⟨hxs, hxy⟩
        obtain ⟨k, hk⟩ := mem_iUnion.mp hxs
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hk
        have hxS : x ∈ S k := hf_sub k i hxi
        have hbounds := radius_bounds_of_mem_ball_two_mul hρ_lip hxy
        have hk_int := zpow_shell_index_bounds hκ hxS.1 hxS.2 hbounds.1 hbounds.2
        have hkI : k ∈ I := Finset.mem_Icc.mpr hk_int
        exact mem_iUnion₂.mpr
          ⟨(k, i), Finset.mem_product.mpr ⟨hkI, Finset.mem_univ i⟩, ⟨hxi, hxy⟩⟩
      have hunion_fin : (⋃ p ∈ (I ×ˢ (Finset.univ : Finset (Fin M))), A p.1 p.2).Finite :=
        (I ×ˢ (Finset.univ : Finset (Fin M))).finite_toSet.biUnion fun p _ ↦ (hA_fin p.1 p.2).1
      refine ⟨hunion_fin.subset hsub_union, ?_⟩
      calc {x ∈ s | y ∈ ball x (2 * ρ x)}.ncard
          ≤ (⋃ p ∈ (I ×ˢ (Finset.univ : Finset (Fin M))), A p.1 p.2).ncard :=
            ncard_le_ncard hsub_union hunion_fin
        _ ≤ ∑ p ∈ (I ×ˢ (Finset.univ : Finset (Fin M))), (A p.1 p.2).ncard := by
            classical
            induction (I ×ˢ (Finset.univ : Finset (Fin M))) using Finset.induction with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (ncard_union_le _ _).trans (by gcongr)
        _ ≤ ∑ _p ∈ (I ×ˢ (Finset.univ : Finset (Fin M))), 8 ^ finrank ℝ E :=
            Finset.sum_le_sum fun p _ ↦ (hA_fin p.1 p.2).2
        _ = I.card * M * 8 ^ finrank ℝ E := by
            simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ ≤ variableRadiusShellSpan κ * M * 8 ^ finrank ℝ E := by
            have hI : I.card ≤ variableRadiusShellSpan κ :=
              card_Icc_shell_indices_le hκ (hρ_pos y)
            gcongr
        _ = M * 8 ^ finrank ℝ E * variableRadiusShellSpan κ := by ring
        _ ≤ variableRadiusOverlapBound E κ := le_max_right 1 _

/-- **Variable-radius Cupini–Fornaro covering theorem** (existential multiplicity form).
On any finite-dimensional real normed space `E`, given `κ : ℝ≥0` with `(κ : ℝ) < 1 / 2`, there
exists a uniform overlap multiplicity `ξ : ℕ` (depending only on `E` and `κ`) such that for
every strictly positive `κ`-Lipschitz radius function `ρ : E → ℝ` (with no boundedness assumption
on `ρ`), there is a countable subset `s : Set E` whose open balls `{ball x (ρ x) | x ∈ s}` cover
`E` and whose doubled balls `{ball x (2 * ρ x) | x ∈ s}` have overlap multiplicity at most `ξ`. -/
theorem exists_countable_covering_ball_doubled_overlap {κ : ℝ≥0} (hκ : (κ : ℝ) < 1 / 2) :
    ∃ ξ : ℕ, ∀ {ρ : E → ℝ}, (∀ x, 0 < ρ x) → LipschitzWith κ ρ →
      ∃ s : Set E, s.Countable ∧
        (∀ y : E, ∃ x ∈ s, y ∈ ball x (ρ x)) ∧
        (∀ y : E, {x ∈ s | y ∈ ball x (2 * ρ x)}.Finite ∧
          {x ∈ s | y ∈ ball x (2 * ρ x)}.ncard ≤ ξ) :=
  ⟨variableRadiusOverlapBound E κ, fun hρ_pos hρ_lip ↦
    exists_countable_covering_ball_doubled_overlap_le hκ hρ_pos hρ_lip⟩

/-- **Indexed variable-radius Cupini–Fornaro covering theorem.**
For any `κ : ℝ≥0` with `(κ : ℝ) < 1 / 2`, there exists `ξ : ℕ` depending only on `E` and `κ`
such that every strictly positive `κ`-Lipschitz radius function `ρ : E → ℝ` admits a countable
index type `ι` and an injective family of centers `x : ι → E` whose open balls
`ball (x i) (ρ (x i))` cover `E` and whose doubled balls `ball (x i) (2 * ρ (x i))` satisfy
`{i | y ∈ ball (x i) (2 * ρ (x i))}.Finite` and
`{i | y ∈ ball (x i) (2 * ρ (x i))}.ncard ≤ ξ` for every `y : E`. -/
theorem exists_countable_indexed_covering_ball_doubled_overlap
    {κ : ℝ≥0} (hκ : (κ : ℝ) < 1 / 2) :
    ∃ ξ : ℕ, ∀ {ρ : E → ℝ}, (∀ x, 0 < ρ x) → LipschitzWith κ ρ →
      ∃ (ι : Type u) (_ : Countable ι) (x : ι → E),
        Function.Injective x ∧
        (∀ y : E, ∃ i : ι, y ∈ ball (x i) (ρ (x i))) ∧
        (∀ y : E, {i : ι | y ∈ ball (x i) (2 * ρ (x i))}.Finite ∧
          {i : ι | y ∈ ball (x i) (2 * ρ (x i))}.ncard ≤ ξ) := by
  refine ⟨variableRadiusOverlapBound E κ, fun {ρ} hρ_pos hρ_lip ↦ ?_⟩
  obtain ⟨s, hs_count, hs_cov, hs_ov⟩ :=
    exists_countable_covering_ball_doubled_overlap_le hκ hρ_pos hρ_lip
  refine ⟨s, hs_count.to_subtype, Subtype.val, Subtype.val_injective, ?_, ?_⟩
  · intro y
    obtain ⟨x, hxs, hxy⟩ := hs_cov y
    exact ⟨⟨x, hxs⟩, hxy⟩
  · intro y
    obtain ⟨hfin, hcard⟩ := hs_ov y
    have himg : Subtype.val '' {i : s | y ∈ ball i.1 (2 * ρ i.1)} =
        {x ∈ s | y ∈ ball x (2 * ρ x)} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩⟩
    have hfin_sub : {i : s | y ∈ ball i.1 (2 * ρ i.1)}.Finite :=
      hfin.preimage Subtype.val_injective.injOn |>.subset fun i hi ↦ ⟨i.2, hi⟩
    refine ⟨hfin_sub, ?_⟩
    rw [← ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hcard

end CoveringTheorem

/-! ### Pointwise indicator-sum and `lintegral` overlap bounds -/

section OverlapIntegrals

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise indicator-sum bound for any family of balls with overlap multiplicity at most `ξ`:
at every point `y : X`, the `ℝ≥0∞`-valued sum of indicators of `ball (x i) (r i)` at `y` is at
most `ξ * f y`. -/
theorem tsum_indicator_ball_le {ι : Type*} {x : ι → X} {r : ι → ℝ} {ξ : ℕ}
    (hov : ∀ y : X, {i : ι | y ∈ ball (x i) (r i)}.Finite ∧
      {i : ι | y ∈ ball (x i) (r i)}.ncard ≤ ξ)
    (f : X → ℝ≥0∞) (y : X) :
    (∑' i : ι, (ball (x i) (r i)).indicator f y) ≤ (ξ : ℝ≥0∞) * f y := by
  classical
  obtain ⟨hfin, hcard⟩ := hov y
  let F : Finset ι := hfin.toFinset
  have hsupp :
      Function.support (fun i : ι ↦ (ball (x i) (r i)).indicator f y) ⊆ (F : Set ι) := by
    intro i hi
    rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hy
    exact hi (indicator_of_notMem (by simpa only [mem_ofPred_eq] using hy) f)
  rw [tsum_eq_sum (s := F) fun i hi ↦ by
    by_contra hne
    exact hi (hsupp hne)]
  calc ∑ i ∈ F, (ball (x i) (r i)).indicator f y
      = ∑ _i ∈ F, f y := Finset.sum_congr rfl fun i hi ↦
        indicator_of_mem (mem_ofPred_eq.mp (hfin.mem_toFinset.mp hi)) f
    _ = (F.card : ℝ≥0∞) * f y := by simp
    _ ≤ (ξ : ℝ≥0∞) * f y := by
        have hF : F.card ≤ ξ := by
          simpa only [F, ncard_eq_toFinset_card _ hfin] using hcard
        gcongr

/-- `lintegral` overlap bound for a countable indexed family of balls with pointwise overlap
multiplicity at most `ξ`: for any measure `μ` on a space with measurable open sets and any
measurable function `f : X → ℝ≥0∞`,
`∑' i, ∫⁻ y in ball (x i) (r i), f y ∂μ ≤ ξ * ∫⁻ y, f y ∂μ`. -/
theorem lintegral_sum_ball_indexed_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {ι : Type*} [Countable ι] {x : ι → X} {r : ι → ℝ} {ξ : ℕ}
    (hov : ∀ y : X, {i : ι | y ∈ ball (x i) (r i)}.Finite ∧
      {i : ι | y ∈ ball (x i) (r i)}.ncard ≤ ξ)
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∑' i : ι, ∫⁻ y in ball (x i) (r i), f y ∂μ) ≤
      (ξ : ℝ≥0∞) * ∫⁻ y, f y ∂μ := by
  have hind : ∀ i : ι, Measurable ((ball (x i) (r i)).indicator f) :=
    fun i ↦ hf.indicator measurableSet_ball
  calc ∑' i : ι, ∫⁻ y in ball (x i) (r i), f y ∂μ
      = ∑' i : ι, ∫⁻ y, (ball (x i) (r i)).indicator f y ∂μ :=
        tsum_congr fun i ↦ (lintegral_indicator measurableSet_ball f).symm
    _ = ∫⁻ y, ∑' i : ι, (ball (x i) (r i)).indicator f y ∂μ :=
        (lintegral_tsum fun i ↦ (hind i).aemeasurable).symm
    _ ≤ ∫⁻ y, (ξ : ℝ≥0∞) * f y ∂μ :=
        lintegral_mono fun y ↦ tsum_indicator_ball_le hov f y
    _ = (ξ : ℝ≥0∞) * ∫⁻ y, f y ∂μ := lintegral_const_mul _ hf

/-- `lintegral` overlap bound for a countable subset `s : Set X` of centers whose doubled balls
`ball x (2 * ρ x)` have pointwise overlap multiplicity at most `ξ`: for any measure `μ` on a
space with measurable open sets and any measurable function `f : X → ℝ≥0∞`,
`∑' x : s, ∫⁻ y in ball x.1 (2 * ρ x.1), f y ∂μ ≤ ξ * ∫⁻ y, f y ∂μ`. -/
theorem lintegral_sum_ball_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : s.Countable) {ρ : X → ℝ} {ξ : ℕ}
    (hov : ∀ y : X, {x ∈ s | y ∈ ball x (2 * ρ x)}.Finite ∧
      {x ∈ s | y ∈ ball x (2 * ρ x)}.ncard ≤ ξ)
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∑' x : s, ∫⁻ y in ball x.1 (2 * ρ x.1), f y ∂μ) ≤
      (ξ : ℝ≥0∞) * ∫⁻ y, f y ∂μ := by
  have : Countable s := hs.to_subtype
  refine lintegral_sum_ball_indexed_le (x := Subtype.val) (r := fun x : s ↦ 2 * ρ x.1)
    (fun y ↦ ?_) μ hf
  obtain ⟨hfin, hcard⟩ := hov y
  have himg : Subtype.val '' {i : s | y ∈ ball i.1 (2 * ρ i.1)} =
      {x ∈ s | y ∈ ball x (2 * ρ x)} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩⟩
  have hfin_sub : {i : s | y ∈ ball i.1 (2 * ρ i.1)}.Finite :=
    hfin.preimage Subtype.val_injective.injOn |>.subset fun i hi ↦ ⟨i.2, hi⟩
  refine ⟨hfin_sub, ?_⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, himg]
  exact hcard

end OverlapIntegrals

/-! ### Non-vacuity witnesses and sharpness at `κ = 1 / 2` -/

section Witnesses

/-- Nontrivial positive witness on `ℝ` with constant radius `ρ ≡ 1` and `κ = 0 < 1 / 2`: the
hypotheses of `exists_countable_covering_ball_doubled_overlap` are satisfied and yield a countable
covering with finite uniform doubled-ball overlap. -/
theorem exists_variableRadius_const_witness :
    ∃ s : Set ℝ, s.Countable ∧
      (∀ y : ℝ, ∃ x ∈ s, y ∈ ball x 1) ∧
      (∀ y : ℝ, {x ∈ s | y ∈ ball x 2}.Finite ∧
        {x ∈ s | y ∈ ball x 2}.ncard ≤ variableRadiusOverlapBound ℝ 0) := by
  simpa using exists_countable_covering_ball_doubled_overlap_le (E := ℝ) (κ := 0) (by norm_num)
    (ρ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (LipschitzWith.const (1 : ℝ))

/-- Nontrivial unbounded-radius witness on `ℝ` with `ρ x = (1 / 4) * ‖x‖ + 1` and
`κ = 1 / 4 < 1 / 2`: `ρ` is unbounded above (`∀ M, ∃ x, M < ρ x`), strictly positive, and
`(1 / 4)`-Lipschitz, and admits a countable covering with uniform doubled-ball overlap bound. -/
theorem exists_variableRadius_unbounded_witness :
    let ρ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ + 1
    (∀ M : ℝ, ∃ x : ℝ, M < ρ x) ∧
    ∃ s : Set ℝ, s.Countable ∧
      (∀ y : ℝ, ∃ x ∈ s, y ∈ ball x (ρ x)) ∧
      (∀ y : ℝ, {x ∈ s | y ∈ ball x (2 * ρ x)}.Finite ∧
        {x ∈ s | y ∈ ball x (2 * ρ x)}.ncard ≤
          variableRadiusOverlapBound ℝ ⟨1 / 4, by norm_num⟩) := by
  let ρ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ + 1
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ by
    dsimp [ρ]
    positivity
  have hρ_lip : LipschitzWith ⟨1 / 4, by norm_num⟩ ρ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp [ρ]
    rw [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)
  refine ⟨fun M ↦ ⟨4 * max M 0, ?_⟩,
    exists_countable_covering_ball_doubled_overlap_le (E := ℝ) (κ := ⟨1 / 4, by norm_num⟩)
      (show ((⟨1 / 4, by norm_num⟩ : ℝ≥0) : ℝ) < 1 / 2 by norm_num) hρ_pos hρ_lip⟩
  dsimp [ρ]
  have hmax : 0 ≤ max M 0 := le_max_right M 0
  rw [abs_of_nonneg (by linarith)]
  linarith [le_max_left M 0]

/-- **Sharpness counterexample at the critical Lipschitz constant `κ = 1 / 2`.**
On `ℝ`, the strictly positive unbounded radius function `ρ x = (1 / 2) * ‖x‖ + 1` satisfies
`LipschitzWith (1 / 2) ρ`, yet `0 ∈ ball x (2 * ρ x)` for **every** `x : ℝ`. Consequently, no
subset `s : Set ℝ` whose balls `{ball x (ρ x) | x ∈ s}` cover `ℝ` can have finite doubled-ball
overlap at `0`: every covering center set `s` is infinite and
`{x ∈ s | 0 ∈ ball x (2 * ρ x)} = s` is infinite. -/
theorem variableRadius_critical_lipschitz_counterexample :
    let ρ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ + 1
    (∀ x : ℝ, 0 < ρ x) ∧
    LipschitzWith ⟨1 / 2, by norm_num⟩ ρ ∧
    (∀ x : ℝ, (0 : ℝ) ∈ ball x (2 * ρ x)) ∧
    (∀ s : Set ℝ, (∀ y : ℝ, ∃ x ∈ s, y ∈ ball x (ρ x)) →
      {x ∈ s | (0 : ℝ) ∈ ball x (2 * ρ x)}.Infinite) := by
  let ρ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ + 1
  have hρ_pos : ∀ x : ℝ, 0 < ρ x := fun x ↦ by
    dsimp [ρ]
    positivity
  have hρ_lip : LipschitzWith ⟨1 / 2, by norm_num⟩ ρ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp [ρ]
    rw [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)
  have hzero : ∀ x : ℝ, (0 : ℝ) ∈ ball x (2 * ρ x) := fun x ↦ by
    rw [mem_ball, dist_zero_left]
    dsimp [ρ]
    linarith
  refine ⟨hρ_pos, hρ_lip, hzero, fun s hcov ↦ ?_⟩
  have heq : {x ∈ s | (0 : ℝ) ∈ ball x (2 * ρ x)} = s := by
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hzero x⟩⟩
  rw [heq]
  intro hs_fin
  have hbdd : ∃ M : ℝ, ∀ x ∈ s, |x| ≤ M := by
    rcases hs_fin.toFinset.eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, fun x hx ↦ ?_⟩
      have : x ∈ hs_fin.toFinset := hs_fin.mem_toFinset.mpr hx
      simp [hempty] at this
    · refine ⟨(hs_fin.toFinset.image abs).max' (hne.image abs), fun x hx ↦ ?_⟩
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem abs (hs_fin.mem_toFinset.mpr hx))
  obtain ⟨M, hM⟩ := hbdd
  let y : ℝ := 2 * max M 0 + 3
  obtain ⟨x, hxs, hxy⟩ := hcov y
  have hx_le : |x| ≤ M := hM x hxs
  have hdist : |y - x| < (1 / 2 : ℝ) * |x| + 1 := by
    simpa only [mem_ball, Real.dist_eq, Real.norm_eq_abs, ρ] using hxy
  have hle_max : M ≤ max M 0 := le_max_left M 0
  have h0_max : 0 ≤ max M 0 := le_max_right M 0
  have hyx : y - x ≤ |y - x| := le_abs_self _
  have hxm : x ≤ |x| := le_abs_self _
  linarith

end Witnesses

end Besicovitch
