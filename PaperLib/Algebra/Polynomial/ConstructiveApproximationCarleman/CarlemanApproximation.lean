/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.GaussianKernel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Carleman's Global Approximation Theorem and Algebraic Polynomial Obstructions

This module formalizes Carleman's global approximation theorem on `ℝ` together with sharp global
rigidity and impossibility obstructions for single algebraic polynomials in `ℝ[X]`, proved
unconditionally under standard Lean axioms:

1. **Bounded-envelope rigidity and global polynomial obstructions**: any polynomial `p : ℝ[X]`
   approximating `f : ℝ → ℝ` within `ε : ℝ → ℝ` under a global bound `|f x| + ε x ≤ C` has
   `p.degree ≤ 0` and `p = Polynomial.C (p.eval 0)`. Consequently, oscillation above `ε x₁ + ε x₂`
   obstructs global polynomial approximation, witnessed concretely by `(1 + x ^ 2)⁻¹` at tolerance
   `1 / 4`, while super-polynomial growth obstructs `Real.exp` at tolerance `1`.
2. **Carleman's entire approximation theorem and asymptotic tangential approximation**: every
   continuous `f : ℝ → ℝ` and continuous strictly positive `ε : ℝ → ℝ` admit a sequence
   `P : ℕ → ℝ[X]` with summable closed-disc supremum norms on `ℂ` whose series converges locally
   uniformly to an entire function real-valued on `ℝ` within strict pointwise error `ε x`, yielding
   both complex-valued Carleman approximation and asymptotic tangential approximation along
   `Filter.cocompact ℝ`.

## Main results

- `PaperLib.Polynomial.degree_le_zero_of_forall_abs_eval_sub_le`,
  `PaperLib.Polynomial.eq_C_of_forall_abs_eval_sub_le`: constant-degree rigidity under a bounded
  envelope.
- `PaperLib.Polynomial.not_exists_polynomial_abs_eval_sub_le_of_oscillation`,
  `PaperLib.Polynomial.not_exists_polynomial_abs_eval_sub_lt_of_oscillation`: oscillation
  obstructions to global algebraic polynomial approximation on `ℝ`.
- `PaperLib.Polynomial.not_exists_polynomial_abs_eval_sub_inv_one_add_sq_lt`,
  `PaperLib.Polynomial.not_exists_polynomial_abs_eval_sub_exp_lt_one`: concrete bounded and
  super-polynomial continuous counterexamples on `ℝ`.
- `PaperLib.Complex.exists_real_polynomial_series_carleman`,
  `PaperLib.Complex.exists_differentiable_real_carleman`,
  `PaperLib.Complex.exists_differentiable_complex_carleman`: Carleman's global entire
  approximation theorems for real-valued and complex-valued continuous functions on `ℝ`.
- `PaperLib.Complex.exists_differentiable_real_tendsto_cocompact_sub`,
  `PaperLib.Complex.exists_differentiable_complex_tendsto_cocompact_sub`: asymptotic tangential
  entire approximation at infinity along `Filter.cocompact ℝ`.

## References

* T. Carleman, *Sur un théorème de Weierstrass* (1927), Arkiv för Matematik, Astronomi och Fysik
  20B(4), 1--5.
* D. Gaier, *Lectures on Complex Approximation* (1987), Birkhäuser Boston, Chapter IV, Section 3.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapter 10
  and Chapter 13, ISBN 0-07-100276-6.
* L. N. Trefethen, *Approximation Theory and Approximation Practice* (2013), Society for Industrial
  and Applied Mathematics (SIAM), Philadelphia, PA, Chapters 2 and 6, ISBN 978-1-61197-239-9.

## Tags

Carleman approximation, entire function, polynomial obstruction, Gaussian kernel, locally uniform
convergence
-/

public section

section PolynomialObstructions

open _root_.Polynomial
open scoped _root_.Polynomial Topology

namespace PaperLib.Polynomial

/-- If `f, ε : ℝ → ℝ` satisfy a global envelope bound `|f x| + ε x ≤ C` for all `x : ℝ`, then any
real polynomial `p : ℝ[X]` satisfying `|p.eval x - f x| ≤ ε x` everywhere on `ℝ` has degree at most
zero (`p.degree ≤ 0`). -/
theorem degree_le_zero_of_forall_abs_eval_sub_le {p : ℝ[X]} {f ε : ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ x : ℝ, |f x| + ε x ≤ C) (happrox : ∀ x : ℝ, |p.eval x - f x| ≤ ε x) :
    p.degree ≤ 0 := by
  refine (p.isBoundedUnder_abs_atTop_iff).mp ⟨C, Filter.eventually_map.mpr ?_⟩
  refine Filter.Eventually.of_forall fun x ↦ ?_
  linarith [happrox x, hbdd x, abs_sub_abs_le_abs_sub (p.eval x) (f x)]

/-- If `f, ε : ℝ → ℝ` satisfy `|f x| + ε x ≤ C` for all `x : ℝ`, then any polynomial `p : ℝ[X]`
satisfying `|p.eval x - f x| ≤ ε x` for all `x : ℝ` equals the constant polynomial
`Polynomial.C (p.eval 0)`. -/
theorem eq_C_of_forall_abs_eval_sub_le {p : ℝ[X]} {f ε : ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ x : ℝ, |f x| + ε x ≤ C) (happrox : ∀ x : ℝ, |p.eval x - f x| ≤ ε x) :
    p = _root_.Polynomial.C (p.eval 0) := by
  have hp := degree_le_zero_of_forall_abs_eval_sub_le hbdd happrox
  conv_lhs => rw [_root_.Polynomial.eq_C_of_degree_le_zero hp]
  rw [_root_.Polynomial.coeff_zero_eq_eval_zero]

/-- If `|f x| + ε x ≤ C` for all `x : ℝ` and `f` oscillates between two points `x₁, x₂ : ℝ` by
strictly more than `ε x₁ + ε x₂`, then no real polynomial `p : ℝ[X]` satisfies
`|p.eval x - f x| ≤ ε x` for all `x : ℝ`. -/
theorem not_exists_polynomial_abs_eval_sub_le_of_oscillation {f ε : ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ x : ℝ, |f x| + ε x ≤ C) (hosc : ∃ x₁ x₂ : ℝ, ε x₁ + ε x₂ < |f x₁ - f x₂|) :
    ¬ ∃ p : ℝ[X], ∀ x : ℝ, |p.eval x - f x| ≤ ε x := by
  rintro ⟨p, happrox⟩
  obtain ⟨x₁, x₂, hlt⟩ := hosc
  have hp : p = _root_.Polynomial.C (p.eval 0) := eq_C_of_forall_abs_eval_sub_le hbdd happrox
  have heval₁ : p.eval x₁ = p.eval 0 := by conv_lhs => rw [hp, _root_.Polynomial.eval_C]
  have heval₂ : p.eval x₂ = p.eval 0 := by conv_lhs => rw [hp, _root_.Polynomial.eval_C]
  have h₁ := abs_le.mp (happrox x₁)
  have h₂ := abs_le.mp (happrox x₂)
  rcases le_total (f x₁) (f x₂) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlt
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
    linarith

/-- If `|f x| + ε x ≤ C` for all `x : ℝ` and `ε x₁ + ε x₂ < |f x₁ - f x₂|` for some `x₁, x₂ : ℝ`,
then no real polynomial `p : ℝ[X]` satisfies the strict error bound `|p.eval x - f x| < ε x` for
all `x : ℝ`. -/
theorem not_exists_polynomial_abs_eval_sub_lt_of_oscillation {f ε : ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ x : ℝ, |f x| + ε x ≤ C) (hosc : ∃ x₁ x₂ : ℝ, ε x₁ + ε x₂ < |f x₁ - f x₂|) :
    ¬ ∃ p : ℝ[X], ∀ x : ℝ, |p.eval x - f x| < ε x := by
  rintro ⟨p, happrox⟩
  exact not_exists_polynomial_abs_eval_sub_le_of_oscillation hbdd hosc ⟨p, fun x ↦ (happrox x).le⟩

/-- No real polynomial `p : ℝ[X]` approximates the bounded continuous function `x ↦ (1 + x ^ 2)⁻¹`
within uniform strict tolerance `1 / 4` across all `x : ℝ`. -/
theorem not_exists_polynomial_abs_eval_sub_inv_one_add_sq_lt :
    ¬ ∃ p : ℝ[X], ∀ x : ℝ, |p.eval x - (1 + x ^ 2)⁻¹| < 1 / 4 := by
  refine not_exists_polynomial_abs_eval_sub_lt_of_oscillation (C := 5 / 4) ?_ ⟨0, 2, by norm_num⟩
  intro x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hle : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  rw [abs_of_pos (inv_pos.mpr hpos)]
  linarith

/-- No real polynomial `p : ℝ[X]` approximates `Real.exp` within uniform strict tolerance `1` across
all `x : ℝ`. -/
theorem not_exists_polynomial_abs_eval_sub_exp_lt_one :
    ¬ ∃ p : ℝ[X], ∀ x : ℝ, |p.eval x - Real.exp x| < 1 := by
  rintro ⟨p, hp⟩
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (p.eval x + 1) / Real.exp x) Filter.atTop (𝓝 0) := by
    have h1 := p.tendsto_div_exp_atTop
    have h2 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.exp x) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
    simpa only [add_div, add_zero] using h1.add h2
  obtain ⟨x, hx⟩ := ((tendsto_order.mp hlim).2 1 one_pos).exists
  have hexp : p.eval x + 1 < Real.exp x := (div_lt_one (Real.exp_pos x)).mp hx
  linarith [(abs_lt.mp (hp x)).1]

end PaperLib.Polynomial

end PolynomialObstructions

section CarlemanGlobalApproximation

open _root_.Complex
open scoped _root_.Polynomial Topology

namespace PaperLib.Complex

private def carlemanCutoff (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min (|t| - (n : ℝ)) (((n : ℝ) + 3) - |t|)))

private lemma carlemanCutoff_def (n : ℕ) (t : ℝ) :
    carlemanCutoff n t = max 0 (min 1 (min (|t| - (n : ℝ)) (((n : ℝ) + 3) - |t|))) :=
  rfl

private lemma continuous_carlemanCutoff (n : ℕ) : Continuous (carlemanCutoff n) := by
  change Continuous fun t : ℝ ↦ max 0 (min 1 (min (|t| - (n : ℝ)) (((n : ℝ) + 3) - |t|)))
  fun_prop

private lemma carlemanCutoff_nonneg (n : ℕ) (t : ℝ) : 0 ≤ carlemanCutoff n t :=
  le_max_left _ _

private lemma carlemanCutoff_le_one (n : ℕ) (t : ℝ) : carlemanCutoff n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma carlemanCutoff_eq_zero_of_abs_le {n : ℕ} {t : ℝ} (ht : |t| ≤ (n : ℝ)) :
    carlemanCutoff n t = 0 := by
  rw [carlemanCutoff_def]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))

private lemma carlemanCutoff_eq_zero_of_le_abs {n : ℕ} {t : ℝ} (ht : (n : ℝ) + 3 ≤ |t|) :
    carlemanCutoff n t = 0 := by
  rw [carlemanCutoff_def]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

private lemma carlemanCutoff_eq_one {n : ℕ} {t : ℝ} (h1 : (n : ℝ) + 1 ≤ |t|)
    (h2 : |t| ≤ (n : ℝ) + 2) : carlemanCutoff n t = 1 := by
  rw [carlemanCutoff_def]
  have hmin : min 1 (min (|t| - (n : ℝ)) (((n : ℝ) + 3) - |t|)) = 1 :=
    min_eq_left (le_min (by linarith) (by linarith))
  rw [hmin]
  exact max_eq_right zero_le_one

private lemma sum_geometric_half_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have hmul : ∑ x ∈ Finset.range N, (1 / 2 : ℝ) ^ (x + 1) =
        (1 / 2 : ℝ) * ∑ x ∈ Finset.range N, (1 / 2 : ℝ) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith

private lemma summable_csSup_closedBall_of_tail_bound (P : ℕ → ℝ[X])
    (hdisc : ∀ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) / 3 →
      ‖_root_.Polynomial.aeval z (P (m + 1))‖ < (1 / 2 : ℝ) ^ (m + 1))
    {R : ℝ} (hR : 0 ≤ R) :
    Summable
      (fun n : ℕ ↦
        sSup ((fun z : ℂ ↦ ‖_root_.Polynomial.aeval z (P n)‖) '' Metric.closedBall 0 R)) ∧
    ∀ (n : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) R →
      ‖_root_.Polynomial.aeval z (P n)‖ ≤
        sSup ((fun w : ℂ ↦ ‖_root_.Polynomial.aeval w (P n)‖) '' Metric.closedBall 0 R) := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK_ne : K.Nonempty := Metric.nonempty_closedBall.mpr hR
  have hK_bdd : ∀ n : ℕ, BddAbove ((fun z : ℂ ↦ ‖_root_.Polynomial.aeval z (P n)‖) '' K) :=
    fun n ↦ (isCompact_closedBall (0 : ℂ) R).bddAbove_image
      (((P n).continuous_aeval).norm.continuousOn)
  have hle_sup : ∀ (n : ℕ) (z : ℂ), z ∈ K →
      ‖_root_.Polynomial.aeval z (P n)‖ ≤
        sSup ((fun w : ℂ ↦ ‖_root_.Polynomial.aeval w (P n)‖) '' K) := fun n z hz ↦
    le_csSup (hK_bdd n) ⟨z, hz, rfl⟩
  refine ⟨?_, hle_sup⟩
  let N₀ : ℕ := ⌈3 * R⌉₊ + 1
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N₀)) :=
    (summable_nat_add_iff N₀).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine (summable_nat_add_iff N₀).mp (Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom)
  · exact (norm_nonneg _).trans (hle_sup (k + N₀) 0 (Metric.mem_closedBall_self hR))
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k + N₀ = m + 1 := ⟨k + ⌈3 * R⌉₊, by dsimp [N₀]; omega⟩
    rw [hm]
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hceil : 3 * R ≤ (⌈3 * R⌉₊ : ℝ) := Nat.le_ceil (3 * R)
    have hm_ge : (⌈3 * R⌉₊ : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈3 * R⌉₊ + 1 ≤ m + 1)
    exact (hdisc m z (hz.trans (by linarith))).le

private lemma shell_partial_sum_abs_sub_le {f : ℝ → ℝ} {S P : ℕ → ℝ[X]} {τ : ℕ → ℝ}
    (hS_succ : ∀ n : ℕ, S (n + 1) = S n + P n)
    (hP₀ : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |(S 1).eval x - f x| < τ 0)
    (hP_real : ∀ m : ℕ, ∀ x ∈ Set.Icc (-(((m + 1 : ℕ) : ℝ) + 3)) (((m + 1 : ℕ) : ℝ) + 3),
      |(P (m + 1)).eval x -
        carlemanCutoff (m + 1) x * (f x - (S (m + 1)).eval x)| < τ (m + 1))
    {k : ℕ} {x : ℝ}
    (hx_shell : (k = 0 ∧ |x| ≤ 2) ∨ (1 ≤ k ∧ (k : ℝ) + 1 ≤ |x| ∧ |x| ≤ (k : ℝ) + 2)) :
    ∀ m : ℕ, |(S (k + m + 1)).eval x - f x| ≤ ∑ j ∈ Finset.range (m + 1), τ (k + j) := by
  -- Step 1: Establish the base estimate at stage `k + 1` where the cutoff equals `1` (for `k ≥ 1`).
  have hx_bound : |x| ≤ (k : ℝ) + 2 := by
    rcases hx_shell with ⟨rfl, hx2⟩ | ⟨_, _, hx2⟩
    · simpa using hx2
    · exact hx2
  have hbase0 : |(S (k + 1)).eval x - f x| ≤ τ k := by
    rcases hx_shell with ⟨rfl, hx2⟩ | ⟨hk1, hx1, hx2⟩
    · exact (hP₀ x (abs_le.mp hx2)).le
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      have hx_mem : x ∈ Set.Icc (-(((m + 1 : ℕ) : ℝ) + 3)) (((m + 1 : ℕ) : ℝ) + 3) :=
        abs_le.mp (hx_bound.trans (by linarith))
      have hcut : carlemanCutoff (m + 1) x = 1 := carlemanCutoff_eq_one hx1 hx2
      have hstep := (hP_real m x hx_mem).le
      rw [hcut, one_mul] at hstep
      have heval : (S (m + 1 + 1)).eval x - f x =
          (P (m + 1)).eval x - (f x - (S (m + 1)).eval x) := by
        rw [hS_succ (m + 1), _root_.Polynomial.eval_add]
        ring
      rwa [heval]
  -- Step 2: Induct on `m`, separating the transition stage (`m = 1`) from outer stages (`m ≥ 2`).
  intro m
  induction m with
  | zero =>
    simpa using hbase0
  | succ m ih =>
    rcases m with _ | d
    · rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero]
      have hx_mem : x ∈ Set.Icc (-(((k + 1 : ℕ) : ℝ) + 3)) (((k + 1 : ℕ) : ℝ) + 3) :=
        abs_le.mp (hx_bound.trans (by push_cast; linarith))
      let ψ : ℝ := carlemanCutoff (k + 1) x
      have hψ0 : 0 ≤ 1 - ψ := sub_nonneg.mpr (carlemanCutoff_le_one (k + 1) x)
      have hψ1 : 1 - ψ ≤ 1 := sub_le_self 1 (carlemanCutoff_nonneg (k + 1) x)
      have hstep := (hP_real k x hx_mem).le
      have heval : (S (k + 1 + 1)).eval x - f x =
          (1 - ψ) * ((S (k + 1)).eval x - f x) +
            ((P (k + 1)).eval x - ψ * (f x - (S (k + 1)).eval x)) := by
        rw [hS_succ (k + 1), _root_.Polynomial.eval_add]
        ring
      rw [heval]
      calc
        |(1 - ψ) * ((S (k + 1)).eval x - f x) +
            ((P (k + 1)).eval x - ψ * (f x - (S (k + 1)).eval x))|
          ≤ |(1 - ψ) * ((S (k + 1)).eval x - f x)| +
              |(P (k + 1)).eval x - ψ * (f x - (S (k + 1)).eval x)| := abs_add_le _ _
        _ = (1 - ψ) * |(S (k + 1)).eval x - f x| +
              |(P (k + 1)).eval x - ψ * (f x - (S (k + 1)).eval x)| := by
            rw [abs_mul, abs_of_nonneg hψ0]
        _ ≤ 1 * τ k + τ (k + 1) :=
            add_le_add (mul_le_mul hψ1 hbase0 (abs_nonneg _) zero_le_one) hstep
        _ = τ k + τ (k + 1) := by ring
    · -- Step 3: For `m ≥ 2`, `x` lies inside the inner zero-cutoff ball of `carlemanCutoff`.
      rw [Finset.sum_range_succ]
      let m' : ℕ := k + d + 1
      have hx_le_n : |x| ≤ ((m' + 1 : ℕ) : ℝ) := by
        dsimp [m']
        push_cast
        linarith
      have hx_mem : x ∈ Set.Icc (-(((m' + 1 : ℕ) : ℝ) + 3)) (((m' + 1 : ℕ) : ℝ) + 3) :=
        abs_le.mp (hx_le_n.trans (by linarith))
      have hcut : carlemanCutoff (m' + 1) x = 0 := carlemanCutoff_eq_zero_of_abs_le hx_le_n
      have hstep := (hP_real m' x hx_mem).le
      rw [hcut, zero_mul, sub_zero] at hstep
      have hidx1 : k + (d + 1 + 1) + 1 = (m' + 1) + 1 := by dsimp [m']; omega
      have hidx2 : k + (d + 1) + 1 = m' + 1 := by dsimp [m']; omega
      have hidx3 : k + (d + 1 + 1) = m' + 1 := by dsimp [m']; omega
      rw [hidx1, hS_succ (m' + 1), _root_.Polynomial.eval_add, hidx3]
      rw [hidx2] at ih
      calc
        |(S (m' + 1)).eval x + (P (m' + 1)).eval x - f x|
          = |((S (m' + 1)).eval x - f x) + (P (m' + 1)).eval x| :=
            congrArg abs (by ring)
        _ ≤ |(S (m' + 1)).eval x - f x| + |(P (m' + 1)).eval x| := abs_add_le _ _
        _ ≤ (∑ j ∈ Finset.range (d + 1 + 1), τ (k + j)) + τ (m' + 1) := add_le_add ih hstep

private lemma exists_carleman_shell_index (x : ℝ) :
    ∃ k : ℕ,
      ((k = 0 ∧ |x| ≤ 2) ∨ (1 ≤ k ∧ (k : ℝ) + 1 ≤ |x| ∧ |x| ≤ (k : ℝ) + 2)) ∧
      x ∈ Set.Icc (-((k : ℝ) + 2)) ((k : ℝ) + 2) := by
  by_cases hx2 : |x| ≤ 2
  · exact ⟨0, Or.inl ⟨rfl, hx2⟩, by simpa using abs_le.mp hx2⟩
  · have hx_gt : 2 < |x| := not_le.mp hx2
    let k : ℕ := ⌊|x|⌋₊ - 1
    have hfloor_ge : 2 ≤ ⌊|x|⌋₊ := Nat.le_floor hx_gt.le
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hk_eq : (k : ℝ) + 1 = (⌊|x|⌋₊ : ℝ) := by
      have : k + 1 = ⌊|x|⌋₊ := by dsimp [k]; omega
      exact_mod_cast this
    have hlo : (k : ℝ) + 1 ≤ |x| := hk_eq ▸ Nat.floor_le (by positivity)
    have hhi : |x| ≤ (k : ℝ) + 2 := by
      have hlt := (Nat.lt_floor_add_one |x|).le
      linarith
    exact ⟨k, Or.inr ⟨hk1, hlo, hhi⟩, abs_le.mp hhi⟩

private lemma real_series_eq_and_abs_tsum_sub_lt {f ε : ℝ → ℝ} {S P : ℕ → ℝ[X]} {η τ : ℕ → ℝ}
    (hη_pos : ∀ k : ℕ, 0 < η k)
    (hη_le : ∀ k : ℕ, ∀ x ∈ Set.Icc (-((k : ℝ) + 2)) ((k : ℝ) + 2), η k ≤ ε x)
    (hτ_le : ∀ {k n : ℕ}, k ≤ n → τ n ≤ (1 / 2 ^ (n + 2) : ℝ) * η k)
    (hS_succ : ∀ n : ℕ, S (n + 1) = S n + P n)
    (hS_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, P n = S N)
    (hP_disc : ∀ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) / 3 →
      ‖_root_.Polynomial.aeval z (P (m + 1))‖ < (1 / 2 : ℝ) ^ (m + 1))
    (hP₀' : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |(S 1).eval x - f x| < τ 0)
    (hP_real : ∀ m : ℕ, ∀ x ∈ Set.Icc (-(((m + 1 : ℕ) : ℝ) + 3)) (((m + 1 : ℕ) : ℝ) + 3),
      |(P (m + 1)).eval x -
        carlemanCutoff (m + 1) x * (f x - (S (m + 1)).eval x)| < τ (m + 1))
    (x : ℝ) :
    (∑' n : ℕ, _root_.Polynomial.aeval (x : ℂ) (P n)) = ((∑' n : ℕ, (P n).eval x : ℝ) : ℂ) ∧
    |(∑' n : ℕ, (P n).eval x) - f x| < ε x := by
  obtain ⟨hsumm_sup, hle_sup⟩ :=
    summable_csSup_closedBall_of_tail_bound P hP_disc (abs_nonneg x)
  have hx_ball : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) |x| := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hsumm_eval : Summable (fun n : ℕ ↦ (P n).eval x) := by
    refine Summable.of_norm_bounded hsumm_sup fun n ↦ ?_
    have h := hle_sup n (x : ℂ) hx_ball
    have hnorm_eq : ‖_root_.Polynomial.aeval (x : ℂ) (P n)‖ = ‖(P n).eval x‖ := by
      calc
        ‖_root_.Polynomial.aeval (x : ℂ) (P n)‖ = ‖(((P n).eval x : ℝ) : ℂ)‖ :=
          congrArg norm (_root_.Polynomial.aeval_ofReal (K := ℂ) (P n) x)
        _ = ‖(P n).eval x‖ := norm_real _
    rwa [hnorm_eq] at h
  have htsum_eq : (∑' n : ℕ, _root_.Polynomial.aeval (x : ℂ) (P n)) =
      ((∑' n : ℕ, (P n).eval x : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    congr 1
    ext n
    exact _root_.Polynomial.aeval_ofReal (K := ℂ) (P n) x
  refine ⟨htsum_eq, ?_⟩
  obtain ⟨k, hx_shell, hx_Icc⟩ := exists_carleman_shell_index x
  have hshell := shell_partial_sum_abs_sub_le hS_succ hP₀' hP_real hx_shell
  have hηx : η k ≤ ε x := hη_le k x hx_Icc
  have hη_pos_k : 0 < η k := hη_pos k
  have hpartial_le : ∀ m : ℕ, |(S (k + m + 1)).eval x - f x| ≤ η k / 2 := by
    intro m
    have hsum_le : ∑ j ∈ Finset.range (m + 1), τ (k + j) ≤ η k / 2 := by
      calc
        ∑ j ∈ Finset.range (m + 1), τ (k + j)
          ≤ ∑ j ∈ Finset.range (m + 1), (1 / 2 ^ (k + j + 2) : ℝ) * η k :=
            Finset.sum_le_sum fun j _ ↦ hτ_le (Nat.le_add_right k j)
        _ = (η k / 2 ^ (k + 2)) * ∑ j ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show k + j + 2 = (k + 2) + j by omega, pow_add, one_div_pow]
            ring
        _ ≤ (η k / 2 ^ (k + 2)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geometric_half_le_two (m + 1)) (by positivity)
        _ = η k / 2 ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ η k / 2 := by
            have hpow : (2 : ℝ) ≤ 2 ^ (k + 1) := by
              simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                (Nat.succ_le_succ (Nat.zero_le k)))
            exact div_le_div_of_nonneg_left hη_pos_k.le (by positivity) hpow
    exact (hshell m).trans hsum_le
  have htend_N : Filter.Tendsto (fun N : ℕ ↦ (S N).eval x) Filter.atTop
      (𝓝 (∑' n : ℕ, (P n).eval x)) := by
    refine hsumm_eval.hasSum.tendsto_sum_nat.congr fun N ↦ ?_
    rw [← _root_.Polynomial.eval_finsetSum, hS_sum N]
  have htend_subseq : Filter.Tendsto
      (fun m : ℕ ↦ |(S (k + m + 1)).eval x - f x|) Filter.atTop
      (𝓝 |(∑' n : ℕ, (P n).eval x) - f x|) := by
    have hidx : Filter.Tendsto (fun m : ℕ ↦ k + m + 1) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun m hm ↦ ?_⟩
      omega
    exact ((htend_N.comp hidx).sub tendsto_const_nhds).abs
  have hlim_le : |(∑' n : ℕ, (P n).eval x) - f x| ≤ η k / 2 :=
    le_of_tendsto' htend_subseq hpartial_le
  linarith

/-- **Carleman's Global Approximation Theorem (Real-Polynomial-Series Form)**: for every continuous
function `f : ℝ → ℝ` and every continuous strictly positive error profile `ε : ℝ → ℝ`, there exists
a sequence of real polynomials `P : ℕ → ℝ[X]` such that:
1. For every `R ≥ 0`, the closed-disc supremum norms `sup_{‖z‖ ≤ R} ‖P_n(z)‖` are summable;
2. The polynomial partial sums converge locally uniformly on `ℂ` to `g(z) = ∑' n, P_n(z)`;
3. The sum `g : ℂ → ℂ` is entire holomorphic (`Differentiable ℂ g`);
4. On `ℝ`, `g` has zero imaginary part and approximates `f` strictly within `ε x`. -/
theorem exists_real_polynomial_series_carleman {f ε : ℝ → ℝ} (hf : Continuous f)
    (hε : Continuous ε) (hεp : ∀ x : ℝ, 0 < ε x) :
    ∃ P : ℕ → ℝ[X],
      (∀ R : ℝ, 0 ≤ R →
        Summable fun n : ℕ ↦ sSup ((fun z : ℂ ↦ ‖_root_.Polynomial.aeval z (P n)‖) ''
          Metric.closedBall 0 R)) ∧
      TendstoLocallyUniformly
        (fun (N : ℕ) (z : ℂ) ↦ ∑ n ∈ Finset.range N, _root_.Polynomial.aeval z (P n))
        (fun z : ℂ ↦ ∑' n : ℕ, _root_.Polynomial.aeval z (P n))
        Filter.atTop ∧
      Differentiable ℂ (fun z : ℂ ↦ ∑' n : ℕ, _root_.Polynomial.aeval z (P n)) ∧
      (∀ x : ℝ, (∑' n : ℕ, _root_.Polynomial.aeval (x : ℂ) (P n)).im = 0) ∧
      (∀ x : ℝ, |(∑' n : ℕ, _root_.Polynomial.aeval (x : ℂ) (P n)).re - f x| < ε x) ∧
      (∀ x : ℝ, ‖(∑' n : ℕ, _root_.Polynomial.aeval (x : ℂ) (P n)) - (f x : ℂ)‖ < ε x) := by
  -- Step 1: Choose positive shell minima `η_k` on `[-(k+2), k+2]` and geometric tolerances `τ_n`.
  have hmin_exists : ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ Set.Icc (-((k : ℝ) + 2)) ((k : ℝ) + 2), η ≤ ε x := by
    intro k
    have hne : (Set.Icc (-((k : ℝ) + 2)) ((k : ℝ) + 2)).Nonempty :=
      ⟨0, by constructor <;> linarith⟩
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn hne hε.continuousOn
    exact ⟨ε x₀, hεp x₀, fun x hx ↦ hx₀ hx⟩
  choose η hη_pos hη_le using hmin_exists
  let τ : ℕ → ℝ := fun n ↦
    (1 / 2 ^ (n + 2) : ℝ) * (Finset.image η (Finset.range (n + 1))).min' (by simp)
  have hτ_pos : ∀ n : ℕ, 0 < τ n := by
    intro n
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.image η (Finset.range (n + 1))) (by simp))
    dsimp [τ]
    rw [← hk_eq]
    exact mul_pos (by positivity) (hη_pos k)
  have hτ_le : ∀ {k n : ℕ}, k ≤ n → τ n ≤ (1 / 2 ^ (n + 2) : ℝ) * η k := by
    intro k n hkn
    dsimp [τ]
    refine mul_le_mul_of_nonneg_left (Finset.min'_le _ (η k) ?_) (by positivity)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), rfl⟩
  -- Step 2: Construct `P_n` recursively using Weierstrass on `[-2, 2]` and the Gaussian kernel.
  obtain ⟨P₀, hP₀⟩ :=
    exists_polynomial_near_of_continuousOn (-2) 2 f hf.continuousOn (τ 0) (hτ_pos 0)
  have hstep_exists : ∀ (m : ℕ) (Q : ℝ[X]), ∃ P_next : ℝ[X],
      (∀ x ∈ Set.Icc (-(((m + 1 : ℕ) : ℝ) + 3)) (((m + 1 : ℕ) : ℝ) + 3),
        |P_next.eval x - carlemanCutoff (m + 1) x * (f x - Q.eval x)| < τ (m + 1)) ∧
      (∀ z : ℂ, ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) / 3 →
        ‖_root_.Polynomial.aeval z P_next‖ < (1 / 2 : ℝ) ^ (m + 1)) := by
    intro m Q
    exact exists_polynomial_abs_eval_sub_lt_and_norm_aeval_lt
      (R := ((m + 1 : ℕ) : ℝ)) (B := ((m + 1 : ℕ) : ℝ) + 3) (M := ((m + 1 : ℕ) : ℝ) + 3)
      (by positivity) (by linarith) le_rfl
      ((continuous_carlemanCutoff (m + 1)).mul (hf.sub Q.continuous))
      (fun t ht ↦ by simp [carlemanCutoff_eq_zero_of_abs_le ht])
      (fun t ht ↦ by simp [carlemanCutoff_eq_zero_of_le_abs ht])
      (hτ_pos (m + 1)) (by positivity)
  choose nextPoly hnext_real hnext_disc using hstep_exists
  let S : ℕ → ℝ[X] := fun n ↦
    Nat.rec 0 (fun j Sj ↦ Nat.casesOn j P₀ (fun m ↦ Sj + nextPoly m Sj)) n
  let P : ℕ → ℝ[X] := fun n ↦ Nat.casesOn n P₀ (fun m ↦ nextPoly m (S (m + 1)))
  have hS_succ : ∀ n : ℕ, S (n + 1) = S n + P n := by
    intro n
    cases n with
    | zero => simp [S, P]
    | succ m => rfl
  have hS_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, P n = S N := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih => rw [Finset.sum_range_succ, ih, hS_succ N]
  have hP_disc : ∀ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) / 3 →
      ‖_root_.Polynomial.aeval z (P (m + 1))‖ < (1 / 2 : ℝ) ^ (m + 1) :=
    fun m ↦ hnext_disc m (S (m + 1))
  have hP_real : ∀ m : ℕ, ∀ x ∈ Set.Icc (-(((m + 1 : ℕ) : ℝ) + 3)) (((m + 1 : ℕ) : ℝ) + 3),
      |(P (m + 1)).eval x -
        carlemanCutoff (m + 1) x * (f x - (S (m + 1)).eval x)| < τ (m + 1) :=
    fun m ↦ hnext_real m (S (m + 1))
  have hS1 : S 1 = P₀ := by simp [S]
  have hP₀' : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |(S 1).eval x - f x| < τ 0 := by
    simpa [hS1] using hP₀
  -- Step 3: Prove locally uniform convergence on `ℂ` and entirety via the Weierstrass M-test.
  have hloc_unif : TendstoLocallyUniformly
      (fun (N : ℕ) (z : ℂ) ↦ ∑ n ∈ Finset.range N, _root_.Polynomial.aeval z (P n))
      (fun z : ℂ ↦ ∑' n : ℕ, _root_.Polynomial.aeval z (P n)) Filter.atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let R' : ℝ := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    have hKR' : K ⊆ Metric.closedBall (0 : ℂ) R' :=
      hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
    obtain ⟨hsumm, hle⟩ := summable_csSup_closedBall_of_tail_bound P hP_disc hR'
    exact (tendstoUniformlyOn_tsum_nat hsumm hle).mono hKR'
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ ∑' n : ℕ, _root_.Polynomial.aeval z (P n)) := by
    rw [← differentiableOn_univ]
    refine (tendstoLocallyUniformlyOn_univ.mpr hloc_unif).differentiableOn ?_ isOpen_univ
    refine Filter.Eventually.of_forall fun N ↦ ?_
    exact DifferentiableOn.fun_sum fun n _ ↦ (P n).differentiableOn_aeval
  -- Step 4: Verify real-valuedness on `ℝ` and the strict pointwise Carleman error bound.
  have hreal_series : ∀ x : ℝ,
      (∑' n : ℕ, _root_.Polynomial.aeval (x : ℂ) (P n)) = ((∑' n : ℕ, (P n).eval x : ℝ) : ℂ) ∧
      |(∑' n : ℕ, (P n).eval x) - f x| < ε x :=
    real_series_eq_and_abs_tsum_sub_lt hη_pos hη_le hτ_le hS_succ hS_sum hP_disc hP₀' hP_real
  refine ⟨P, fun R hR ↦ (summable_csSup_closedBall_of_tail_bound P hP_disc hR).1,
    hloc_unif, hdiff, ?_, ?_, ?_⟩
  · intro x
    rw [(hreal_series x).1, ofReal_im]
  · intro x
    rw [(hreal_series x).1, ofReal_re]
    exact (hreal_series x).2
  · intro x
    rw [(hreal_series x).1, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact (hreal_series x).2

/-- **Carleman's Global Approximation Theorem (Real-Valued Entire Form)**: for every continuous
`f : ℝ → ℝ` and every continuous `ε : ℝ → ℝ` with `∀ x, 0 < ε x`, there exists an entire function
`g : ℂ → ℂ` real-valued on `ℝ` (`∀ x : ℝ, (g x).im = 0`) satisfying `|(g x).re - f x| < ε x` and
`‖g x - (f x : ℂ)‖ < ε x` for all `x : ℝ`. -/
theorem exists_differentiable_real_carleman {f ε : ℝ → ℝ} (hf : Continuous f)
    (hε : Continuous ε) (hεp : ∀ x : ℝ, 0 < ε x) :
    ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧
      (∀ x : ℝ, (g x).im = 0) ∧
      (∀ x : ℝ, |(g x).re - f x| < ε x) ∧
      (∀ x : ℝ, ‖g x - (f x : ℂ)‖ < ε x) := by
  obtain ⟨P, _, _, hdiff, him, hre, hnorm⟩ :=
    exists_real_polynomial_series_carleman hf hε hεp
  exact ⟨fun z ↦ ∑' n : ℕ, _root_.Polynomial.aeval z (P n), hdiff, him, hre, hnorm⟩

/-- **Carleman's Global Approximation Theorem (Complex-Valued Form)**: for every continuous
`F : ℝ → ℂ` and every continuous `ε : ℝ → ℝ` with `∀ x, 0 < ε x`, there exists an entire function
`g : ℂ → ℂ` such that `‖g x - F x‖ < ε x` for all `x : ℝ`. -/
theorem exists_differentiable_complex_carleman {F : ℝ → ℂ} {ε : ℝ → ℝ} (hF : Continuous F)
    (hε : Continuous ε) (hεp : ∀ x : ℝ, 0 < ε x) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ x : ℝ, ‖g x - F x‖ < ε x := by
  have hε2_cont : Continuous (fun x : ℝ ↦ ε x / 2) := hε.div_const 2
  have hε2_pos : ∀ x : ℝ, 0 < ε x / 2 := fun x ↦ half_pos (hεp x)
  obtain ⟨g₁, hg₁_diff, _, _, hg₁_err⟩ :=
    exists_differentiable_real_carleman (continuous_re.comp hF) hε2_cont hε2_pos
  obtain ⟨g₂, hg₂_diff, _, _, hg₂_err⟩ :=
    exists_differentiable_real_carleman (continuous_im.comp hF) hε2_cont hε2_pos
  refine ⟨fun z : ℂ ↦ g₁ z + g₂ z * I, hg₁_diff.add (hg₂_diff.mul_const I), fun x ↦ ?_⟩
  have hdecomp : (g₁ x + g₂ x * I) - F x =
      (g₁ x - ((F x).re : ℂ)) + (g₂ x - ((F x).im : ℂ)) * I := by
    conv_lhs => rhs; rw [← re_add_im (F x)]
    ring
  rw [hdecomp]
  calc
    ‖(g₁ x - ((F x).re : ℂ)) + (g₂ x - ((F x).im : ℂ)) * I‖
      ≤ ‖g₁ x - ((F x).re : ℂ)‖ + ‖(g₂ x - ((F x).im : ℂ)) * I‖ := norm_add_le _ _
    _ = ‖g₁ x - ((F x).re : ℂ)‖ + ‖g₂ x - ((F x).im : ℂ)‖ := by rw [norm_mul, norm_I, mul_one]
    _ < ε x / 2 + ε x / 2 := add_lt_add (hg₁_err x) (hg₂_err x)
    _ = ε x := add_halves (ε x)

private lemma inv_one_add_sq_pos (x : ℝ) : 0 < (1 + x ^ 2)⁻¹ :=
  inv_pos.mpr (by positivity)

private lemma continuous_inv_one_add_sq : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
  (continuous_const.add (continuous_pow 2)).inv₀ fun x ↦ (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'

private lemma tendsto_inv_one_add_sq_cocompact :
    Filter.Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Filter.cocompact ℝ) (𝓝 0) := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) (Filter.cocompact ℝ) Filter.atTop := by
    have hnorm := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_norm_cocompact_atTop (E := ℝ))
    simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using hnorm
  have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + x ^ 2) (Filter.cocompact ℝ) Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 hsq
  simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp h1

/-- **Asymptotic Tangential Carleman Approximation (Real-Valued Form)**: for every continuous
`f : ℝ → ℝ`, there exists an entire function `g : ℂ → ℂ` real-valued on `ℝ`
(`∀ x : ℝ, (g x).im = 0`) such that both `(g x).re - f x → 0` and `g x - (f x : ℂ) → 0` along
`Filter.cocompact ℝ` (as `|x| → ∞`). -/
theorem exists_differentiable_real_tendsto_cocompact_sub {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧
      (∀ x : ℝ, (g x).im = 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ (g x).re - f x) (Filter.cocompact ℝ) (𝓝 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ g x - (f x : ℂ)) (Filter.cocompact ℝ) (𝓝 0) := by
  obtain ⟨g, hg_diff, hg_im, hg_re, hg_norm⟩ :=
    exists_differentiable_real_carleman hf continuous_inv_one_add_sq inv_one_add_sq_pos
  refine ⟨g, hg_diff, hg_im, tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) tendsto_inv_one_add_sq_cocompact
    rw [Real.norm_eq_abs]
    exact (hg_re x).le
  · exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ (hg_norm x).le)
      tendsto_inv_one_add_sq_cocompact

/-- **Asymptotic Tangential Carleman Approximation (Complex-Valued Form)**: for every continuous
`F : ℝ → ℂ`, there exists an entire function `g : ℂ → ℂ` such that `g x - F x → 0` along
`Filter.cocompact ℝ` (as `|x| → ∞`). -/
theorem exists_differentiable_complex_tendsto_cocompact_sub {F : ℝ → ℂ} (hF : Continuous F) :
    ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧
      Filter.Tendsto (fun x : ℝ ↦ g x - F x) (Filter.cocompact ℝ) (𝓝 0) := by
  obtain ⟨g, hg_diff, hg_err⟩ :=
    exists_differentiable_complex_carleman hF continuous_inv_one_add_sq inv_one_add_sq_pos
  refine ⟨g, hg_diff, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ (hg_err x).le)
    tendsto_inv_one_add_sq_cocompact

-- Non-vacuity sanity check: asymptotic tangential Carleman approximation of `(1 + x ^ 2)⁻¹`.
example :
    ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧
      (∀ x : ℝ, (g x).im = 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ (g x).re - (1 + x ^ 2)⁻¹) (Filter.cocompact ℝ) (𝓝 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ g x - (((1 + x ^ 2)⁻¹ : ℝ) : ℂ)) (Filter.cocompact ℝ) (𝓝 0) :=
  exists_differentiable_real_tendsto_cocompact_sub continuous_inv_one_add_sq

end PaperLib.Complex

end CarlemanGlobalApproximation
