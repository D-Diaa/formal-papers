/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.NOFDiscrepancy
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Probability.PMF

import CslibFrontier.Computability.Communication.NOF.Cube
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Babai–Nisan–Szegedy Iterated Cauchy–Schwarz Cube-Norm Inequality

This module formalizes complex NOF cylinder-intersection discrepancy, combinatorial cube-norm
expectations, and the Babai–Nisan–Szegedy (BNS) iterated Cauchy–Schwarz cube-norm inequality in
both real (`[-1, 1]`) and complex phase forms on top of
`PaperLib.Computability.CommunicationComplexity.NOFDiscrepancy`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Complex NOF discrepancy**: `complexCylinderDiscrepancy`, `complexNofDiscrepancy`, basic
   bounds (`complexNofDiscrepancy_nonneg`, `complexNofDiscrepancy_le_one`), and compatibility with
   real-valued functions (`complexNofDiscrepancy_ofReal`).
2. **Combinatorial cube-norm expectations**: `nofCubeCorner`, `realCubeNorm`, and `complexCubeNorm`
   (conjugating at odd-Hamming-weight corners), together with reality and nonnegativity of
   `complexCubeNorm` (`complexCubeNorm_im_eq_zero`, `complexCubeNorm_re_nonneg`).
3. **BNS iterated Cauchy–Schwarz cube-norm inequalities**:
   `nofDiscrepancy_uniform_pow_le_realCubeNorm` ($\mathrm{disc}(f)^{2^k} \le
   \mathcal{E}_{\mathrm{cube}}(f)$) and `complexNofDiscrepancy_uniform_pow_le_complexCubeNorm`
   ($\mathrm{disc}^{\mathbb{C}}(f)^{2^k} \le
   \mathrm{Re}\,\mathcal{E}_{\mathrm{cube}}^{\mathbb{C}}(f)$).

## Main definitions

- `PaperLib.CommunicationComplexity.complexCylinderDiscrepancy`,
  `PaperLib.CommunicationComplexity.complexNofDiscrepancy`: complex-valued NOF discrepancy.
- `PaperLib.CommunicationComplexity.nofCubeCorner`,
  `PaperLib.CommunicationComplexity.realCubeNorm`,
  `PaperLib.CommunicationComplexity.complexCubeNorm`: combinatorial cube corners and cube-norm
  expectations.

## Main results

- `PaperLib.CommunicationComplexity.nofDiscrepancy_uniform_pow_le_realCubeNorm`,
  `PaperLib.CommunicationComplexity.nofDiscrepancy_uniform_pow_le_realCubeNorm_of_mem_Icc`:
  real BNS cube-norm inequality.
- `PaperLib.CommunicationComplexity.complexCubeNorm_im_eq_zero`,
  `PaperLib.CommunicationComplexity.complexCubeNorm_re_nonneg`,
  `PaperLib.CommunicationComplexity.complexNofDiscrepancy_uniform_pow_le_complexCubeNorm`:
  complex phase BNS cube-norm inequality.

## References

- L. Babai, N. Nisan, and M. Szegedy, *Multiparty protocols, pseudorandom generators for
  Logspace, and time-space trade-offs*, J. Comput. System Sci. **45** (1992), no. 2, 204–232,
  `doi:10.1016/0022-0000(92)90047-M`, `Zbl 0769.68040`.
- F. R. K. Chung, *Quasi-random classes of hypergraphs*, Random Structures Algorithms **1** (1990),
  363–382, `Zbl 0712.05044`.
- R. Raz, *The BNS–Chung criterion for multi-party communication complexity*, Comput. Complexity
  **9** (2000), 113–122, `Zbl 0963.68065`.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  `ISBN 978-3-642-24507-7`, `Zbl 1235.94005`.

## Tags

communication complexity, number-on-the-forehead, discrepancy, cube norm,
Babai-Nisan-Szegedy, Cauchy-Schwarz
-/

public section

open CommunicationComplexity Finset Function
open scoped BigOperators

namespace PaperLib.CommunicationComplexity

/-! ### Complex NOF Discrepancy and Combinatorial Cubes -/

section ComplexDiscrepancyAndCubes

variable {k : ℕ} {X : Fin k → Type*}

private lemma pmf_sum_toReal_eq_one_cn {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, (μ x).toReal = 1 := by
  have hsum : ∑ x : α, μ x = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hreal : (∑ x : α, μ x).toReal = 1 := by rw [hsum]; simp
  rwa [ENNReal.toReal_sum (fun x _ ↦ μ.apply_ne_top x)] at hreal

/-- Complex cylinder discrepancy `‖∑_{x ∈ R} μ(x) f(x)‖` of a complex-valued function `f` on
`R ⊆ ∀ j, X j` under `μ`. -/
noncomputable def complexCylinderDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ)
    (R : Set (∀ j : Fin k, X j)) : ℝ :=
  ‖∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ ((μ y).toReal : ℂ) * f y) x‖

/-- Definitional unfolding of `complexCylinderDiscrepancy`. -/
lemma complexCylinderDiscrepancy_def [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ)
    (R : Set (∀ j : Fin k, X j)) :
    complexCylinderDiscrepancy μ f R =
      ‖∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ ((μ y).toReal : ℂ) * f y) x‖ := by
  unfold complexCylinderDiscrepancy; rfl

/-- `complexCylinderDiscrepancy` is always nonnegative. -/
theorem complexCylinderDiscrepancy_nonneg [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ)
    (R : Set (∀ j : Fin k, X j)) : 0 ≤ complexCylinderDiscrepancy μ f R := norm_nonneg _

/-- `complexCylinderDiscrepancy` on `∅` is `0`. -/
@[simp, grind =] theorem complexCylinderDiscrepancy_empty [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) :
    complexCylinderDiscrepancy μ f ∅ = 0 := by
  simp [complexCylinderDiscrepancy_def]

/-- `complexCylinderDiscrepancy` of a real-valued function lifted to `ℂ` agrees with
`cylinderDiscrepancy`. -/
theorem complexCylinderDiscrepancy_ofReal [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ)
    (R : Set (∀ j : Fin k, X j)) :
    complexCylinderDiscrepancy μ (fun x ↦ (f x : ℂ)) R = cylinderDiscrepancy μ f R := by
  rw [complexCylinderDiscrepancy_def, cylinderDiscrepancy_def]
  have hsum :
      (∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ ((μ y).toReal : ℂ) * (f y : ℂ)) x) =
      ((∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ (μ y).toReal * f y) x : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]

/-- Complex NOF discrepancy of `f : (∀ j, X j) → ℂ` under `μ`. -/
noncomputable def complexNofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) : ℝ :=
  sSup {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
    d = complexCylinderDiscrepancy μ f R}

/-- Definitional unfolding of `complexNofDiscrepancy`. -/
lemma complexNofDiscrepancy_def [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) :
    complexNofDiscrepancy μ f =
      sSup {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
        d = complexCylinderDiscrepancy μ f R} := by
  unfold complexNofDiscrepancy; rfl

private lemma complexNofDiscrepancy_set_nonempty [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) :
    {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      d = complexCylinderDiscrepancy μ f R}.Nonempty :=
  ⟨complexCylinderDiscrepancy μ f Set.univ, Set.univ, isCylinderIntersection_univ, rfl⟩

private lemma complexNofDiscrepancy_set_finite [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) :
    {d : ℝ | ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      d = complexCylinderDiscrepancy μ f R}.Finite := by
  have hfin : (Set.univ : Set (Set (∀ j : Fin k, X j))).Finite := Set.finite_univ
  exact (hfin.image (complexCylinderDiscrepancy μ f)).subset
    fun d ⟨R, _, hd⟩ ↦ ⟨R, Set.mem_univ R, hd.symm⟩

/-- `complexNofDiscrepancy` is attained by some cylinder intersection `R`. -/
theorem exists_complexCylinderDiscrepancy_eq_complexNofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) :
    ∃ R : Set (∀ j : Fin k, X j), IsCylinderIntersection R ∧
      complexCylinderDiscrepancy μ f R = complexNofDiscrepancy μ f := by
  have hmem := (complexNofDiscrepancy_set_finite μ f).isCompact.sSup_mem
    (complexNofDiscrepancy_set_nonempty μ f)
  rcases hmem with ⟨R, hR, hEq⟩
  exact ⟨R, hR, hEq.symm⟩

/-- Every cylinder intersection has complex discrepancy at most `complexNofDiscrepancy μ f`. -/
theorem complexCylinderDiscrepancy_le_complexNofDiscrepancy [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ)
    {R : Set (∀ j : Fin k, X j)} (hR : IsCylinderIntersection R) :
    complexCylinderDiscrepancy μ f R ≤ complexNofDiscrepancy μ f :=
  le_csSup (complexNofDiscrepancy_set_finite μ f).bddAbove ⟨R, hR, rfl⟩

/-- `complexNofDiscrepancy` is always nonnegative. -/
theorem complexNofDiscrepancy_nonneg [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℂ) :
    0 ≤ complexNofDiscrepancy μ f :=
  (complexCylinderDiscrepancy_nonneg μ f Set.univ).trans
    (complexCylinderDiscrepancy_le_complexNofDiscrepancy μ f isCylinderIntersection_univ)

/-- If `∀ x, ‖f x‖ ≤ 1`, then `complexNofDiscrepancy μ f ≤ 1`. -/
theorem complexNofDiscrepancy_le_one [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) {f : (∀ j : Fin k, X j) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    complexNofDiscrepancy μ f ≤ 1 := by
  refine csSup_le (complexNofDiscrepancy_set_nonempty μ f) fun d ⟨R, _, hd⟩ ↦ ?_
  rw [hd, complexCylinderDiscrepancy_def]
  calc ‖∑ x : ∀ j : Fin k, X j, R.indicator (fun y ↦ ((μ y).toReal : ℂ) * f y) x‖
      ≤ ∑ x : ∀ j : Fin k, X j, ‖R.indicator (fun y ↦ ((μ y).toReal : ℂ) * f y) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x : ∀ j : Fin k, X j, (μ x).toReal := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : x ∈ R
        · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf x)
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact ENNReal.toReal_nonneg
    _ = 1 := pmf_sum_toReal_eq_one_cn μ

/-- Complex NOF discrepancy of a real-valued function lifted to `ℂ` equals `nofDiscrepancy`. -/
theorem complexNofDiscrepancy_ofReal [Fintype (∀ j : Fin k, X j)]
    (μ : PMF (∀ j : Fin k, X j)) (f : (∀ j : Fin k, X j) → ℝ) :
    complexNofDiscrepancy μ (fun x ↦ (f x : ℂ)) = nofDiscrepancy μ f := by
  simp only [complexNofDiscrepancy_def, nofDiscrepancy_def, complexCylinderDiscrepancy_ofReal]

/-- The corner of the combinatorial cube spanned by `a, b : ∀ j, X j` at binary selector
`u : Fin k → Bool`: `nofCubeCorner a b u j = if u j then b j else a j`. -/
@[expose] def nofCubeCorner (a b : ∀ j : Fin k, X j) (u : Fin k → Bool) : ∀ j : Fin k, X j :=
  fun j ↦ if u j then b j else a j

/-- Coordinate evaluation of `nofCubeCorner`. -/
@[simp, grind =] lemma nofCubeCorner_apply (a b : ∀ j : Fin k, X j) (u : Fin k → Bool)
    (j : Fin k) : nofCubeCorner a b u j = if u j then b j else a j := rfl

/-- At the all-`false` selector, `nofCubeCorner` returns `a`. -/
@[simp, grind =] lemma nofCubeCorner_false (a b : ∀ j : Fin k, X j) :
    nofCubeCorner a b (fun _ ↦ false) = a := by
  funext j; simp

/-- At the all-`true` selector, `nofCubeCorner` returns `b`. -/
@[simp, grind =] lemma nofCubeCorner_true (a b : ∀ j : Fin k, X j) :
    nofCubeCorner a b (fun _ ↦ true) = b := by
  funext j; simp

private def cornerSubsetEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun u := Finset.univ.filter fun j ↦ u j = true
  invFun S j := decide (j ∈ S)
  left_inv u := by
    funext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases u j <;> decide
  right_inv S := by
    ext j
    simp

private lemma cornerSubsetEquiv_piecewise (a b : ∀ j : Fin k, X j) (u : Fin k → Bool) :
    (cornerSubsetEquiv k u).piecewise b a = nofCubeCorner a b u := by
  funext j
  simp only [cornerSubsetEquiv, Equiv.coe_fn_mk, Finset.piecewise, Finset.mem_filter,
    Finset.mem_univ, true_and, nofCubeCorner_apply]

private lemma prod_nofCubeCorner_eq_prod_powerset {M : Type*} [CommMonoid M]
    (a b : ∀ j : Fin k, X j) (G : (∀ j : Fin k, X j) → M) :
    (∏ u : Fin k → Bool, G (nofCubeCorner a b u)) =
      ∏ S : Finset (Fin k), G (S.piecewise b a) := by
  refine Fintype.prod_equiv (cornerSubsetEquiv k) _ _ fun u ↦ ?_
  rw [cornerSubsetEquiv_piecewise]

/-- Real Babai–Nisan–Szegedy cube-norm expectation
`𝔼_{a, b} [∏_{u ∈ {0,1}^k} f (nofCubeCorner a b u)]`. -/
noncomputable def realCubeNorm [∀ j : Fin k, Fintype (X j)]
    (f : (∀ j : Fin k, X j) → ℝ) : ℝ :=
  𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
    ∏ u : Fin k → Bool, f (nofCubeCorner a b u)

/-- Definitional unfolding of `realCubeNorm`. -/
lemma realCubeNorm_def [∀ j : Fin k, Fintype (X j)] (f : (∀ j : Fin k, X j) → ℝ) :
    realCubeNorm f =
      𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
        ∏ u : Fin k → Bool, f (nofCubeCorner a b u) := by
  unfold realCubeNorm; rfl

/-- Equivalent `Finset.powerset` formulation of `realCubeNorm`. -/
lemma realCubeNorm_eq_powerset [∀ j : Fin k, Fintype (X j)] (f : (∀ j : Fin k, X j) → ℝ) :
    realCubeNorm f =
      𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
        ∏ S : Finset (Fin k), f (S.piecewise b a) := by
  rw [realCubeNorm_def]
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ ?_
  exact prod_nofCubeCorner_eq_prod_powerset a b f

/-- If `∀ x, |f x| ≤ 1`, then `|realCubeNorm f| ≤ 1` (and in particular `realCubeNorm f ≤ 1`). -/
theorem abs_realCubeNorm_le_one [∀ j : Fin k, Fintype (X j)]
    {f : (∀ j : Fin k, X j) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |realCubeNorm f| ≤ 1 := by
  rw [realCubeNorm_def]
  rcases isEmpty_or_nonempty (∀ j : Fin k, X j) with h | h
  · simp
  · refine (Finset.abs_expect_le _ _).trans ?_
    refine Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_
    refine (Finset.abs_expect_le _ _).trans ?_
    refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun u _ ↦ hf _

/-- If `∀ x, f x ∈ Set.Icc (-1 : ℝ) 1`, then `realCubeNorm f ≤ 1`. -/
theorem realCubeNorm_le_one [∀ j : Fin k, Fintype (X j)]
    {f : (∀ j : Fin k, X j) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    realCubeNorm f ≤ 1 :=
  (le_abs_self _).trans (abs_realCubeNorm_le_one fun x ↦ abs_le.mpr (hf x))

end ComplexDiscrepancyAndCubes

/-! ### Babai–Nisan–Szegedy Iterated Cauchy–Schwarz Cube-Norm Inequalities -/

section BNSCubeNormInequalities

variable {k : ℕ} {X : Fin k → Type*}

/-- **Babai–Nisan–Szegedy Iterated Cauchy–Schwarz Cube-Norm Inequality (Real Form)**: for `1 ≤ k`,
nonempty finite input spaces `X j`, and any `f : (∀ j, X j) → ℝ`,
`nofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype _) f ^ (2 ^ k) ≤ realCubeNorm f`. -/
theorem nofDiscrepancy_uniform_pow_le_realCubeNorm (hk : 1 ≤ k)
    [∀ j : Fin k, Fintype (X j)] [∀ j : Fin k, Nonempty (X j)]
    (f : (∀ j : Fin k, X j) → ℝ) :
    nofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) f ^ (2 ^ k) ≤
      realCubeNorm f := by
  classical
  rcases exists_cylinderDiscrepancy_eq_nofDiscrepancy
    (Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) f with ⟨R, hR, hEq⟩
  rcases isCylinderIntersection_iff_exists_indicators.mp hR with ⟨g, hg_upd, hg01, hR_ind⟩
  have heven : Even (2 ^ k) := (Nat.even_pow' (by omega)).mpr even_two
  rw [← hEq, cylinderDiscrepancy_def, heven.pow_abs]
  have hsum :
      (∑ x : ∀ j : Fin k, X j,
        R.indicator (fun y ↦
          ((Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) y).toReal * f y) x) =
      𝔼 x : ∀ j : Fin k, X j, f x * ∏ i : Fin k, g i x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · have hprod : (∏ i : Fin k, g i x) = 1 := (hR_ind x).mp hx
      rw [Set.indicator_of_mem hx, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, hprod, mul_one, div_eq_inv_mul]
    · have hprod : (∏ i : Fin k, g i x) = 0 := by
        by_contra hne
        have hall : ∀ i : Fin k, g i x = 1 := by
          intro i
          rcases hg01 i x with h0 | h1
          · exfalso; exact hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          · exact h1
        exact hx ((hR_ind x).mpr (Finset.prod_eq_one fun i _ ↦ hall i))
      rw [Set.indicator_of_notMem hx, hprod, mul_zero, zero_div]
  rw [hsum, realCubeNorm_eq_powerset]
  have hg1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ x, |g i x| ≤ 1 := by
    intro i _ x
    rcases hg01 i x with h | h <;> simp [h]
  have hcube := Cslib.Communication.NOF.pow_expect_mul_prod_le
    (Finset.univ : Finset (Fin k)) f g (fun i _ ↦ hg_upd i) hg1
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] using hcube

/-- Specialization of `nofDiscrepancy_uniform_pow_le_realCubeNorm` to `f : (∀ j, X j) → [-1, 1]`.
-/
theorem nofDiscrepancy_uniform_pow_le_realCubeNorm_of_mem_Icc (hk : 1 ≤ k)
    [∀ j : Fin k, Fintype (X j)] [∀ j : Fin k, Nonempty (X j)]
    (f : (∀ j : Fin k, X j) → ℝ) (_hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    nofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) f ^ (2 ^ k) ≤
      realCubeNorm f :=
  nofDiscrepancy_uniform_pow_le_realCubeNorm hk f

/-- For `1 ≤ k` and nonempty finite `X j`, `realCubeNorm f` is always nonnegative. -/
theorem realCubeNorm_nonneg (hk : 1 ≤ k) [∀ j : Fin k, Fintype (X j)]
    [∀ j : Fin k, Nonempty (X j)] (f : (∀ j : Fin k, X j) → ℝ) :
    0 ≤ realCubeNorm f :=
  (pow_nonneg (nofDiscrepancy_nonneg _ f) _).trans (nofDiscrepancy_uniform_pow_le_realCubeNorm hk f)

/-- Complex Babai–Nisan–Szegedy cube-norm expectation, conjugating at odd-Hamming-weight corners
`u : Fin k → Bool`. -/
noncomputable def complexCubeNorm [∀ j : Fin k, Fintype (X j)]
    (f : (∀ j : Fin k, X j) → ℂ) : ℂ :=
  𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
    ∏ u : Fin k → Bool,
      if Even (Finset.univ.filter fun j ↦ u j = true).card then
        f (nofCubeCorner a b u)
      else star (f (nofCubeCorner a b u))

/-- Definitional unfolding of `complexCubeNorm`. -/
lemma complexCubeNorm_def [∀ j : Fin k, Fintype (X j)] (f : (∀ j : Fin k, X j) → ℂ) :
    complexCubeNorm f =
      𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
        ∏ u : Fin k → Bool,
          if Even (Finset.univ.filter fun j ↦ u j = true).card then
            f (nofCubeCorner a b u)
          else star (f (nofCubeCorner a b u)) := by
  unfold complexCubeNorm; rfl

/-- Equivalent `Finset.powerset` formulation of `complexCubeNorm`. -/
lemma complexCubeNorm_eq_powerset [∀ j : Fin k, Fintype (X j)] (f : (∀ j : Fin k, X j) → ℂ) :
    complexCubeNorm f =
      𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
        ∏ S : Finset (Fin k),
          if Even S.card then f (S.piecewise b a) else star (f (S.piecewise b a)) := by
  rw [complexCubeNorm_def]
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ ?_
  refine Fintype.prod_equiv (cornerSubsetEquiv k) _ _ fun u ↦ ?_
  rw [cornerSubsetEquiv_piecewise]
  rfl

/-- On a real-valued function lifted to `ℂ`, `complexCubeNorm` equals `(realCubeNorm f : ℂ)`. -/
theorem complexCubeNorm_ofReal [∀ j : Fin k, Fintype (X j)]
    (f : (∀ j : Fin k, X j) → ℝ) :
    complexCubeNorm (fun x ↦ (f x : ℂ)) = (realCubeNorm f : ℂ) := by
  rw [complexCubeNorm_def, realCubeNorm_def]
  simp [Fintype.expect_eq_sum_div_card]

private lemma piecewise_update_update_aux {ι : Type*} [DecidableEq ι] {X' : ι → Type*}
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X' i) (c d : X' j) :
    S.piecewise (Function.update b j d) (Function.update a j c) =
      Function.update (S.piecewise b a) j c := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [hj]
  · by_cases hS : i ∈ S <;> simp [Finset.piecewise, hS, hi]

private lemma piecewise_insert_update_update_aux {ι : Type*} [DecidableEq ι] {X' : ι → Type*}
    {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X' i) (c d : X' j) :
    (insert j S).piecewise (Function.update b j d) (Function.update a j c) =
      Function.update (S.piecewise b a) j d := by
  rw [Finset.piecewise_insert, piecewise_update_update_aux hj,
    Function.update_idem, Function.update_self]

private lemma complex_expect_norm_sq_eq {α : Type*} [Fintype α] (H : α → ℂ) :
    ‖𝔼 c : α, H c‖ ^ 2 = (𝔼 c : α, 𝔼 d : α, H c * star (H d)).re := by
  have hstar : star (𝔼 d : α, H d) = 𝔼 d : α, star (H d) := by
    simp [Fintype.expect_eq_sum_div_card]
  have h1 : ((‖𝔼 c : α, H c‖ ^ 2 : ℝ) : ℂ) = (𝔼 c : α, H c) * star (𝔼 d : α, H d) := by
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [← Complex.ofReal_re (‖𝔼 c : α, H c‖ ^ 2), h1, hstar, Fintype.expect_mul_expect]

private lemma complex_expect_re {α : Type*} [Fintype α] (H : α → ℂ) :
    (𝔼 x : α, H x).re = 𝔼 x : α, (H x).re := by
  rcases isEmpty_or_nonempty α with h | h
  · simp
  · simp [Fintype.expect_eq_sum_div_card]

private lemma complex_expect_im {α : Type*} [Fintype α] (H : α → ℂ) :
    (𝔼 x : α, H x).im = 𝔼 x : α, (H x).im := by
  rcases isEmpty_or_nonempty α with h | h
  · simp
  · simp [Fintype.expect_eq_sum_div_card]

private lemma norm_expect_complex_le {α : Type*} [Fintype α] (H : α → ℂ) :
    ‖𝔼 x : α, H x‖ ≤ 𝔼 x : α, ‖H x‖ := by
  rcases isEmpty_or_nonempty α with h | h
  · simp
  · simp only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private lemma complex_expect_mul_sq_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    ‖𝔼 x : α, u x * v x‖ ^ 2 ≤ (𝔼 x : α, ‖u x‖ ^ 2) * (𝔼 x : α, ‖v x‖ ^ 2) := by
  have h1 : ‖𝔼 x : α, u x * v x‖ ≤ 𝔼 x : α, ‖u x‖ * ‖v x‖ :=
    (norm_expect_complex_le _).trans_eq (Finset.expect_congr rfl fun x _ ↦ norm_mul _ _)
  have h2 : ‖𝔼 x : α, u x * v x‖ ^ 2 ≤ (𝔼 x : α, ‖u x‖ * ‖v x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)

/-- **Complex Cube-Norm Reality and Nonnegativity**: for `1 ≤ k`, `complexCubeNorm f` has zero
imaginary part and nonnegative real part. -/
theorem complexCubeNorm_im_eq_zero_and_re_nonneg (hk : 1 ≤ k)
    [∀ j : Fin k, Fintype (X j)] (f : (∀ j : Fin k, X j) → ℂ) :
    (complexCubeNorm f).im = 0 ∧ 0 ≤ (complexCubeNorm f).re := by
  classical
  rw [complexCubeNorm_eq_powerset]
  let j₀ : Fin k := ⟨0, hk⟩
  let T : Finset (Fin k) := Finset.univ.erase j₀
  have hj₀ : j₀ ∉ T := Finset.notMem_erase j₀ _
  have hTu : insert j₀ T = Finset.univ := Finset.insert_erase (Finset.mem_univ j₀)
  have hpow :
      (𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
        ∏ S : Finset (Fin k),
          if Even S.card then f (S.piecewise b a) else star (f (S.piecewise b a))) =
      𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
        ((‖𝔼 c : X j₀, ∏ S ∈ T.powerset,
          if Even S.card then f (Function.update (S.piecewise b a) j₀ c)
          else star (f (Function.update (S.piecewise b a) j₀ c))‖ ^ 2 : ℝ) : ℂ) := by
    calc (𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
          ∏ S : Finset (Fin k),
            if Even S.card then f (S.piecewise b a) else star (f (S.piecewise b a)))
        = 𝔼 a : ∀ j : Fin k, X j, 𝔼 c : X j₀, 𝔼 b : ∀ j : Fin k, X j, 𝔼 d : X j₀,
            ∏ S ∈ (insert j₀ T).powerset,
              if Even S.card then
                f (S.piecewise (Function.update b j₀ d) (Function.update a j₀ c))
              else star (f (S.piecewise (Function.update b j₀ d) (Function.update a j₀ c))) := by
          rw [← Fintype.expect_expect_update_pi _ j₀]
          refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun c _ ↦ ?_
          rw [← Fintype.expect_expect_update_pi _ j₀]
          refine Finset.expect_congr rfl fun b _ ↦ Finset.expect_congr rfl fun d _ ↦ ?_
          rw [hTu, Finset.powerset_univ]
      _ = 𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j, 𝔼 c : X j₀, 𝔼 d : X j₀,
            (∏ S ∈ T.powerset,
              if Even S.card then f (Function.update (S.piecewise b a) j₀ c)
              else star (f (Function.update (S.piecewise b a) j₀ c))) *
            star (∏ S ∈ T.powerset,
              if Even S.card then f (Function.update (S.piecewise b a) j₀ d)
              else star (f (Function.update (S.piecewise b a) j₀ d))) := by
          refine Finset.expect_congr rfl fun a _ ↦ ?_
          rw [Finset.expect_comm]
          refine Finset.expect_congr rfl fun b _ ↦ Finset.expect_congr rfl fun c _ ↦
            Finset.expect_congr rfl fun d _ ↦ ?_
          rw [Finset.prod_powerset_insert hj₀, star_prod, ← Finset.prod_mul_distrib,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun S hS ↦ ?_
          have hjS : j₀ ∉ S := fun h ↦ hj₀ (Finset.mem_powerset.mp hS h)
          simp_rw [Finset.card_insert_of_notMem hjS, Nat.even_add_one,
            piecewise_update_update_aux hjS, piecewise_insert_update_update_aux hjS]
          by_cases hEv : Even S.card
          · simp [hEv]
          · simp [hEv, mul_comm]
      _ = 𝔼 a : ∀ j : Fin k, X j, 𝔼 b : ∀ j : Fin k, X j,
            ((‖𝔼 c : X j₀, ∏ S ∈ T.powerset,
              if Even S.card then f (Function.update (S.piecewise b a) j₀ c)
              else star (f (Function.update (S.piecewise b a) j₀ c))‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ ?_
          have hstar :
              (𝔼 d : X j₀, star (∏ S ∈ T.powerset,
                if Even S.card then f (Function.update (S.piecewise b a) j₀ d)
                else star (f (Function.update (S.piecewise b a) j₀ d)))) =
              star (𝔼 d : X j₀, ∏ S ∈ T.powerset,
                if Even S.card then f (Function.update (S.piecewise b a) j₀ d)
                else star (f (Function.update (S.piecewise b a) j₀ d))) := by
            simp [Fintype.expect_eq_sum_div_card]
          rw [← Fintype.expect_mul_expect, hstar, Complex.star_def, Complex.mul_conj']
          norm_cast
  rw [hpow]
  refine ⟨?_, ?_⟩
  · simp_rw [complex_expect_im, Complex.ofReal_im, Finset.expect_const_zero]
  · rw [complex_expect_re]
    refine Finset.expect_nonneg fun a _ ↦ ?_
    rw [complex_expect_re]
    refine Finset.expect_nonneg fun b _ ↦ ?_
    rw [Complex.ofReal_re]
    positivity

/-- For `1 ≤ k`, `complexCubeNorm f` has imaginary part `0`. -/
theorem complexCubeNorm_im_eq_zero (hk : 1 ≤ k) [∀ j : Fin k, Fintype (X j)]
    (f : (∀ j : Fin k, X j) → ℂ) : (complexCubeNorm f).im = 0 :=
  (complexCubeNorm_im_eq_zero_and_re_nonneg hk f).1

/-- For `1 ≤ k`, `complexCubeNorm f` has nonnegative real part. -/
theorem complexCubeNorm_re_nonneg (hk : 1 ≤ k) [∀ j : Fin k, Fintype (X j)]
    (f : (∀ j : Fin k, X j) → ℂ) : 0 ≤ (complexCubeNorm f).re :=
  (complexCubeNorm_im_eq_zero_and_re_nonneg hk f).2

/-- If `∀ x, ‖f x‖ ≤ 1`, then `‖complexCubeNorm f‖ ≤ 1`. -/
theorem norm_complexCubeNorm_le_one [∀ j : Fin k, Fintype (X j)]
    {f : (∀ j : Fin k, X j) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖complexCubeNorm f‖ ≤ 1 := by
  rw [complexCubeNorm_def]
  rcases isEmpty_or_nonempty (∀ j : Fin k, X j) with h | h
  · simp
  · refine (norm_expect_complex_le _).trans ?_
    refine Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_
    refine (norm_expect_complex_le _).trans ?_
    refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
    refine (Finset.norm_prod_le _ _).trans ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun u _ ↦ ?_
    split_ifs
    · exact hf _
    · simpa using hf _

private lemma complex_pow_expect_mul_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X' : ι → Type*} [∀ i, Fintype (X' i)] :
    ∀ (T : Finset ι), T.Nonempty →
      ∀ (F : (∀ i, X' i) → ℂ) (g : ι → (∀ i, X' i) → ℂ),
        (∀ i ∈ T, ∀ x (e : X' i), g i (Function.update x i e) = g i x) →
        (∀ i ∈ T, ∀ x, ‖g i x‖ ≤ 1) →
        ‖𝔼 x : ∀ i, X' i, F x * ∏ i ∈ T, g i x‖ ^ (2 ^ T.card) ≤
          (𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i, ∏ S ∈ T.powerset,
            if Even S.card then F (S.piecewise b a) else star (F (S.piecewise b a))).re := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
  | @insert j T hj ih =>
    intro _ F g hg hg1
    have hres : 𝔼 x : ∀ i, X' i, F x * ∏ i ∈ insert j T, g i x =
        𝔼 x : ∀ i, X' i, g j x *
          𝔼 c : X' j, F (Function.update x j c) * ∏ i ∈ T, g i (Function.update x j c) := by
      rw [← Fintype.expect_expect_update_pi _ j]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_insert hj, hg j (Finset.mem_insert_self j T) x c]
      ring
    have hcs : ‖𝔼 x : ∀ i, X' i, F x * ∏ i ∈ insert j T, g i x‖ ^ 2 ≤
        𝔼 x : ∀ i, X' i, ‖𝔼 c : X' j,
          F (Function.update x j c) * ∏ i ∈ T, g i (Function.update x j c)‖ ^ 2 := by
      rw [hres]
      refine (complex_expect_mul_sq_le _ _).trans ?_
      refine mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) ?_
      rcases isEmpty_or_nonempty (∀ i, X' i) with h | h
      · simp
      · refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
        exact pow_le_one₀ (norm_nonneg _) (hg1 j (Finset.mem_insert_self j T) x)
    have hexp :
        (𝔼 x : ∀ i, X' i, ‖𝔼 c : X' j,
          F (Function.update x j c) * ∏ i ∈ T, g i (Function.update x j c)‖ ^ 2) =
        (𝔼 c : X' j, 𝔼 d : X' j, 𝔼 x : ∀ i, X' i,
          (F (Function.update x j c) * star (F (Function.update x j d))) *
            ∏ i ∈ T,
              (g i (Function.update x j c) * star (g i (Function.update x j d)))).re := by
      have h1 : ∀ x : ∀ i, X' i,
          ‖𝔼 c : X' j, F (Function.update x j c) * ∏ i ∈ T, g i (Function.update x j c)‖ ^ 2 =
          (𝔼 c : X' j, 𝔼 d : X' j,
            (F (Function.update x j c) * star (F (Function.update x j d))) *
              ∏ i ∈ T,
                (g i (Function.update x j c) * star (g i (Function.update x j d)))).re := by
        intro x
        rw [complex_expect_norm_sq_eq]
        congr 1
        refine Finset.expect_congr rfl fun c _ ↦ Finset.expect_congr rfl fun d _ ↦ ?_
        rw [star_mul, star_prod, Finset.prod_mul_distrib]
        ring
      simp_rw [h1, ← complex_expect_re]
      congr 1
      calc (𝔼 x : ∀ i, X' i, 𝔼 c : X' j, 𝔼 d : X' j,
              (F (Function.update x j c) * star (F (Function.update x j d))) *
                ∏ i ∈ T,
                  (g i (Function.update x j c) * star (g i (Function.update x j d))))
          = 𝔼 c : X' j, 𝔼 x : ∀ i, X' i, 𝔼 d : X' j,
              (F (Function.update x j c) * star (F (Function.update x j d))) *
                ∏ i ∈ T,
                  (g i (Function.update x j c) * star (g i (Function.update x j d))) :=
            Finset.expect_comm _ _ _
        _ = _ := Finset.expect_congr rfl fun c _ ↦ Finset.expect_comm _ _ _
    have hcube (F' : (∀ i, X' i) → ℂ) :
        (𝔼 c : X' j, 𝔼 d : X' j, 𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i,
          ∏ S ∈ T.powerset,
            if Even S.card then
              F' (Function.update (S.piecewise b a) j c) *
                star (F' (Function.update (S.piecewise b a) j d))
            else
              star (F' (Function.update (S.piecewise b a) j c) *
                star (F' (Function.update (S.piecewise b a) j d)))) =
        𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i, ∏ S ∈ (insert j T).powerset,
          if Even S.card then F' (S.piecewise b a) else star (F' (S.piecewise b a)) := by
      symm
      calc (𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i, ∏ S ∈ (insert j T).powerset,
              if Even S.card then F' (S.piecewise b a) else star (F' (S.piecewise b a)))
          = 𝔼 a : ∀ i, X' i, 𝔼 c : X' j, 𝔼 b : ∀ i, X' i, 𝔼 d : X' j,
              ∏ S ∈ (insert j T).powerset,
                if Even S.card then
                  F' (S.piecewise (Function.update b j d) (Function.update a j c))
                else star (F' (S.piecewise (Function.update b j d) (Function.update a j c))) := by
            rw [← Fintype.expect_expect_update_pi _ j]
            refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun c _ ↦ ?_
            exact (Fintype.expect_expect_update_pi _ j).symm
        _ = 𝔼 c : X' j, 𝔼 d : X' j, 𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i,
              ∏ S ∈ (insert j T).powerset,
                if Even S.card then
                  F' (S.piecewise (Function.update b j d) (Function.update a j c))
                else star (F' (S.piecewise (Function.update b j d) (Function.update a j c))) := by
            rw [Finset.expect_comm]
            refine Finset.expect_congr rfl fun c _ ↦ ?_
            rw [Finset.expect_congr rfl fun a _ ↦ Finset.expect_comm _ _ _, Finset.expect_comm]
        _ = _ := by
            refine Finset.expect_congr rfl fun c _ ↦ Finset.expect_congr rfl fun d _ ↦
              Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ ?_
            rw [Finset.prod_powerset_insert hj, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun S hS ↦ ?_
            have hjS : j ∉ S := fun h ↦ hj (Finset.mem_powerset.mp hS h)
            simp_rw [Finset.card_insert_of_notMem hjS, Nat.even_add_one,
              piecewise_update_update_aux hjS, piecewise_insert_update_update_aux hjS]
            by_cases hEv : Even S.card
            · simp [hEv]
            · simp [hEv, mul_comm]
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp only [Finset.card_insert_of_notMem hj, Finset.card_empty]
      have h0 :
          (𝔼 c : X' j, 𝔼 d : X' j, 𝔼 x : ∀ i, X' i,
            (F (Function.update x j c) * star (F (Function.update x j d))) *
              ∏ i ∈ (∅ : Finset ι),
                (g i (Function.update x j c) * star (g i (Function.update x j d)))) =
          𝔼 c : X' j, 𝔼 d : X' j, 𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i,
            ∏ S ∈ (∅ : Finset ι).powerset,
              if Even S.card then
                F (Function.update (S.piecewise b a) j c) *
                  star (F (Function.update (S.piecewise b a) j d))
              else
                star (F (Function.update (S.piecewise b a) j c) *
                  star (F (Function.update (S.piecewise b a) j d))) := by
        rcases isEmpty_or_nonempty (∀ i, X' i) with h | h
        · simp
        · simp
      rw [hexp, h0, hcube F] at hcs
      simpa using hcs
    · rw [Finset.card_insert_of_notMem hj, pow_succ', pow_mul]
      have hle_re :
          ‖𝔼 x : ∀ i, X' i, F x * ∏ i ∈ insert j T, g i x‖ ^ 2 ≤
          𝔼 c : X' j, 𝔼 d : X' j, ‖𝔼 x : ∀ i, X' i,
            (F (Function.update x j c) * star (F (Function.update x j d))) *
              ∏ i ∈ T, (g i (Function.update x j c) * star (g i (Function.update x j d)))‖ := by
        refine hcs.trans ?_
        rw [hexp, complex_expect_re]
        refine Finset.expect_le_expect fun c _ ↦ ?_
        rw [complex_expect_re]
        refine Finset.expect_le_expect fun d _ ↦ ?_
        exact Complex.re_le_norm _
      have hih (c d : X' j) :
          ‖𝔼 x : ∀ i, X' i,
            (F (Function.update x j c) * star (F (Function.update x j d))) *
              ∏ i ∈ T,
                (g i (Function.update x j c) * star (g i (Function.update x j d)))‖ ^
              (2 ^ T.card) ≤
          (𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i, ∏ S ∈ T.powerset,
            if Even S.card then
              F (Function.update (S.piecewise b a) j c) *
                star (F (Function.update (S.piecewise b a) j d))
            else
              star (F (Function.update (S.piecewise b a) j c) *
                star (F (Function.update (S.piecewise b a) j d)))).re := by
        refine ih hTne (fun x ↦ F (Function.update x j c) * star (F (Function.update x j d)))
          (fun i x ↦ g i (Function.update x j c) * star (g i (Function.update x j d)))
          (fun i hi x e ↦ ?_) (fun i hi x ↦ ?_)
        · by_cases hij : i = j
          · subst hij; simp only [Function.update_idem]
          · rw [Function.update_comm hij e c x, Function.update_comm hij e d x,
              hg i (Finset.mem_insert_of_mem hi), hg i (Finset.mem_insert_of_mem hi)]
        · rw [norm_mul, norm_star]
          have h1 := hg1 i (Finset.mem_insert_of_mem hi)
          exact (mul_le_mul (h1 _) (h1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc (‖𝔼 x : ∀ i, X' i, F x * ∏ i ∈ insert j T, g i x‖ ^ 2) ^ (2 ^ T.card)
          ≤ (𝔼 c : X' j, 𝔼 d : X' j, ‖𝔼 x : ∀ i, X' i,
              (F (Function.update x j c) * star (F (Function.update x j d))) *
                ∏ i ∈ T,
                  (g i (Function.update x j c) *
                    star (g i (Function.update x j d)))‖) ^ (2 ^ T.card) :=
            pow_le_pow_left₀ (sq_nonneg _) hle_re _
        _ ≤ 𝔼 c : X' j, 𝔼 d : X' j, ‖𝔼 x : ∀ i, X' i,
              (F (Function.update x j c) * star (F (Function.update x j d))) *
                ∏ i ∈ T,
                  (g i (Function.update x j c) *
                    star (g i (Function.update x j d)))‖ ^ (2 ^ T.card) := by
            refine (Finset.pow_two_pow_expect_le_expect_pow_two_pow _ _ _).trans ?_
            exact Finset.expect_le_expect fun c _ ↦
              Finset.pow_two_pow_expect_le_expect_pow_two_pow _ _ _
        _ ≤ 𝔼 c : X' j, 𝔼 d : X' j, (𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i, ∏ S ∈ T.powerset,
              if Even S.card then
                F (Function.update (S.piecewise b a) j c) *
                  star (F (Function.update (S.piecewise b a) j d))
              else
                star (F (Function.update (S.piecewise b a) j c) *
                  star (F (Function.update (S.piecewise b a) j d)))).re :=
            Finset.expect_le_expect fun c _ ↦ Finset.expect_le_expect fun d _ ↦ hih c d
        _ = (𝔼 c : X' j, 𝔼 d : X' j, 𝔼 a : ∀ i, X' i, 𝔼 b : ∀ i, X' i, ∏ S ∈ T.powerset,
              if Even S.card then
                F (Function.update (S.piecewise b a) j c) *
                  star (F (Function.update (S.piecewise b a) j d))
              else
                star (F (Function.update (S.piecewise b a) j c) *
                  star (F (Function.update (S.piecewise b a) j d)))).re := by
            simp_rw [← complex_expect_re]
        _ = _ := by rw [hcube F]

/-- **Babai–Nisan–Szegedy Iterated Cauchy–Schwarz Cube-Norm Inequality (Complex Phase Form)**:
for `1 ≤ k`, nonempty finite input spaces `X j`, and any complex-valued function
`f : (∀ j, X j) → ℂ`,
`complexNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype _) f ^ (2 ^ k) ≤
  (complexCubeNorm f).re`. -/
theorem complexNofDiscrepancy_uniform_pow_le_complexCubeNorm (hk : 1 ≤ k)
    [∀ j : Fin k, Fintype (X j)] [∀ j : Fin k, Nonempty (X j)]
    (f : (∀ j : Fin k, X j) → ℂ) :
    complexNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) f ^
        (2 ^ k) ≤
      (complexCubeNorm f).re := by
  classical
  rcases exists_complexCylinderDiscrepancy_eq_complexNofDiscrepancy
    (Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) f with ⟨R, hR, hEq⟩
  rcases isCylinderIntersection_iff_exists_indicators.mp hR with ⟨g, hg_upd, hg01, hR_ind⟩
  rw [← hEq, complexCylinderDiscrepancy_def]
  have hsum :
      (∑ x : ∀ j : Fin k, X j,
        R.indicator (fun y ↦
          ((Cslib.Probability.PMF.uniformOfFintype (∀ j : Fin k, X j)) y).toReal * f y) x) =
      𝔼 x : ∀ j : Fin k, X j, f x * ∏ i : Fin k, (g i x : ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · have hprod : (∏ i : Fin k, (g i x : ℂ)) = 1 := by
        have hp : (∏ i : Fin k, g i x) = 1 := (hR_ind x).mp hx
        exact_mod_cast hp
      rw [Set.indicator_of_mem hx, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, hprod, mul_one, div_eq_inv_mul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · have hprod : (∏ i : Fin k, (g i x : ℂ)) = 0 := by
        by_contra hne
        have hall : ∀ i : Fin k, g i x = 1 := by
          intro i
          rcases hg01 i x with h0 | h1
          · exfalso
            have h0c : (∏ j : Fin k, (g j x : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
            exact hne h0c
          · exact h1
        exact hx ((hR_ind x).mpr (Finset.prod_eq_one fun i _ ↦ hall i))
      rw [Set.indicator_of_notMem hx, hprod, mul_zero, zero_div]
  rw [hsum, complexCubeNorm_eq_powerset]
  have hTne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hg1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ x, ‖(g i x : ℂ)‖ ≤ 1 := by
    intro i _ x
    rcases hg01 i x with h | h <;> simp [h]
  have hcube := complex_pow_expect_mul_prod_le (Finset.univ : Finset (Fin k)) hTne f
    (fun i x ↦ (g i x : ℂ)) (fun i _ x e ↦ by simp [hg_upd i x e]) hg1
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] using hcube

end BNSCubeNormInequalities

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate witness for `boolNofDiscrepancy` and `complexNofDiscrepancy`: for two-player
Boolean XOR on `Fin 2 → Bool` under the uniform distribution, the real discrepancy is `1 / 4`, its
fourth power `1 / 256` is bounded by `realCubeNorm` (`1`), and the complex phase discrepancy of
`x ↦ (boolSign (x 0 != x 1) : ℂ)` agrees. -/
example :
    boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool))
        (fun x ↦ x 0 != x 1) = 1 / 4 ∧
      boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool))
          (fun x ↦ x 0 != x 1) ^ 4 ≤
        realCubeNorm (fun x : Fin 2 → Bool ↦ boolSign (x 0 != x 1)) ∧
      complexNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool))
        (fun x ↦ (boolSign (x 0 != x 1) : ℂ)) = 1 / 4 := by
  have hdisc :
      boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool))
        (fun x ↦ x 0 != x 1) = 1 / 4 := by
    rw [boolNofDiscrepancy_def]
    refine le_antisymm ?_ ?_
    · refine (nofDiscrepancy_le_iff _ _).mpr ⟨by norm_num, fun R hR ↦ ?_⟩
      rcases isCylinderIntersection_iff_exists_indicators.mp hR with ⟨g, hg_upd, hg01, hR_ind⟩
      classical
      rw [cylinderDiscrepancy_def]
      have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
      have hsum :
          (∑ x : Fin 2 → Bool,
            R.indicator (fun y ↦
              ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)) y).toReal *
                boolSign (y 0 != y 1)) x) =
          (1 / 4 : ℝ) *
            ((g 1 (fun j ↦ if j = 0 then false else false) -
              g 1 (fun j ↦ if j = 0 then true else false)) *
             (g 0 (fun j ↦ if j = 1 then false else false) -
              g 0 (fun j ↦ if j = 1 then true else false))) := by
        have hpt : ∀ x : Fin 2 → Bool,
            R.indicator (fun y ↦
              ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)) y).toReal *
                boolSign (y 0 != y 1)) x =
            (1 / 4 : ℝ) * (g 0 x * g 1 x * boolSign (x 0 != x 1)) := by
          intro x
          by_cases hx : x ∈ R
          · have hp : g 0 x * g 1 x = 1 := by simpa [Fin.prod_univ_two] using (hR_ind x).mp hx
            rw [Set.indicator_of_mem hx, Cslib.Probability.PMF.uniformOfFintype_apply,
              hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, hp]
            norm_num
          · have hp : g 0 x * g 1 x = 0 := by
              by_contra hne
              have h0 : g 0 x = 1 := (hg01 0 x).resolve_left fun h ↦ hne (by simp [h])
              have h1 : g 1 x = 1 := (hg01 1 x).resolve_left fun h ↦ hne (by simp [h])
              exact hx ((hR_ind x).mpr (by simp [Fin.prod_univ_two, h0, h1]))
            rw [Set.indicator_of_notMem hx, hp]
            simp
        simp_rw [hpt, ← Finset.mul_sum]
        congr 1
        have h0f : ∀ b : Bool, g 0 (Fin.cons false (Fin.cons b finZeroElim)) =
            g 0 (fun j ↦ if j = 1 then b else false) := by
          intro b
          have heq : Fin.cons false (Fin.cons b finZeroElim) =
              Function.update (fun j : Fin 2 ↦ if j = 1 then b else false) 0 false := by
            funext j; fin_cases j <;> rfl
          rw [heq, hg_upd 0]
        have h0t : ∀ b : Bool, g 0 (Fin.cons true (Fin.cons b finZeroElim)) =
            g 0 (fun j ↦ if j = 1 then b else false) := by
          intro b
          have heq : Fin.cons true (Fin.cons b finZeroElim) =
              Function.update (fun j : Fin 2 ↦ if j = 1 then b else false) 0 true := by
            funext j; fin_cases j <;> rfl
          rw [heq, hg_upd 0]
        have h1f : ∀ a : Bool, g 1 (Fin.cons a (Fin.cons false finZeroElim)) =
            g 1 (fun j ↦ if j = 0 then a else false) := by
          intro a
          have heq : Fin.cons a (Fin.cons false finZeroElim) =
              Function.update (fun j : Fin 2 ↦ if j = 0 then a else false) 1 false := by
            funext j; fin_cases j <;> rfl
          rw [heq, hg_upd 1]
        have h1t : ∀ a : Bool, g 1 (Fin.cons a (Fin.cons true finZeroElim)) =
            g 1 (fun j ↦ if j = 0 then a else false) := by
          intro a
          have heq : Fin.cons a (Fin.cons true finZeroElim) =
              Function.update (fun j : Fin 2 ↦ if j = 0 then a else false) 1 true := by
            funext j; fin_cases j <;> rfl
          rw [heq, hg_upd 1]
        rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 ↦ Bool)).symm
          (fun x ↦ g 0 x * g 1 x * boolSign (x 0 != x 1))
          (fun p : Bool × (Fin 1 → Bool) ↦
            g 0 (Fin.cons p.1 p.2) * g 1 (Fin.cons p.1 p.2) * boolSign (p.1 != p.2 0))
          fun x ↦ by dsimp [Fin.consEquiv]; rw [Fin.cons_self_tail]; rfl]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have hsub : ∀ f : (Fin 1 → Bool) → ℝ,
            (∑ x : Fin 1 → Bool, f x) = f (Fin.cons false finZeroElim) +
              f (Fin.cons true finZeroElim) := by
          intro f
          rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 1 ↦ Bool)).symm f
            (fun p : Bool × (Fin 0 → Bool) ↦ f (Fin.cons p.1 p.2))
            fun x ↦ by dsimp [Fin.consEquiv]; rw [Fin.cons_self_tail]]
          rw [Fintype.sum_prod_type, Fintype.sum_bool,
            Fintype.sum_eq_single finZeroElim
              (fun _ hy ↦ False.elim (hy (Subsingleton.elim _ _))),
            Fintype.sum_eq_single finZeroElim
              (fun _ hy ↦ False.elim (hy (Subsingleton.elim _ _))),
            add_comm]
        simp_rw [hsub, Fin.cons_zero]
        rw [h0f false, h0f true, h0t false, h0t true, h1f false, h1f true, h1t false, h1t true]
        simp [boolSign_def]
        ring
      rw [hsum, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have ha : |g 1 (fun j ↦ if j = 0 then false else false) -
          g 1 (fun j ↦ if j = 0 then true else false)| ≤ 1 := by
        rcases hg01 1 (fun j ↦ if j = 0 then false else false) with ha0 | ha0 <;>
          rcases hg01 1 (fun j ↦ if j = 0 then true else false) with ha1 | ha1 <;>
          (rw [ha0, ha1]; norm_num)
      have hb : |g 0 (fun j ↦ if j = 1 then false else false) -
          g 0 (fun j ↦ if j = 1 then true else false)| ≤ 1 := by
        rcases hg01 0 (fun j ↦ if j = 1 then false else false) with hb0 | hb0 <;>
          rcases hg01 0 (fun j ↦ if j = 1 then true else false) with hb1 | hb1 <;>
          (rw [hb0, hb1]; norm_num)
      nlinarith [abs_nonneg (g 1 (fun j ↦ if j = 0 then false else false) -
        g 1 (fun j ↦ if j = 0 then true else false)),
        abs_nonneg (g 0 (fun j ↦ if j = 1 then false else false) -
        g 0 (fun j ↦ if j = 1 then true else false))]
    · have hle := cylinderDiscrepancy_le_nofDiscrepancy
        (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)) (fun x ↦ boolSign (x 0 != x 1))
        (isCylinderIntersection_singleton (by norm_num) (fun _ ↦ false))
      rw [cylinderDiscrepancy_singleton, Cslib.Probability.PMF.uniformOfFintype_apply] at hle
      have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
      simpa [hcard, boolNofDiscrepancy_def] using hle
  refine ⟨hdisc, ?_, ?_⟩
  · have hcube := nofDiscrepancy_uniform_pow_le_realCubeNorm (k := 2) (by norm_num)
      (fun x : Fin 2 → Bool ↦ boolSign (x 0 != x 1))
    simpa [boolNofDiscrepancy_def] using hcube
  · rw [complexNofDiscrepancy_ofReal, ← boolNofDiscrepancy_def]
    exact hdisc

end Witnesses

end PaperLib.CommunicationComplexity
