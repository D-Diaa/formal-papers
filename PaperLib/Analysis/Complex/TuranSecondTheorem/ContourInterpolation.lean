module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contour-Interpolated Annihilator Filter Polynomials for Turán's Second Theorem

Given an ordered tuple of complex nodes `z : Fin n → ℂ`, a base shift `m : ℕ`, a near-cluster
cutoff index `k : ℕ` (`1 ≤ k ≤ n`), and a separating radius `ρ ∈ (0, 1)` such that
`ρ < ‖z i‖ ≤ 1` for `(i : ℕ) < k` and `‖z j‖ < ρ` for `k ≤ (j : ℕ)`, this module constructs the
Montgomery–Turán mixed annihilator–interpolant filter polynomial
`TuranSecond.secondFilterPoly z m k ρ : Polynomial ℂ` via Hermite–Newton contour integrals on the
reciprocal circle `C(0, ρ⁻¹)` and establishes its four foundational properties:

1. **Support containment (`TuranSecond.support_secondFilterPoly_subset`)**: for `1 ≤ k ≤ n`,
   every nonzero coefficient index `ν ∈ (secondFilterPoly z m k ρ).support` satisfies
   `m + 1 ≤ ν ≤ m + n`.
2. **Far-cluster vanishing (`TuranSecond.eval_secondFilterPoly_ge`)**: for every far-cluster index
   `j : Fin n` with `k ≤ (j : ℕ)`, `(secondFilterPoly z m k ρ).eval (z j) = 0`, including when
   `z j = 0` or when far-cluster nodes collide.
3. **Near-cluster unit interpolation (`TuranSecond.eval_secondFilterPoly_lt`)**: for every
   near-cluster index `i : Fin n` with `(i : ℕ) < k`, `(secondFilterPoly z m k ρ).eval (z i) = 1`,
   valid without any distinctness hypothesis on the near-cluster nodes.
4. **Sharp `ℓ¹` coefficient norm bound (`TuranSecond.coeff_norm_sum_secondFilterPoly_le`)**: under
   the radial separation lower bound `2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - ‖z j‖|` (`0 < Δ`),
   the coefficient norm sum satisfies
   `∑ ν ∈ (secondFilterPoly z m k ρ).support, ‖(secondFilterPoly z m k ρ).coeff ν‖ ≤`
   `(1 / 2) * (1 / ρ) ^ (m + n) * (8 / Δ) ^ n`.

Working in the reciprocal plane `ζ = w⁻¹` around `C(0, ρ⁻¹)` ensures that far-cluster zeros
`z j = 0` correspond to the benign constant factor `1 - 0 * ζ = 1` in `farRecipDenom`, while
repeated near-cluster nodes are handled automatically by the Hermite–Newton divided-difference
contour coefficients `contourNewtonCoeff`.

## References

* H. L. Montgomery (1994), *Ten Lectures on the Interface Between Analytic Number Theory and
  Harmonic Analysis*, CBMS Regional Conference Series in Mathematics, vol. 84, American
  Mathematical Society, Chapter 5.
* P. Turán (1984), *On a New Method of Analysis and Its Applications*, Wiley-Interscience,
  Chapter 8.

## Main declarations

* `TuranSecond.farIdx`, `TuranSecond.nearBelow`, `TuranSecond.nearLe`: index subsets of `Fin n`.
* `TuranSecond.farRecipDenom`, `TuranSecond.contourNewtonCoeff`, `TuranSecond.secondFilterTerm`,
  `TuranSecond.secondFilterPoly`: reciprocal far-cluster annihilator, Hermite–Newton contour
  coefficients on `C(0, ρ⁻¹)`, basis polynomials, and the mixed filter polynomial.
* `TuranSecond.support_secondFilterPoly_subset`, `TuranSecond.eval_secondFilterPoly_ge`,
  `TuranSecond.eval_secondFilterPoly_lt`, `TuranSecond.coeff_norm_sum_secondFilterPoly_le`:
  support containment, far vanishing, near unit interpolation, and sharp `ℓ¹` coefficient bound.
* `TuranSecond.secondFilterPoly_fin_one_eq`, `TuranSecond.secondFilterPoly_pair_one_zero`,
  `TuranSecond.secondFilterPoly_pair_one_one_zero`,
  `TuranSecond.eval_secondFilterPoly_eq_zero_of_eq_across_cutoff`,
  `TuranSecond.secondFilterPoly_on_cutoff_circle_eq_zero`: closed-form witnesses and sharpness.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial Set
open scoped Real Topology

namespace TuranSecond

/-! ### 1. Partitioned Node Index Sets -/

/-- Far-cluster index set `{j : Fin n | k ≤ j}` (`\ref{def:turan-contour-index-sets}`). -/
def farIdx (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))

/-- Strict near-cluster prefix `{r : Fin n | r < s}` (`\ref{def:turan-contour-index-sets}`). -/
def nearBelow (n s : ℕ) : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < s)

/-- Inclusive near-cluster prefix `{r : Fin n | r ≤ s}` (`\ref{def:turan-contour-index-sets}`). -/
def nearLe (n s : ℕ) : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) ≤ s)

/-- Definitional expansion of `TuranSecond.farIdx` (`\ref{def:turan-contour-index-sets}`). -/
theorem farIdx_def (n k : ℕ) : farIdx n k = Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)) := rfl

/-- Definitional expansion of `TuranSecond.nearBelow` (`\ref{def:turan-contour-index-sets}`). -/
theorem nearBelow_def (n s : ℕ) :
    nearBelow n s = Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < s) := rfl

/-- Definitional expansion of `TuranSecond.nearLe` (`\ref{def:turan-contour-index-sets}`). -/
theorem nearLe_def (n s : ℕ) : nearLe n s = Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) ≤ s) := rfl

/-- Membership characterization for `TuranSecond.farIdx` (`\ref{lem:turan-contour-index-card}`). -/
theorem mem_farIdx {n k : ℕ} {j : Fin n} : j ∈ farIdx n k ↔ k ≤ (j : ℕ) := by
  simp only [farIdx, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `nearBelow` (`\ref{lem:turan-contour-index-card}`). -/
theorem mem_nearBelow {n s : ℕ} {r : Fin n} : r ∈ nearBelow n s ↔ (r : ℕ) < s := by
  simp only [nearBelow, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `TuranSecond.nearLe` (`\ref{lem:turan-contour-index-card}`). -/
theorem mem_nearLe {n s : ℕ} {r : Fin n} : r ∈ nearLe n s ↔ (r : ℕ) ≤ s := by
  simp only [nearLe, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The strict prefix `nearBelow n 0` is empty (`\ref{lem:turan-contour-index-card}`). -/
@[simp] theorem nearBelow_zero (n : ℕ) : nearBelow n 0 = ∅ := by
  ext r
  simp only [mem_nearBelow, Nat.not_lt_zero, Finset.notMem_empty]

/-- When `n ≤ k`, `farIdx n k` is empty (`\ref{lem:turan-contour-index-card}`). -/
theorem farIdx_eq_empty_of_le {n k : ℕ} (h : n ≤ k) : farIdx n k = ∅ := by
  ext j
  simp only [mem_farIdx, Finset.notMem_empty, iff_false, not_le]
  exact Nat.lt_of_lt_of_le j.isLt h

/-- Stepping from `s` to `s + 1` turns `nearBelow` into `nearLe`
(`\ref{lem:turan-contour-index-card}`). -/
theorem nearBelow_succ_eq_nearLe (n s : ℕ) : nearBelow n (s + 1) = nearLe n s := by
  ext r
  simp only [mem_nearBelow, mem_nearLe]
  omega

/-- For `s < n`, `nearLe n s = insert ⟨s, hs⟩ (nearBelow n s)`
(`\ref{lem:turan-contour-index-card}`). -/
theorem nearLe_eq_insert_nearBelow {n s : ℕ} (hs : s < n) :
    nearLe n s = insert ⟨s, hs⟩ (nearBelow n s) := by
  ext r
  simp only [mem_nearLe, Finset.mem_insert, mem_nearBelow, Fin.ext_iff]
  omega

/-- The boundary index `⟨s, hs⟩` does not lie in `nearBelow n s`
(`\ref{lem:turan-contour-index-card}`). -/
theorem notMem_nearBelow_self {n s : ℕ} (hs : s < n) : (⟨s, hs⟩ : Fin n) ∉ nearBelow n s := by
  rw [mem_nearBelow]
  exact Nat.lt_irrefl s

/-- `nearBelow n k` and `farIdx n k` are disjoint (`\ref{lem:turan-contour-index-card}`). -/
theorem disjoint_nearBelow_farIdx (n k : ℕ) : Disjoint (nearBelow n k) (farIdx n k) := by
  refine Finset.disjoint_left.mpr fun j hj_near hj_far ↦ ?_
  exact absurd (mem_nearBelow.mp hj_near) (not_lt_of_ge (mem_farIdx.mp hj_far))

/-- `nearBelow n k` and `farIdx n k` exhaust `Fin n` (`\ref{lem:turan-contour-index-card}`). -/
theorem nearBelow_union_farIdx (n k : ℕ) : nearBelow n k ∪ farIdx n k = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_nearBelow, mem_farIdx, Finset.mem_univ, iff_true]
  omega

/-- Whenever `s < k`, `farIdx n k` and `nearLe n s` are disjoint
(`\ref{lem:turan-contour-index-card}`). -/
theorem disjoint_farIdx_nearLe {n k s : ℕ} (hsk : s < k) : Disjoint (farIdx n k) (nearLe n s) := by
  refine Finset.disjoint_left.mpr fun j hj_far hj_near ↦ ?_
  exact absurd (Nat.lt_of_le_of_lt (mem_nearLe.mp hj_near) hsk)
    (not_lt_of_ge (mem_farIdx.mp hj_far))

/-- For `s ≤ n`, the strict prefix `nearBelow n s` has exact cardinality `s`
(`\ref{lem:turan-contour-index-card}`). -/
theorem card_nearBelow_of_le {n s : ℕ} (hs : s ≤ n) : (nearBelow n s).card = s := by
  induction s with
  | zero => rw [nearBelow_zero, Finset.card_empty]
  | succ s ih =>
    have hs_lt : s < n := Nat.lt_of_succ_le hs
    rw [nearBelow_succ_eq_nearLe, nearLe_eq_insert_nearBelow hs_lt,
      Finset.card_insert_of_notMem (notMem_nearBelow_self hs_lt), ih (Nat.le_of_lt hs_lt)]

/-- For `s < n`, the inclusive prefix `nearLe n s` has exact cardinality `s + 1`
(`\ref{lem:turan-contour-index-card}`). -/
theorem card_nearLe_of_lt {n s : ℕ} (hs : s < n) : (nearLe n s).card = s + 1 := by
  rw [← nearBelow_succ_eq_nearLe]
  exact card_nearBelow_of_le (Nat.succ_le_of_lt hs)

/-- For `k ≤ n`, the far-cluster set `farIdx n k` has exact cardinality `n - k`
(`\ref{lem:turan-contour-index-card}`). -/
theorem card_farIdx_of_le {n k : ℕ} (hkn : k ≤ n) : (farIdx n k).card = n - k := by
  have hunion : (nearBelow n k ∪ farIdx n k).card = (Finset.univ : Finset (Fin n)).card := by
    rw [nearBelow_union_farIdx]
  rw [Finset.card_union_of_disjoint (disjoint_nearBelow_farIdx n k),
    card_nearBelow_of_le hkn, Finset.card_fin] at hunion
  omega

/-- Degree-accounting identity combining the monomial shift `m + k - s` with the cardinalities of
`farIdx n k` and `nearBelow n s` (`\ref{lem:turan-contour-index-card}`). -/
theorem exponent_add_card_eq {n m k s : ℕ} (hsk : s < k) (hkn : k ≤ n) :
    (m + k - s) + (farIdx n k).card + (nearBelow n s).card = m + n := by
  rw [card_farIdx_of_le hkn, card_nearBelow_of_le (Nat.le_trans (Nat.le_of_lt hsk) hkn)]
  omega

/-! ### 2. Reciprocal Far-Cluster Annihilator and Disc Holomorphicity -/

/-- Reciprocal far-cluster annihilator `∏ j ∈ farIdx n k, (1 - z j * ζ)`, which has no zeros on the
closed disc `Metric.closedBall 0 ρ⁻¹` whenever all far-cluster nodes satisfy `‖z j‖ < ρ`
(`\ref{def:turan-far-recip-denom}`). -/
noncomputable def farRecipDenom {n : ℕ} (z : Fin n → ℂ) (k : ℕ) (ζ : ℂ) : ℂ :=
  ∏ j ∈ farIdx n k, (1 - z j * ζ)

/-- Definitional expansion of `TuranSecond.farRecipDenom` (`\ref{def:turan-far-recip-denom}`). -/
theorem farRecipDenom_def {n : ℕ} (z : Fin n → ℂ) (k : ℕ) (ζ : ℂ) :
    farRecipDenom z k ζ = ∏ j ∈ farIdx n k, (1 - z j * ζ) := rfl

/-- Evaluating `farRecipDenom` at `ζ = 0` gives `1` (`\ref{def:turan-far-recip-denom}`). -/
@[simp] theorem farRecipDenom_zero_right {n : ℕ} (z : Fin n → ℂ) (k : ℕ) :
    farRecipDenom z k 0 = 1 := by
  simp only [farRecipDenom, mul_zero, sub_zero, Finset.prod_const_one]

/-- When `n ≤ k`, `farIdx n k` is empty so `farRecipDenom z k ζ = 1`
(`\ref{def:turan-far-recip-denom}`). -/
theorem farRecipDenom_of_le {n k : ℕ} (z : Fin n → ℂ) (h : n ≤ k) (ζ : ℂ) :
    farRecipDenom z k ζ = 1 := by
  rw [farRecipDenom_def, farIdx_eq_empty_of_le h, Finset.prod_empty]

/-- Reverse-triangle lower bound `1 - ‖w‖ * R ≤ ‖1 - w * ζ‖` for `ζ ∈ closedBall 0 R`
(`\ref{lem:turan-far-recip-holomorphic}`). -/
theorem norm_one_sub_mul_ge_of_mem_closedBall (w : ℂ) {ζ : ℂ} {R : ℝ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) R) :
    1 - ‖w‖ * R ≤ ‖1 - w * ζ‖ := by
  have hζ_norm : ‖ζ‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hζ
  have hmul : ‖w * ζ‖ ≤ ‖w‖ * R := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hζ_norm (norm_nonneg w)
  have htri : ‖(1 : ℂ)‖ - ‖w * ζ‖ ≤ ‖1 - w * ζ‖ := norm_sub_norm_le 1 (w * ζ)
  rw [norm_one] at htri
  linarith

private lemma one_sub_mul_ne_zero_of_mem_closedBall {w ζ : ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hw : ‖w‖ < ρ) (hζ : ζ ∈ Metric.closedBall (0 : ℂ) ρ⁻¹) :
    1 - w * ζ ≠ 0 := by
  have hge := norm_one_sub_mul_ge_of_mem_closedBall w hζ
  have hlt : ‖w‖ * ρ⁻¹ < 1 := by
    calc ‖w‖ * ρ⁻¹ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_right hw (inv_pos.mpr hρ0)
      _ = 1 := mul_inv_cancel₀ hρ0.ne'
  exact norm_pos_iff.mp (by linarith)

/-- On `closedBall 0 ρ⁻¹`, `farRecipDenom z k ζ` is nonzero whenever `‖z j‖ < ρ` on the far
cluster (`\ref{lem:turan-far-recip-holomorphic}`). -/
theorem farRecipDenom_ne_zero_of_mem_closedBall {n : ℕ} {z : Fin n → ℂ} {k : ℕ} {ρ : ℝ} {ζ : ℂ}
    (hρ0 : 0 < ρ) (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ)
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) ρ⁻¹) :
    farRecipDenom z k ζ ≠ 0 := by
  rw [farRecipDenom_def]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact one_sub_mul_ne_zero_of_mem_closedBall hρ0 (hfar j (mem_farIdx.mp hj)) hζ

/-- Quantitative modulus lower bound for `farRecipDenom z k ζ` along the circle `sphere 0 ρ⁻¹`
(`\ref{lem:turan-far-recip-holomorphic}`). -/
theorem norm_farRecipDenom_ge_on_sphere {n : ℕ} {z : Fin n → ℂ} {k : ℕ} {ρ : ℝ} {ζ : ℂ}
    (hkn : k ≤ n) (hρ0 : 0 < ρ) (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ)
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ⁻¹) :
    (ρ⁻¹) ^ (n - k) * (∏ j ∈ farIdx n k, |ρ - ‖z j‖|) ≤ ‖farRecipDenom z k ζ‖ := by
  have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) ρ⁻¹ := sphere_subset_closedBall hζ
  rw [farRecipDenom_def, norm_prod]
  have hprod : ∏ j ∈ farIdx n k, (ρ⁻¹ * |ρ - ‖z j‖|) ≤ ∏ j ∈ farIdx n k, ‖1 - z j * ζ‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hρ0.le) (abs_nonneg _)) ?_
    intro j hj
    have hj_lt : ‖z j‖ < ρ := hfar j (mem_farIdx.mp hj)
    have hid : ρ⁻¹ * |ρ - ‖z j‖| = 1 - ‖z j‖ * ρ⁻¹ := by
      rw [abs_of_pos (sub_pos.mpr hj_lt), mul_sub, inv_mul_cancel₀ hρ0.ne', mul_comm ρ⁻¹ ‖z j‖]
    rw [hid]
    exact norm_one_sub_mul_ge_of_mem_closedBall (z j) hζ_cb
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_farIdx_of_le hkn] at hprod
  exact hprod

private lemma differentiableOn_finset_prod {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (U : Set ℂ)
    (hF : ∀ i ∈ S, DifferentiableOn ℂ (F i) U) :
    DifferentiableOn ℂ (fun ζ ↦ ∏ i ∈ S, F i ζ) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
  | @insert a S ha ih =>
    have ha_diff : DifferentiableOn ℂ (F a) U := hF a (Finset.mem_insert_self a S)
    have hS_diff : DifferentiableOn ℂ (fun ζ ↦ ∏ i ∈ S, F i ζ) U :=
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    refine (ha_diff.mul hS_diff).congr fun ζ _ ↦ ?_
    rw [Finset.prod_insert ha]
    rfl

/-- As a polynomial in `ζ`, `farRecipDenom z k` is complex-differentiable on every set `U`
(`\ref{lem:turan-far-recip-holomorphic}`). -/
theorem differentiableOn_farRecipDenom {n : ℕ} (z : Fin n → ℂ) (k : ℕ) (U : Set ℂ) :
    DifferentiableOn ℂ (farRecipDenom z k) U := by
  refine differentiableOn_finset_prod (farIdx n k) (fun j ζ ↦ 1 - z j * ζ) U fun j _ ↦ ?_
  exact (differentiableOn_const (1 : ℂ)).sub
    ((differentiableOn_const (z j)).mul differentiableOn_id)

/-- The meromorphic kernel `ζ ↦ ζ ^ d / farRecipDenom z k ζ` is holomorphic on the closed disc
`Metric.closedBall 0 ρ⁻¹` (`\ref{lem:turan-far-recip-holomorphic}`). -/
theorem differentiableOn_pow_div_farRecipDenom {n : ℕ} {z : Fin n → ℂ} {k : ℕ} {ρ : ℝ}
    (d : ℕ) (hρ0 : 0 < ρ) (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ) :
    DifferentiableOn ℂ (fun ζ ↦ ζ ^ d / farRecipDenom z k ζ) (Metric.closedBall (0 : ℂ) ρ⁻¹) := by
  refine (differentiableOn_id.pow d).div
    (differentiableOn_farRecipDenom z k (Metric.closedBall (0 : ℂ) ρ⁻¹)) fun ζ hζ ↦ ?_
  exact farRecipDenom_ne_zero_of_mem_closedBall hρ0 hfar hζ

/-! ### 3. Reciprocal Near-Cluster Poles and Telescoping Divided-Difference Identity -/

/-- Every near-cluster node satisfying `0 < ρ < ‖z r‖` is nonzero
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem near_ne_zero {w : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ) (hw : ρ < ‖w‖) : w ≠ 0 :=
  norm_pos_iff.mp (lt_trans hρ0 hw)

/-- If `0 < ρ < ‖w‖`, then the reciprocal `w⁻¹` lies strictly inside the open disc `ball 0 ρ⁻¹`
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem inv_near_mem_ball {w : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ) (hw : ρ < ‖w‖) :
    w⁻¹ ∈ Metric.ball (0 : ℂ) ρ⁻¹ := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_strictAnti₀ hρ0 hw

/-- Exact factored lower bound `ρ⁻¹ * ‖w‖⁻¹ * |ρ - ‖w‖| ≤ ‖ζ - w⁻¹‖` along `sphere 0 ρ⁻¹` when
`0 < ρ < ‖w‖` (`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem norm_sub_inv_near_ge_on_sphere {w ζ : ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hw : ρ < ‖w‖) (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ⁻¹) :
    ρ⁻¹ * ‖w‖⁻¹ * |ρ - ‖w‖| ≤ ‖ζ - w⁻¹‖ := by
  have hζ_norm : ‖ζ‖ = ρ⁻¹ := by simpa only [mem_sphere_zero_iff_norm] using hζ
  have hw_pos : 0 < ‖w‖ := lt_trans hρ0 hw
  have hid : ρ⁻¹ * ‖w‖⁻¹ * |ρ - ‖w‖| = ρ⁻¹ - ‖w‖⁻¹ := by
    rw [abs_of_neg (sub_neg.mpr hw), neg_sub, mul_sub]
    have h1 : ρ⁻¹ * ‖w‖⁻¹ * ‖w‖ = ρ⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
    have h2 : ρ⁻¹ * ‖w‖⁻¹ * ρ = ‖w‖⁻¹ := by
      calc ρ⁻¹ * ‖w‖⁻¹ * ρ = (ρ⁻¹ * ρ) * ‖w‖⁻¹ := by ring
        _ = 1 * ‖w‖⁻¹ := by rw [inv_mul_cancel₀ hρ0.ne']
        _ = ‖w‖⁻¹ := one_mul _
    rw [h1, h2]
  rw [hid]
  have htri : ‖ζ‖ - ‖w⁻¹‖ ≤ ‖ζ - w⁻¹‖ := norm_sub_norm_le ζ w⁻¹
  rwa [hζ_norm, norm_inv] at htri

/-- On `sphere 0 ρ⁻¹`, `ζ - w⁻¹` is nonzero whenever `0 < ρ < ‖w‖`
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem sub_inv_near_ne_zero_on_sphere {w ζ : ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hw : ρ < ‖w‖) (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ⁻¹) :
    ζ - w⁻¹ ≠ 0 := by
  have hw_pos : 0 < ‖w‖ := lt_trans hρ0 hw
  have hprod_pos : 0 < ρ⁻¹ * ‖w‖⁻¹ * |ρ - ‖w‖| :=
    mul_pos (mul_pos (inv_pos.mpr hρ0) (inv_pos.mpr hw_pos)) (abs_pos.mpr (sub_ne_zero.mpr hw.ne))
  exact norm_pos_iff.mp (lt_of_lt_of_le hprod_pos (norm_sub_inv_near_ge_on_sphere hρ0 hw hζ))

/-- Product modulus lower bound for `∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)` along `sphere 0 ρ⁻¹`
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem norm_prod_sub_inv_nearLe_ge_on_sphere {n : ℕ} {z : Fin n → ℂ} {k s : ℕ} {ρ : ℝ} {ζ : ℂ}
    (hsk : s < k) (hkn : k ≤ n) (hρ0 : 0 < ρ)
    (hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖) (hζ : ζ ∈ Metric.sphere (0 : ℂ) ρ⁻¹) :
    (ρ⁻¹) ^ (s + 1) * (∏ r ∈ nearLe n s, ‖z r‖)⁻¹ * (∏ r ∈ nearLe n s, |ρ - ‖z r‖|) ≤
      ‖∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)‖ := by
  rw [norm_prod, ← Finset.prod_inv_distrib]
  have hle : ∏ r ∈ nearLe n s, (ρ⁻¹ * ‖z r‖⁻¹ * |ρ - ‖z r‖|) ≤
      ∏ r ∈ nearLe n s, ‖ζ - (z r)⁻¹‖ := by
    refine Finset.prod_le_prod₀ ?_ fun r hr ↦ norm_sub_inv_near_ge_on_sphere hρ0
      (hnear r (Nat.lt_of_le_of_lt (mem_nearLe.mp hr) hsk)) hζ
    intro r _
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ0.le) (inv_nonneg.mpr (norm_nonneg _)))
      (abs_nonneg _)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    card_nearLe_of_lt (Nat.lt_of_lt_of_le hsk hkn)] at hle
  exact hle

/-- Telescoping Newton-series identity in cleared-denominator form, valid for arbitrary node tuples
`z : Fin n → ℂ` (including repeated or zero nodes) whenever `ζ` avoids `(z r)⁻¹` for `r < k`
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem mul_sum_nearBelow_div_nearLe {n : ℕ} (z : Fin n → ℂ) {k : ℕ} (hkn : k ≤ n)
    (u ζ : ℂ) (hζ : ∀ r : Fin n, (r : ℕ) < k → ζ - (z r)⁻¹ ≠ 0) :
    (ζ - u) * ∑ s ∈ Finset.range k,
        (∏ r ∈ nearBelow n s, (u - (z r)⁻¹)) / (∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)) =
      1 - (∏ r ∈ nearBelow n k, (u - (z r)⁻¹)) / (∏ r ∈ nearBelow n k, (ζ - (z r)⁻¹)) := by
  let T : ℕ → ℂ := fun s ↦
    (∏ r ∈ nearBelow n s, (u - (z r)⁻¹)) / (∏ r ∈ nearBelow n s, (ζ - (z r)⁻¹))
  have hstep : ∀ s ∈ Finset.range k,
      (ζ - u) * ((∏ r ∈ nearBelow n s, (u - (z r)⁻¹)) / (∏ r ∈ nearLe n s, (ζ - (z r)⁻¹))) =
        T s - T (s + 1) := by
    intro s hs
    have hsk : s < k := Finset.mem_range.mp hs
    have hsn : s < n := Nat.lt_of_lt_of_le hsk hkn
    set rs : Fin n := ⟨s, hsn⟩
    have hrs_notMem : rs ∉ nearBelow n s := notMem_nearBelow_self hsn
    have hden_rs : ζ - (z rs)⁻¹ ≠ 0 := hζ rs hsk
    have hden_below : ∏ r ∈ nearBelow n s, (ζ - (z r)⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ hζ r (Nat.lt_trans (mem_nearBelow.mp hr) hsk)
    have hnearLe_prod : ∏ r ∈ nearLe n s, (ζ - (z r)⁻¹) =
        (ζ - (z rs)⁻¹) * ∏ r ∈ nearBelow n s, (ζ - (z r)⁻¹) := by
      rw [nearLe_eq_insert_nearBelow hsn, Finset.prod_insert hrs_notMem]
    have hT_succ : T (s + 1) = ((u - (z rs)⁻¹) * ∏ r ∈ nearBelow n s, (u - (z r)⁻¹)) /
        ((ζ - (z rs)⁻¹) * ∏ r ∈ nearBelow n s, (ζ - (z r)⁻¹)) := by
      dsimp only [T]
      rw [nearBelow_succ_eq_nearLe, nearLe_eq_insert_nearBelow hsn,
        Finset.prod_insert hrs_notMem, Finset.prod_insert hrs_notMem]
    rw [hT_succ, hnearLe_prod]
    dsimp only [T]
    field_simp [hden_rs, hden_below]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hstep, Finset.sum_range_sub' T k]
  have hT0 : T 0 = 1 := by simp only [T, nearBelow_zero, Finset.prod_empty, div_one]
  rw [hT0]

/-- Divided form of the Newton-series telescoping identity when `ζ - u ≠ 0`
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem sum_nearBelow_div_nearLe_eq {n : ℕ} (z : Fin n → ℂ) {k : ℕ} (hkn : k ≤ n)
    (u ζ : ℂ) (huζ : ζ - u ≠ 0) (hζ : ∀ r : Fin n, (r : ℕ) < k → ζ - (z r)⁻¹ ≠ 0) :
    ∑ s ∈ Finset.range k,
        (∏ r ∈ nearBelow n s, (u - (z r)⁻¹)) / (∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)) =
      (ζ - u)⁻¹ *
        (1 - (∏ r ∈ nearBelow n k, (u - (z r)⁻¹)) / (∏ r ∈ nearBelow n k, (ζ - (z r)⁻¹))) := by
  rw [← mul_sum_nearBelow_div_nearLe z hkn u ζ hζ, inv_mul_cancel_left₀ huζ]

/-- Specializing `sum_nearBelow_div_nearLe_eq` to a reciprocal near-cluster node `u = (z i)⁻¹`
(`(i : ℕ) < k`) collapses the remainder product to `0` and yields `(ζ - (z i)⁻¹)⁻¹`
(`\ref{lem:turan-near-poles-and-telescoping}`). -/
theorem sum_nearBelow_div_nearLe_at_inv_near {n : ℕ} (z : Fin n → ℂ) {k : ℕ} (hkn : k ≤ n)
    {i : Fin n} (hi : (i : ℕ) < k) {ζ : ℂ}
    (hζ : ∀ r : Fin n, (r : ℕ) < k → ζ - (z r)⁻¹ ≠ 0) :
    ∑ s ∈ Finset.range k,
        (∏ r ∈ nearBelow n s, ((z i)⁻¹ - (z r)⁻¹)) / (∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)) =
      (ζ - (z i)⁻¹)⁻¹ := by
  rw [sum_nearBelow_div_nearLe_eq z hkn (z i)⁻¹ ζ (hζ i hi) hζ]
  have hzero : ∏ r ∈ nearBelow n k, ((z i)⁻¹ - (z r)⁻¹) = 0 :=
    Finset.prod_eq_zero (mem_nearBelow.mpr hi) (sub_self _)
  rw [hzero, zero_div, sub_zero, mul_one]

/-! ### 4. Hermite–Newton Contour Coefficients and Mixed Filter Polynomial -/

/-- Scalar Hermite–Newton contour coefficient along the circle `C(0, ρ⁻¹)`
(`\ref{def:turan-second-filter-poly}`). -/
noncomputable def contourNewtonCoeff {n : ℕ} (z : Fin n → ℂ) (m k s : ℕ) (ρ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(0, ρ⁻¹),
      ζ ^ (m + n) / (farRecipDenom z k ζ * ∏ r ∈ nearLe n s, (ζ - (z r)⁻¹))

/-- Mixed annihilator–Newton basis polynomial for mode `s`
(`\ref{def:turan-second-filter-poly}`). -/
noncomputable def secondFilterTerm {n : ℕ} (z : Fin n → ℂ) (k s : ℕ) (m : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ (m + k - s) *
    (∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j))) *
    (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X))

/-- The Montgomery–Turán mixed annihilator–interpolant filter polynomial
(`\ref{def:turan-second-filter-poly}`). -/
noncomputable def secondFilterPoly {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ) : Polynomial ℂ :=
  ∑ s ∈ Finset.range k, Polynomial.C (contourNewtonCoeff z m k s ρ) * secondFilterTerm z k s m

/-- Definitional expansion of `TuranSecond.contourNewtonCoeff`
(`\ref{def:turan-second-filter-poly}`). -/
theorem contourNewtonCoeff_def {n : ℕ} (z : Fin n → ℂ) (m k s : ℕ) (ρ : ℝ) :
    contourNewtonCoeff z m k s ρ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, ρ⁻¹), ζ ^ (m + n) / (farRecipDenom z k ζ * ∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)) := rfl

/-- Definitional expansion of `TuranSecond.secondFilterTerm`
(`\ref{def:turan-second-filter-poly}`). -/
theorem secondFilterTerm_def {n : ℕ} (z : Fin n → ℂ) (k s : ℕ) (m : ℕ) :
    secondFilterTerm z k s m = Polynomial.X ^ (m + k - s) *
      (∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j))) *
      (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X)) := rfl

/-- Definitional expansion of `TuranSecond.secondFilterPoly`
(`\ref{def:turan-second-filter-poly}`). -/
theorem secondFilterPoly_def {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ) :
    secondFilterPoly z m k ρ = ∑ s ∈ Finset.range k,
      Polynomial.C (contourNewtonCoeff z m k s ρ) * secondFilterTerm z k s m := rfl

/-- At degenerate cutoff `k = 0`, the filter polynomial sum is empty and hence zero
(`\ref{def:turan-second-filter-poly}`). -/
@[simp] theorem secondFilterPoly_zero_cutoff {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (ρ : ℝ) :
    secondFilterPoly z m 0 ρ = 0 := by
  simp only [secondFilterPoly, Finset.range_zero, Finset.sum_empty]

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma two_pi_I_inv_mul_circleIntegral_div_sub {R : ℝ} {w : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R)) (hw : w ∈ Metric.ball (0 : ℂ) R) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ ζ in C(0, R), f ζ / (ζ - w)) = f w := by
  have hR0 : 0 ≤ R := (dist_nonneg.trans_lt hw).le
  have hcongr : EqOn (fun ζ ↦ f ζ / (ζ - w)) (fun ζ ↦ (ζ - w)⁻¹ • f ζ) (Metric.sphere 0 R) := by
    intro ζ _
    dsimp only
    rw [smul_eq_mul, div_eq_inv_mul]
  rw [circleIntegral.integral_congr hR0 hcongr, hf.circleIntegral_sub_inv_smul hw,
    smul_eq_mul, inv_mul_cancel_left₀ two_pi_I_ne_zero]

private lemma continuousOn_contourNewtonIntegrand {n : ℕ} {z : Fin n → ℂ} {m k s : ℕ} {ρ : ℝ}
    (hsk : s < k) (hρ0 : 0 < ρ)
    (hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖)
    (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ) :
    ContinuousOn
      (fun ζ : ℂ ↦ ζ ^ (m + n) / (farRecipDenom z k ζ * ∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)))
      (Metric.sphere (0 : ℂ) ρ⁻¹) := by
  have hfar_cont : ContinuousOn (farRecipDenom z k) (Metric.sphere (0 : ℂ) ρ⁻¹) :=
    (differentiableOn_farRecipDenom z k (Metric.sphere (0 : ℂ) ρ⁻¹)).continuousOn
  have hnear_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ∏ r ∈ nearLe n s, (ζ - (z r)⁻¹))
      (Metric.sphere (0 : ℂ) ρ⁻¹) :=
    differentiableOn_finset_prod (nearLe n s) (fun r ζ ↦ ζ - (z r)⁻¹) _ fun _ _ ↦
      differentiableOn_id.sub (differentiableOn_const _)
  refine (continuousOn_id.pow (m + n)).div (hfar_cont.mul hnear_diff.continuousOn) fun ζ hζ ↦ ?_
  refine mul_ne_zero
    (farRecipDenom_ne_zero_of_mem_closedBall hρ0 hfar (sphere_subset_closedBall hζ)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun r hr ↦
    sub_inv_near_ne_zero_on_sphere hρ0 (hnear r (Nat.lt_of_le_of_lt (mem_nearLe.mp hr) hsk)) hζ

/-! ### 5. Cornerstone I: Support Containment -/

/-- Every basis polynomial `secondFilterTerm z k s m` with `s < k` is divisible by `X ^ (m + 1)`
(`\ref{thm:turan-support-second-filter}`). -/
theorem dvd_secondFilterTerm_X_pow {n : ℕ} (z : Fin n → ℂ) {k s : ℕ} (m : ℕ) (hsk : s < k) :
    Polynomial.X ^ (m + 1) ∣ secondFilterTerm z k s m := by
  have hexp : m + 1 ≤ m + k - s := by omega
  rw [secondFilterTerm_def, mul_assoc]
  exact dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X hexp) _

/-- Coefficients of `secondFilterTerm z k s m` below index `m + 1` vanish whenever `s < k`
(`\ref{thm:turan-support-second-filter}`). -/
theorem coeff_secondFilterTerm_eq_zero_of_lt {n : ℕ} (z : Fin n → ℂ) {k s : ℕ} (m : ℕ)
    (hsk : s < k) {ν : ℕ} (hν : ν < m + 1) :
    (secondFilterTerm z k s m).coeff ν = 0 := by
  obtain ⟨Q, hQ⟩ := dvd_secondFilterTerm_X_pow z m hsk
  rw [hQ, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun hge ↦ absurd hge (not_le_of_gt hν)

private lemma natDegree_prod_le_card {n : ℕ} (S : Finset (Fin n)) (F : Fin n → Polynomial ℂ)
    (hF : ∀ i ∈ S, (F i).natDegree ≤ 1) :
    (∏ i ∈ S, F i).natDegree ≤ S.card := by
  calc (∏ i ∈ S, F i).natDegree
      ≤ ∑ i ∈ S, (F i).natDegree := Polynomial.natDegree_prod_le S F
    _ ≤ ∑ _i ∈ S, (1 : ℕ) := Finset.sum_le_sum hF
    _ = S.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]

private lemma natDegree_one_sub_C_mul_X_le (c : ℂ) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  calc (1 - Polynomial.C c * Polynomial.X).natDegree
      ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.C c * Polynomial.X).natDegree :=
        Polynomial.natDegree_sub_le _ _
    _ ≤ max 0 ((Polynomial.C c).natDegree + (Polynomial.X : Polynomial ℂ).natDegree) :=
        max_le_max Polynomial.natDegree_one.le Polynomial.natDegree_mul_le
    _ = 1 := by
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, max_eq_right,
          zero_le_one]

/-- For `s < k` and `k ≤ n`, `secondFilterTerm z k s m` has `natDegree` at most `m + n`
(`\ref{thm:turan-support-second-filter}`). -/
theorem natDegree_secondFilterTerm_le {n : ℕ} (z : Fin n → ℂ) {k s : ℕ} (m : ℕ)
    (hsk : s < k) (hkn : k ≤ n) :
    (secondFilterTerm z k s m).natDegree ≤ m + n := by
  rw [secondFilterTerm_def]
  calc (Polynomial.X ^ (m + k - s) * (∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j))) *
          (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X))).natDegree
      ≤ (Polynomial.X ^ (m + k - s) *
          (∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j)))).natDegree +
          (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.X : Polynomial ℂ) ^ (m + k - s)).natDegree +
          (∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j))).natDegree +
          (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X)).natDegree := by
        gcongr
        exact Polynomial.natDegree_mul_le
    _ ≤ (m + k - s) + (farIdx n k).card + (nearBelow n s).card := by
        rw [Polynomial.natDegree_X_pow]
        gcongr
        · exact natDegree_prod_le_card (farIdx n k) _ fun j _ ↦
            le_of_eq (Polynomial.natDegree_X_sub_C (z j))
        · exact natDegree_prod_le_card (nearBelow n s) _ fun r _ ↦
            natDegree_one_sub_C_mul_X_le (z r)⁻¹
    _ = m + n := exponent_add_card_eq hsk hkn

/-- Support of each basis polynomial `secondFilterTerm z k s m` (`s < k ≤ n`) lies in
`Finset.Icc (m + 1) (m + n)` (`\ref{thm:turan-support-second-filter}`). -/
theorem support_secondFilterTerm_subset {n : ℕ} (z : Fin n → ℂ) {k s : ℕ} (m : ℕ)
    (hsk : s < k) (hkn : k ≤ n) :
    ∀ ν ∈ (secondFilterTerm z k s m).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  intro ν hν
  have hne : (secondFilterTerm z k s m).coeff ν ≠ 0 := Polynomial.mem_support_iff.mp hν
  rw [Finset.mem_Icc]
  refine ⟨?_, le_trans (Polynomial.le_natDegree_of_ne_zero hne)
    (natDegree_secondFilterTerm_le z m hsk hkn)⟩
  by_contra hlt
  exact hne (coeff_secondFilterTerm_eq_zero_of_lt z m hsk (Nat.lt_of_not_ge hlt))

/-- **Support Theorem for `secondFilterPoly`** (`\ref{thm:turan-support-second-filter}`).
Whenever `1 ≤ k` and `k ≤ n` (without any modulus hypotheses on `z` or `ρ`), every nonzero
monomial exponent of `secondFilterPoly z m k ρ` lies in `{m + 1, ..., m + n}`. -/
theorem support_secondFilterPoly_subset {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ ν ∈ (secondFilterPoly z m k ρ).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  intro ν hν
  have hne : (secondFilterPoly z m k ρ).coeff ν ≠ 0 := Polynomial.mem_support_iff.mp hν
  rw [secondFilterPoly_def, Polynomial.finsetSum_coeff] at hne
  obtain ⟨s, hs_range, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Polynomial.coeff_C_mul] at hs_ne
  have hsk : s < k := Nat.lt_of_le_of_lt
    (Nat.le_sub_one_of_lt (Finset.mem_range.mp hs_range)) (Nat.sub_lt hk1 Nat.zero_lt_one)
  exact support_secondFilterTerm_subset z m hsk hkn ν
    (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs_ne))

/-- All coefficients of `secondFilterPoly z m k ρ` strictly below `m + 1` vanish when `1 ≤ k ≤ n`
(`\ref{thm:turan-support-second-filter}`). -/
theorem coeff_secondFilterPoly_eq_zero_of_lt {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {ν : ℕ} (hν : ν < m + 1) :
    (secondFilterPoly z m k ρ).coeff ν = 0 := by
  by_contra hne
  have hmem :=
    support_secondFilterPoly_subset z m k ρ hk1 hkn ν (Polynomial.mem_support_iff.mpr hne)
  rw [Finset.mem_Icc] at hmem
  omega

/-- The degree `natDegree` of `secondFilterPoly z m k ρ` is at most `m + n` when `1 ≤ k ≤ n`
(`\ref{thm:turan-support-second-filter}`). -/
theorem natDegree_secondFilterPoly_le {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (secondFilterPoly z m k ρ).natDegree ≤ m + n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro ν hν
  by_contra hne
  have hmem :=
    support_secondFilterPoly_subset z m k ρ hk1 hkn ν (Polynomial.mem_support_iff.mpr hne)
  rw [Finset.mem_Icc] at hmem
  omega

/-- Evaluation of `secondFilterPoly z m k ρ` expands solely over exponents in
`Finset.Icc (m + 1) (m + n)` (`\ref{thm:turan-support-second-filter}`). -/
theorem eval_secondFilterPoly_eq_sum_Icc {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (w : ℂ) :
    (secondFilterPoly z m k ρ).eval w =
      ∑ ν ∈ Finset.Icc (m + 1) (m + n), (secondFilterPoly z m k ρ).coeff ν * w ^ ν := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_subset (support_secondFilterPoly_subset z m k ρ hk1 hkn) fun ν _ hnotMem ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hnotMem, zero_mul]

/-! ### 6. Cornerstones II & III: Far-Cluster Vanishing and Near-Cluster Unit Interpolation -/

/-- Every basis polynomial `secondFilterTerm z k s m` vanishes at each far-cluster node `z j`
(`k ≤ (j : ℕ)`) (`\ref{thm:turan-eval-far-vanishing}`). -/
theorem eval_secondFilterTerm_eq_zero_of_ge {n : ℕ} (z : Fin n → ℂ) (k s m : ℕ)
    {j : Fin n} (hj : k ≤ (j : ℕ)) :
    (secondFilterTerm z k s m).eval (z j) = 0 := by
  rw [secondFilterTerm_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod]
  have hprod_zero : ∏ j' ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j')).eval (z j) = 0 := by
    refine Finset.prod_eq_zero (mem_farIdx.mpr hj) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  rw [hprod_zero, mul_zero, zero_mul]

/-- **Far-Cluster Vanishing Theorem** (`\ref{thm:turan-eval-far-vanishing}`).
For every `j : Fin n` with `k ≤ (j : ℕ)`, `(secondFilterPoly z m k ρ).eval (z j) = 0`,
unconditionally with respect to repeated or zero nodes. -/
theorem eval_secondFilterPoly_ge {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ)
    {j : Fin n} (hj : k ≤ (j : ℕ)) :
    (secondFilterPoly z m k ρ).eval (z j) = 0 := by
  rw [secondFilterPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_secondFilterTerm_eq_zero_of_ge z k s m hj,
    mul_zero]

/-- Reciprocal factorization of `(secondFilterTerm z k s m).eval w` at any nonzero `w : ℂ`
for `s < k ≤ n` (`\ref{thm:turan-eval-near-interpolation}`). -/
theorem eval_secondFilterTerm_of_ne_zero {n : ℕ} (z : Fin n → ℂ) {k s : ℕ} (m : ℕ)
    (hsk : s < k) (hkn : k ≤ n) {w : ℂ} (hw : w ≠ 0) :
    (secondFilterTerm z k s m).eval w =
      w ^ (m + n) * farRecipDenom z k w⁻¹ * ∏ r ∈ nearBelow n s, (w⁻¹ - (z r)⁻¹) := by
  rw [secondFilterTerm_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_prod]
  have hfar_eval : ∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j)).eval w =
      w ^ (farIdx n k).card * farRecipDenom z k w⁻¹ := by
    have hcongr : ∀ j ∈ farIdx n k,
        (Polynomial.X - Polynomial.C (z j)).eval w = w * (1 - z j * w⁻¹) := fun j _ ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hw, mul_one]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const, farRecipDenom_def]
  have hnear_eval : ∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X).eval w =
      w ^ (nearBelow n s).card * ∏ r ∈ nearBelow n s, (w⁻¹ - (z r)⁻¹) := by
    have hcongr : ∀ r ∈ nearBelow n s,
        (1 - Polynomial.C (z r)⁻¹ * Polynomial.X).eval w = w * (w⁻¹ - (z r)⁻¹) := fun r _ ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [mul_sub, mul_inv_cancel₀ hw, mul_comm w (z r)⁻¹]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hfar_eval, hnear_eval]
  calc w ^ (m + k - s) * (w ^ (farIdx n k).card * farRecipDenom z k w⁻¹) *
        (w ^ (nearBelow n s).card * ∏ r ∈ nearBelow n s, (w⁻¹ - (z r)⁻¹))
      = (w ^ (m + k - s) * w ^ (farIdx n k).card * w ^ (nearBelow n s).card) *
          farRecipDenom z k w⁻¹ * ∏ r ∈ nearBelow n s, (w⁻¹ - (z r)⁻¹) := by ring
    _ = w ^ ((m + k - s) + (farIdx n k).card + (nearBelow n s).card) *
          farRecipDenom z k w⁻¹ * ∏ r ∈ nearBelow n s, (w⁻¹ - (z r)⁻¹) := by
        rw [← pow_add, ← pow_add]
    _ = w ^ (m + n) * farRecipDenom z k w⁻¹ * ∏ r ∈ nearBelow n s, (w⁻¹ - (z r)⁻¹) := by
        rw [exponent_add_card_eq hsk hkn]

/-- **Near-Cluster Unit Interpolation Theorem** (`\ref{thm:turan-eval-near-interpolation}`).
Under radial separation `0 < ρ`, `ρ < ‖z r‖` for `(r : ℕ) < k`, and `‖z j‖ < ρ` for `k ≤ (j : ℕ)`,
`secondFilterPoly z m k ρ` evaluates to `1` at every near-cluster node `z i` (`(i : ℕ) < k`),
even when near-cluster nodes have arbitrary multiplicities or far-cluster nodes vanish. -/
theorem eval_secondFilterPoly_lt {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ : ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hρ0 : 0 < ρ)
    (hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖)
    (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ)
    {i : Fin n} (hi : (i : ℕ) < k) :
    (secondFilterPoly z m k ρ).eval (z i) = 1 := by
  have hik : (i : ℕ) < k :=
    Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt hi) (Nat.sub_lt hk1 Nat.zero_lt_one)
  have hzi_ne : z i ≠ 0 := near_ne_zero hρ0 (hnear i hik)
  let f : ℂ → ℂ := fun ζ ↦ ζ ^ (m + n) / farRecipDenom z k ζ
  let c : ℂ := (z i) ^ (m + n) * farRecipDenom z k (z i)⁻¹
  let g : ℕ → ℂ → ℂ := fun s ζ ↦ (∏ r ∈ nearBelow n s, ((z i)⁻¹ - (z r)⁻¹)) *
    (ζ ^ (m + n) / (farRecipDenom z k ζ * ∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)))
  have hterm : ∀ s ∈ Finset.range k,
      (Polynomial.C (contourNewtonCoeff z m k s ρ) * secondFilterTerm z k s m).eval (z i) =
        c * (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, ρ⁻¹), g s ζ := by
    intro s hs
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      eval_secondFilterTerm_of_ne_zero z m (Finset.mem_range.mp hs) hkn hzi_ne,
      contourNewtonCoeff_def]
    dsimp only [c, g]
    rw [circleIntegral.integral_const_mul]
    ring
  have hg_int : ∀ s ∈ Finset.range k, CircleIntegrable (g s) 0 ρ⁻¹ := fun s hs ↦
    (continuousOn_const.mul
      (continuousOn_contourNewtonIntegrand (Finset.mem_range.mp hs) hρ0 hnear hfar))
      |>.circleIntegrable (inv_nonneg.mpr hρ0.le)
  rw [secondFilterPoly_def, Polynomial.eval_finsetSum, Finset.sum_congr rfl hterm,
    ← Finset.mul_sum, ← circleIntegral.integral_fun_sum hg_int]
  have hcongr_sum : EqOn (fun ζ ↦ ∑ s ∈ Finset.range k, g s ζ) (fun ζ ↦ f ζ / (ζ - (z i)⁻¹))
      (Metric.sphere (0 : ℂ) ρ⁻¹) := by
    intro ζ hζ
    dsimp only
    have hpoles : ∀ r : Fin n, (r : ℕ) < k → ζ - (z r)⁻¹ ≠ 0 :=
      fun r hr ↦ sub_inv_near_ne_zero_on_sphere hρ0 (hnear r hr) hζ
    have hrew : ∀ s ∈ Finset.range k, g s ζ = f ζ *
        ((∏ r ∈ nearBelow n s, ((z i)⁻¹ - (z r)⁻¹)) / (∏ r ∈ nearLe n s, (ζ - (z r)⁻¹))) := by
      intro s _
      dsimp only [g, f]
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
      sum_nearBelow_div_nearLe_at_inv_near z hkn hi hpoles, div_eq_mul_inv]
  rw [circleIntegral.integral_congr (inv_nonneg.mpr hρ0.le) hcongr_sum, mul_assoc]
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ⁻¹) :=
    differentiableOn_pow_div_farRecipDenom (m + n) hρ0 hfar
  have hwi_ball : (z i)⁻¹ ∈ Metric.ball (0 : ℂ) ρ⁻¹ := inv_near_mem_ball hρ0 (hnear i hi)
  rw [two_pi_I_inv_mul_circleIntegral_div_sub hf_diff hwi_ball]
  have hfar_ne : farRecipDenom z k (z i)⁻¹ ≠ 0 :=
    farRecipDenom_ne_zero_of_mem_closedBall hρ0 hfar (ball_subset_closedBall hwi_ball)
  dsimp only [c, f]
  have hpow_cancel : (z i) ^ (m + n) * ((z i)⁻¹) ^ (m + n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hzi_ne, one_pow]
  calc (z i) ^ (m + n) * farRecipDenom z k (z i)⁻¹ *
        (((z i)⁻¹) ^ (m + n) / farRecipDenom z k (z i)⁻¹)
      = ((z i) ^ (m + n) * ((z i)⁻¹) ^ (m + n)) *
          (farRecipDenom z k (z i)⁻¹ / farRecipDenom z k (z i)⁻¹) := by ring
    _ = 1 * 1 := by rw [hpow_cancel, div_self hfar_ne]
    _ = 1 := mul_one 1

/-! ### 7. Cornerstone IV: Sharp `ℓ¹` Coefficient Norm Bound -/

private noncomputable def polyCoeffNormSum (P : Polynomial ℂ) : ℝ := ∑ ν ∈ P.support, ‖P.coeff ν‖

private lemma polyCoeffNormSum_eq_sum_of_subset {P : Polynomial ℂ} {S : Finset ℕ}
    (hS : P.support ⊆ S) : polyCoeffNormSum P = ∑ ν ∈ S, ‖P.coeff ν‖ := by
  rw [polyCoeffNormSum]
  refine Finset.sum_subset hS fun ν _ hnotMem ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hnotMem, norm_zero]

private lemma polyCoeffNormSum_zero : polyCoeffNormSum 0 = 0 := by
  simp only [polyCoeffNormSum, Polynomial.support_zero, Finset.sum_empty]

private lemma polyCoeffNormSum_one : polyCoeffNormSum 1 = 1 := by
  rw [polyCoeffNormSum_eq_sum_of_subset (S := {0})]
  · simp only [Finset.sum_singleton, AddMonoidAlgebra.coeff_one_zero, norm_one]
  · intro ν hν
    have hne : (1 : Polynomial ℂ).coeff ν ≠ 0 := Polynomial.mem_support_iff.mp hν
    rw [Polynomial.coeff_one] at hne
    split_ifs at hne with h0
    · exact Finset.mem_singleton.mpr h0
    · exact False.elim (hne rfl)

private lemma polyCoeffNormSum_add_le (P Q : Polynomial ℂ) :
    polyCoeffNormSum (P + Q) ≤ polyCoeffNormSum P + polyCoeffNormSum Q := by
  rw [polyCoeffNormSum_eq_sum_of_subset Polynomial.support_add,
    polyCoeffNormSum_eq_sum_of_subset Finset.subset_union_left,
    polyCoeffNormSum_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

private lemma polyCoeffNormSum_finset_sum_le {ι : Type*} (S : Finset ι) (F : ι → Polynomial ℂ) :
    polyCoeffNormSum (∑ i ∈ S, F i) ≤ ∑ i ∈ S, polyCoeffNormSum (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, polyCoeffNormSum_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (polyCoeffNormSum_add_le _ _) (add_le_add_right ih _)

private lemma polyCoeffNormSum_C_mul (c : ℂ) (P : Polynomial ℂ) :
    polyCoeffNormSum (Polynomial.C c * P) = ‖c‖ * polyCoeffNormSum P := by
  have hsub : (Polynomial.C c * P).support ⊆ P.support := fun ν hν ↦ by
    have hne := Polynomial.mem_support_iff.mp hν
    rw [Polynomial.coeff_C_mul] at hne
    exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [polyCoeffNormSum_eq_sum_of_subset hsub, polyCoeffNormSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Polynomial.coeff_C_mul, norm_mul]

private lemma polyCoeffNormSum_X_mul (P : Polynomial ℂ) :
    polyCoeffNormSum (Polynomial.X * P) = polyCoeffNormSum P := by
  have hsub : (Polynomial.X * P).support ⊆ P.support.image (· + 1) := by
    intro ν hν
    have hne := Polynomial.mem_support_iff.mp hν
    cases ν with
    | zero =>
      rw [mul_comm, Polynomial.coeff_mul_X_zero] at hne
      exact False.elim (hne rfl)
    | succ μ =>
      rw [Polynomial.coeff_X_mul] at hne
      exact Finset.mem_image.mpr ⟨μ, Polynomial.mem_support_iff.mpr hne, rfl⟩
  rw [polyCoeffNormSum_eq_sum_of_subset hsub, polyCoeffNormSum,
    Finset.sum_image (fun a _ b _ hab ↦ Nat.add_right_cancel hab)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Polynomial.coeff_X_mul]

private lemma polyCoeffNormSum_X_pow_mul (d : ℕ) (P : Polynomial ℂ) :
    polyCoeffNormSum (Polynomial.X ^ d * P) = polyCoeffNormSum P := by
  induction d with
  | zero => rw [pow_zero, one_mul]
  | succ d ih => rw [pow_succ', mul_assoc, polyCoeffNormSum_X_mul, ih]

private lemma polyCoeffNormSum_linear_mul_le (a b : ℂ) (P : Polynomial ℂ) :
    polyCoeffNormSum ((Polynomial.C a + Polynomial.C b * Polynomial.X) * P) ≤
      (‖a‖ + ‖b‖) * polyCoeffNormSum P := by
  have hexp : (Polynomial.C a + Polynomial.C b * Polynomial.X) * P =
      Polynomial.C a * P + Polynomial.C b * (Polynomial.X * P) := by ring
  rw [hexp]
  calc polyCoeffNormSum (Polynomial.C a * P + Polynomial.C b * (Polynomial.X * P))
      ≤ polyCoeffNormSum (Polynomial.C a * P) +
          polyCoeffNormSum (Polynomial.C b * (Polynomial.X * P)) := polyCoeffNormSum_add_le _ _
    _ = ‖a‖ * polyCoeffNormSum P + ‖b‖ * polyCoeffNormSum P := by
        rw [polyCoeffNormSum_C_mul, polyCoeffNormSum_C_mul, polyCoeffNormSum_X_mul]
    _ = (‖a‖ + ‖b‖) * polyCoeffNormSum P := by ring

private lemma polyCoeffNormSum_prod_linear_mul_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (P : Polynomial ℂ) :
    polyCoeffNormSum ((∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) * P) ≤
      (∏ i ∈ S, (‖a i‖ + ‖b i‖)) * polyCoeffNormSum P := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, one_mul, one_mul]
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_assoc]
    calc polyCoeffNormSum ((Polynomial.C (a x) + Polynomial.C (b x) * Polynomial.X) *
            ((∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) * P))
        ≤ (‖a x‖ + ‖b x‖) * polyCoeffNormSum
            ((∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) * P) :=
          polyCoeffNormSum_linear_mul_le _ _ _
      _ ≤ (‖a x‖ + ‖b x‖) * ((∏ i ∈ S, (‖a i‖ + ‖b i‖)) * polyCoeffNormSum P) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((‖a x‖ + ‖b x‖) * ∏ i ∈ S, (‖a i‖ + ‖b i‖)) * polyCoeffNormSum P := by ring

/-- Factored `ℓ¹` coefficient norm upper bound for each basis polynomial `secondFilterTerm z k s m`
(`\ref{lem:turan-term-coeff-and-contour-bounds}`). -/
theorem coeff_norm_sum_secondFilterTerm_le {n : ℕ} (z : Fin n → ℂ) (k s m : ℕ) :
    ∑ ν ∈ (secondFilterTerm z k s m).support, ‖(secondFilterTerm z k s m).coeff ν‖ ≤
      (∏ j ∈ farIdx n k, (1 + ‖z j‖)) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹)) := by
  change polyCoeffNormSum (secondFilterTerm z k s m) ≤ _
  rw [secondFilterTerm_def, mul_assoc, polyCoeffNormSum_X_pow_mul]
  have hfar_lin : ∏ j ∈ farIdx n k, (Polynomial.X - Polynomial.C (z j)) =
      ∏ j ∈ farIdx n k, (Polynomial.C (-z j) + Polynomial.C 1 * Polynomial.X) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [map_neg, map_one, one_mul, sub_eq_neg_add]
  have hnear_lin : ∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X) =
      (∏ r ∈ nearBelow n s, (Polynomial.C 1 + Polynomial.C (-(z r)⁻¹) * Polynomial.X)) * 1 := by
    rw [mul_one]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [map_one, map_neg, neg_mul, sub_eq_add_neg]
  rw [hfar_lin]
  calc polyCoeffNormSum ((∏ j ∈ farIdx n k, (Polynomial.C (-z j) + Polynomial.C 1 * Polynomial.X)) *
          (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X)))
      ≤ (∏ j ∈ farIdx n k, (‖-z j‖ + ‖(1 : ℂ)‖)) *
          polyCoeffNormSum (∏ r ∈ nearBelow n s, (1 - Polynomial.C (z r)⁻¹ * Polynomial.X)) :=
        polyCoeffNormSum_prod_linear_mul_le _ _ _ _
    _ ≤ (∏ j ∈ farIdx n k, (‖-z j‖ + ‖(1 : ℂ)‖)) *
          ((∏ r ∈ nearBelow n s, (‖(1 : ℂ)‖ + ‖-(z r)⁻¹‖)) * polyCoeffNormSum 1) := by
        rw [hnear_lin]
        exact mul_le_mul_of_nonneg_left (polyCoeffNormSum_prod_linear_mul_le _ _ _ 1)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = (∏ j ∈ farIdx n k, (1 + ‖z j‖)) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹)) := by
        rw [polyCoeffNormSum_one, mul_one]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [norm_neg, norm_one, add_comm]
        · refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [norm_one, norm_neg, norm_inv]

/-- Modulus bound for the Hermite–Newton contour coefficient `contourNewtonCoeff z m k s ρ`
on `C(0, ρ⁻¹)` (`\ref{lem:turan-term-coeff-and-contour-bounds}`). -/
theorem norm_contourNewtonCoeff_le {n : ℕ} {z : Fin n → ℂ} {m k s : ℕ} {ρ : ℝ}
    (hsk : s < k) (hkn : k ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖)
    (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ) :
    ‖contourNewtonCoeff z m k s ρ‖ ≤
      (1 / ρ) ^ (m + n) * (∏ r ∈ nearLe n s, ‖z r‖) /
        ((∏ j ∈ farIdx n k, |ρ - ‖z j‖|) * (∏ r ∈ nearLe n s, |ρ - ‖z r‖|)) := by
  let Pfar : ℝ := ∏ j ∈ farIdx n k, |ρ - ‖z j‖|
  let Pnear : ℝ := ∏ r ∈ nearLe n s, |ρ - ‖z r‖|
  let Nnear : ℝ := ∏ r ∈ nearLe n s, ‖z r‖
  have hPfar_pos : 0 < Pfar := Finset.prod_pos fun j hj ↦
    abs_pos.mpr (sub_ne_zero.mpr (hfar j (mem_farIdx.mp hj)).ne')
  have hPnear_pos : 0 < Pnear := Finset.prod_pos fun r hr ↦
    abs_pos.mpr (sub_ne_zero.mpr (hnear r (Nat.lt_of_le_of_lt (mem_nearLe.mp hr) hsk)).ne)
  have hNnear_pos : 0 < Nnear := Finset.prod_pos fun r hr ↦
    lt_trans hρ0 (hnear r (Nat.lt_of_le_of_lt (mem_nearLe.mp hr) hsk))
  have hden_lb_pos : 0 < (ρ⁻¹) ^ ((n - k) + (s + 1)) * Nnear⁻¹ * (Pfar * Pnear) := by positivity
  have hcontour : ‖contourNewtonCoeff z m k s ρ‖ ≤
      ρ⁻¹ * ((ρ⁻¹) ^ (m + n) / ((ρ⁻¹) ^ ((n - k) + (s + 1)) * Nnear⁻¹ * (Pfar * Pnear))) := by
    rw [contourNewtonCoeff_def, ← smul_eq_mul]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (inv_nonneg.mpr hρ0.le) fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = ρ⁻¹ := by simpa only [mem_sphere_zero_iff_norm] using hζ
    rw [norm_div, norm_pow, hζ_norm, norm_mul]
    have hfar_ge : (ρ⁻¹) ^ (n - k) * Pfar ≤ ‖farRecipDenom z k ζ‖ :=
      norm_farRecipDenom_ge_on_sphere hkn hρ0 hfar hζ
    have hnear_ge : (ρ⁻¹) ^ (s + 1) * Nnear⁻¹ * Pnear ≤ ‖∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)‖ :=
      norm_prod_sub_inv_nearLe_ge_on_sphere hsk hkn hρ0 hnear hζ
    have hmul_ge : (ρ⁻¹) ^ ((n - k) + (s + 1)) * Nnear⁻¹ * (Pfar * Pnear) ≤
        ‖farRecipDenom z k ζ‖ * ‖∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)‖ := by
      calc (ρ⁻¹) ^ ((n - k) + (s + 1)) * Nnear⁻¹ * (Pfar * Pnear)
          = ((ρ⁻¹) ^ (n - k) * Pfar) * ((ρ⁻¹) ^ (s + 1) * Nnear⁻¹ * Pnear) := by
            rw [pow_add]
            ring
        _ ≤ ‖farRecipDenom z k ζ‖ * ‖∏ r ∈ nearLe n s, (ζ - (z r)⁻¹)‖ :=
            mul_le_mul hfar_ge hnear_ge (by positivity) (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) hden_lb_pos hmul_ge
  have hexp_split : m + n + 1 = (m + k - s) + ((n - k) + (s + 1)) := by omega
  have hrho_pow_ne : (ρ⁻¹) ^ ((n - k) + (s + 1)) ≠ 0 := pow_ne_zero _ (inv_ne_zero hρ0.ne')
  have hsimp :
      ρ⁻¹ * ((ρ⁻¹) ^ (m + n) / ((ρ⁻¹) ^ ((n - k) + (s + 1)) * Nnear⁻¹ * (Pfar * Pnear))) =
        (1 / ρ) ^ (m + k - s) * Nnear / (Pfar * Pnear) := by
    have hnum : ρ⁻¹ * (ρ⁻¹) ^ (m + n) = (ρ⁻¹) ^ (m + k - s) * (ρ⁻¹) ^ ((n - k) + (s + 1)) := by
      rw [← pow_succ', hexp_split, pow_add]
    rw [← mul_div_assoc, hnum, one_div]
    field_simp [hrho_pow_ne, hNnear_pos.ne', hPfar_pos.ne', hPnear_pos.ne']
  rw [hsimp] at hcontour
  have hone_le_inv : 1 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ0, one_mul]
    exact hρ1.le
  have hexp_le : m + k - s ≤ m + n := by omega
  exact le_trans hcontour (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hone_le_inv hexp_le) hNnear_pos.le)
    (mul_pos hPfar_pos hPnear_pos).le)

/-- Dropping the uninvolved near-cluster factors (`s < r < k`), each bounded by `|ρ - ‖z r‖| ≤ 1`,
shows that the partial separation product dominates the full separation product over `Fin n`
(`\ref{lem:turan-term-coeff-and-contour-bounds}`). -/
theorem prod_abs_sub_norm_le_farIdx_mul_nearLe {n : ℕ} {z : Fin n → ℂ} {k s : ℕ} {ρ : ℝ}
    (hsk : s < k) (hρ0 : 0 < ρ)
    (hnear_le_one : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖ ∧ ‖z i‖ ≤ 1) :
    ∏ j : Fin n, |ρ - ‖z j‖| ≤
      (∏ j ∈ farIdx n k, |ρ - ‖z j‖|) * (∏ r ∈ nearLe n s, |ρ - ‖z r‖|) := by
  let S : Finset (Fin n) := farIdx n k ∪ nearLe n s
  rw [← Finset.prod_union (disjoint_farIdx_nearLe hsk)]
  refine Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ S)
    (fun _ _ ↦ abs_nonneg _) fun j _ hj_notMem ↦ ?_
  have hj_not_far : j ∉ farIdx n k := fun h ↦ hj_notMem (Finset.mem_union_left _ h)
  rw [mem_farIdx, not_le] at hj_not_far
  obtain ⟨hj_gt, hj_le⟩ := hnear_le_one j hj_not_far
  rw [abs_of_neg (sub_neg.mpr hj_gt)]
  linarith

/-- Single-mode weighted `ℓ¹` bound showing exact cancellation of `‖z r‖⁻¹` between the contour
denominator and the reciprocal basis polynomial
(`\ref{lem:turan-term-coeff-and-contour-bounds}`). -/
theorem norm_contourNewtonCoeff_mul_term_sum_le {n : ℕ} {z : Fin n → ℂ} {m k s : ℕ} {ρ Δ : ℝ}
    (hsk : s < k) (hkn : k ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hΔ0 : 0 < Δ)
    (hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ)
    (hsep : 2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - ‖z j‖|) :
    ‖contourNewtonCoeff z m k s ρ‖ *
        (∑ ν ∈ (secondFilterTerm z k s m).support, ‖(secondFilterTerm z k s m).coeff ν‖) ≤
      (1 / ρ) ^ (m + n) * 2 ^ (n - k + s) / (2 * (Δ / 4) ^ n) := by
  have hsn : s < n := Nat.lt_of_lt_of_le hsk hkn
  have hcoeff :=
    norm_contourNewtonCoeff_le (m := m) hsk hkn hρ0 hρ1 (fun i hi ↦ (hnear i hi).1) hfar
  have hterm := coeff_norm_sum_secondFilterTerm_le z k s m
  have hcancel_near :
      (∏ r ∈ nearLe n s, ‖z r‖) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹)) ≤ 2 ^ s := by
    rw [nearLe_eq_insert_nearBelow hsn, Finset.prod_insert (notMem_nearBelow_self hsn),
      mul_assoc, ← Finset.prod_mul_distrib]
    have hprod_le_two : ∏ r ∈ nearBelow n s, (‖z r‖ * (1 + ‖z r‖⁻¹)) ≤ 2 ^ s := by
      calc ∏ r ∈ nearBelow n s, (‖z r‖ * (1 + ‖z r‖⁻¹))
          ≤ ∏ _r ∈ nearBelow n s, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
            obtain ⟨hr_gt, hr_le⟩ := hnear r (Nat.lt_trans (mem_nearBelow.mp hr) hsk)
            rw [mul_add, mul_one, mul_inv_cancel₀ (lt_trans hρ0 hr_gt).ne']
            linarith
        _ = 2 ^ (nearBelow n s).card := Finset.prod_const 2
        _ = 2 ^ s := by rw [card_nearBelow_of_le (Nat.le_of_lt hsn)]
    calc ‖z ⟨s, hsn⟩‖ * ∏ r ∈ nearBelow n s, (‖z r‖ * (1 + ‖z r‖⁻¹))
        ≤ 1 * 2 ^ s := mul_le_mul (hnear ⟨s, hsn⟩ hsk).2 hprod_le_two
            (Finset.prod_nonneg fun _ _ ↦ by positivity) zero_le_one
      _ = 2 ^ s := one_mul _
  have hfar_two : ∏ j ∈ farIdx n k, (1 + ‖z j‖) ≤ 2 ^ (n - k) := by
    calc ∏ j ∈ farIdx n k, (1 + ‖z j‖)
        ≤ ∏ _j ∈ farIdx n k, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hj_lt : ‖z j‖ < ρ := hfar j (mem_farIdx.mp hj)
          linarith
      _ = 2 ^ (farIdx n k).card := Finset.prod_const 2
      _ = 2 ^ (n - k) := by rw [card_farIdx_of_le hkn]
  have hnum_bound : (∏ r ∈ nearLe n s, ‖z r‖) *
      ((∏ j ∈ farIdx n k, (1 + ‖z j‖)) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹))) ≤
      2 ^ (n - k + s) := by
    calc (∏ r ∈ nearLe n s, ‖z r‖) *
          ((∏ j ∈ farIdx n k, (1 + ‖z j‖)) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹)))
        = (∏ j ∈ farIdx n k, (1 + ‖z j‖)) *
            ((∏ r ∈ nearLe n s, ‖z r‖) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹))) := by ring
      _ ≤ 2 ^ (n - k) * 2 ^ s := mul_le_mul hfar_two hcancel_near (by positivity) (by positivity)
      _ = 2 ^ (n - k + s) := (pow_add 2 (n - k) s).symm
  have hsep_s : 2 * (Δ / 4) ^ n ≤
      (∏ j ∈ farIdx n k, |ρ - ‖z j‖|) * (∏ r ∈ nearLe n s, |ρ - ‖z r‖|) :=
    le_trans hsep (prod_abs_sub_norm_le_farIdx_mul_nearLe hsk hρ0 hnear)
  have hsep_pos : 0 < 2 * (Δ / 4) ^ n := by positivity
  calc ‖contourNewtonCoeff z m k s ρ‖ *
        (∑ ν ∈ (secondFilterTerm z k s m).support, ‖(secondFilterTerm z k s m).coeff ν‖)
      ≤ ((1 / ρ) ^ (m + n) * (∏ r ∈ nearLe n s, ‖z r‖) /
          ((∏ j ∈ farIdx n k, |ρ - ‖z j‖|) * (∏ r ∈ nearLe n s, |ρ - ‖z r‖|))) *
          ((∏ j ∈ farIdx n k, (1 + ‖z j‖)) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹))) :=
        mul_le_mul hcoeff hterm (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (div_nonneg (by positivity) (lt_of_lt_of_le hsep_pos hsep_s).le)
    _ = (1 / ρ) ^ (m + n) * ((∏ r ∈ nearLe n s, ‖z r‖) *
          ((∏ j ∈ farIdx n k, (1 + ‖z j‖)) * (∏ r ∈ nearBelow n s, (1 + ‖z r‖⁻¹)))) /
          ((∏ j ∈ farIdx n k, |ρ - ‖z j‖|) * (∏ r ∈ nearLe n s, |ρ - ‖z r‖|)) := by ring
    _ ≤ (1 / ρ) ^ (m + n) * 2 ^ (n - k + s) / (2 * (Δ / 4) ^ n) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_bound (by positivity))
          hsep_pos hsep_s

private lemma sum_range_two_pow_le (k : ℕ) : ∑ s ∈ Finset.range k, (2 : ℝ) ^ s ≤ 2 ^ k := by
  have heq : ∑ s ∈ Finset.range k, (2 : ℝ) ^ s = 2 ^ k - 1 := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  linarith

/-- **Sharp `ℓ¹` Coefficient Norm Bound for `secondFilterPoly`**
(`\ref{thm:turan-coeff-norm-sum-le}`).
For `1 ≤ k ≤ n`, `0 < ρ < 1`, `0 < Δ`, near-cluster nodes in the annulus `ρ < ‖z i‖ ≤ 1`,
far-cluster nodes in the open disc `‖z j‖ < ρ`, and product separation
`2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - ‖z j‖|`, the `ℓ¹` coefficient norm of
`secondFilterPoly z m k ρ` is at most `(1 / 2) * (1 / ρ) ^ (m + n) * (8 / Δ) ^ n`. -/
theorem coeff_norm_sum_secondFilterPoly_le {n : ℕ} (z : Fin n → ℂ) (m k : ℕ) (ρ Δ : ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hΔ0 : 0 < Δ)
    (hnear : ∀ i : Fin n, (i : ℕ) < k → ρ < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hfar : ∀ j : Fin n, k ≤ (j : ℕ) → ‖z j‖ < ρ)
    (hsep : 2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - ‖z j‖|) :
    ∑ ν ∈ (secondFilterPoly z m k ρ).support, ‖(secondFilterPoly z m k ρ).coeff ν‖ ≤
      (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / Δ) ^ n := by
  change polyCoeffNormSum (secondFilterPoly z m k ρ) ≤ _
  rw [secondFilterPoly_def]
  have hsum_modes : polyCoeffNormSum (∑ s ∈ Finset.range k,
        Polynomial.C (contourNewtonCoeff z m k s ρ) * secondFilterTerm z k s m) ≤
      ∑ s ∈ Finset.range k, ((1 / ρ) ^ (m + n) * 2 ^ (n - k + s) / (2 * (Δ / 4) ^ n)) := by
    refine le_trans (polyCoeffNormSum_finset_sum_le _ _) (Finset.sum_le_sum fun s hs ↦ ?_)
    rw [polyCoeffNormSum_C_mul]
    have hsk : s < k := Nat.lt_of_le_of_lt
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hs)) (Nat.sub_lt hk1 Nat.zero_lt_one)
    exact norm_contourNewtonCoeff_mul_term_sum_le hsk hkn hρ0 hρ1 hΔ0 hnear hfar hsep
  have hgeom : ∑ s ∈ Finset.range k, (2 : ℝ) ^ (n - k + s) ≤ 2 ^ n := by
    rw [Finset.sum_congr rfl (fun s _ ↦ pow_add (2 : ℝ) (n - k) s), ← Finset.mul_sum]
    calc (2 : ℝ) ^ (n - k) * ∑ s ∈ Finset.range k, (2 : ℝ) ^ s
        ≤ 2 ^ (n - k) * 2 ^ k := mul_le_mul_of_nonneg_left (sum_range_two_pow_le k) (by positivity)
      _ = 2 ^ (n - k + k) := (pow_add 2 (n - k) k).symm
      _ = 2 ^ n := by rw [Nat.sub_add_cancel hkn]
  have hsum_rewrite :
      ∑ s ∈ Finset.range k, ((1 / ρ) ^ (m + n) * 2 ^ (n - k + s) / (2 * (Δ / 4) ^ n)) =
        ((1 / ρ) ^ (m + n) / (2 * (Δ / 4) ^ n)) *
          ∑ s ∈ Finset.range k, (2 : ℝ) ^ (n - k + s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have halg : ((1 / ρ) ^ (m + n) / (2 * (Δ / 4) ^ n)) * 2 ^ n =
      (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / Δ) ^ n := by
    have hpow_div : (2 : ℝ) ^ n / (Δ / 4) ^ n = (8 / Δ) ^ n := by
      rw [← div_pow]
      congr 1
      field_simp [hΔ0.ne']
      ring
    calc ((1 / ρ) ^ (m + n) / (2 * (Δ / 4) ^ n)) * 2 ^ n
        = (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * ((2 : ℝ) ^ n / (Δ / 4) ^ n) := by ring
      _ = (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / Δ) ^ n := by rw [hpow_div]
  calc polyCoeffNormSum (∑ s ∈ Finset.range k,
          Polynomial.C (contourNewtonCoeff z m k s ρ) * secondFilterTerm z k s m)
      ≤ ((1 / ρ) ^ (m + n) / (2 * (Δ / 4) ^ n)) *
          ∑ s ∈ Finset.range k, (2 : ℝ) ^ (n - k + s) := by rwa [hsum_rewrite] at hsum_modes
    _ ≤ ((1 / ρ) ^ (m + n) / (2 * (Δ / 4) ^ n)) * 2 ^ n :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (1 / 2 : ℝ) * (1 / ρ) ^ (m + n) * (8 / Δ) ^ n := halg

/-! ### 8. Concrete Closed-Form Witnesses and Cutoff Separation Sharpness -/

private lemma fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨val, hval⟩
  rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma farIdx_two_one : farIdx 2 1 = {1} := by decide

private lemma nearLe_succ_zero (d : ℕ) : nearLe (d + 1) 0 = {0} := by
  ext r
  simp only [mem_nearLe, Nat.le_zero, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]

private lemma contourNewtonCoeff_zero_of_far_one {d : ℕ} (z : Fin (d + 1) → ℂ) (m k : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hz0 : ρ < ‖z 0‖) (hfar1 : ∀ ζ : ℂ, farRecipDenom z k ζ = 1) :
    contourNewtonCoeff z m k 0 ρ = (z 0)⁻¹ ^ (m + (d + 1)) := by
  rw [contourNewtonCoeff_def]
  have hcongr : EqOn
      (fun ζ : ℂ ↦
        ζ ^ (m + (d + 1)) / (farRecipDenom z k ζ * ∏ r ∈ nearLe (d + 1) 0, (ζ - (z r)⁻¹)))
      (fun ζ : ℂ ↦ ζ ^ (m + (d + 1)) / (ζ - (z 0)⁻¹)) (Metric.sphere (0 : ℂ) ρ⁻¹) := by
    intro ζ _
    dsimp only
    rw [hfar1 ζ, nearLe_succ_zero d, Finset.prod_singleton, one_mul]
  rw [circleIntegral.integral_congr (inv_nonneg.mpr hρ0.le) hcongr]
  exact two_pi_I_inv_mul_circleIntegral_div_sub
    (f := fun ζ : ℂ ↦ ζ ^ (m + (d + 1))) (differentiableOn_id.pow _) (inv_near_mem_ball hρ0 hz0)

/-- Closed-form calculation of `secondFilterPoly z m 1 ρ` for a single near-cluster node
`z : Fin 1 → ℂ` (`n = 1, k = 1`), attaining the lower support bound `m + 1`
(`\ref{ex:turan-concrete-filter-witnesses}`). -/
theorem secondFilterPoly_fin_one_eq (z : Fin 1 → ℂ) (m : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hz0 : ρ < ‖z 0‖) :
    secondFilterPoly z m 1 ρ = Polynomial.C ((z 0)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) := by
  rw [secondFilterPoly_def, Finset.range_one, Finset.sum_singleton,
    contourNewtonCoeff_zero_of_far_one z m 1 hρ0 hz0 (farRecipDenom_of_le z le_rfl)]
  rw [secondFilterTerm_def, Nat.sub_zero, farIdx_eq_empty_of_le le_rfl, nearBelow_zero,
    Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]

/-- Specialization of `secondFilterPoly_fin_one_eq` to the unit node `z = ![1]` and `ρ ∈ (0, 1)`,
yielding the pure monomial `X ^ (m + 1)` (`\ref{ex:turan-concrete-filter-witnesses}`). -/
theorem secondFilterPoly_fin_one_unit (m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    secondFilterPoly ![(1 : ℂ)] m 1 ρ = Polynomial.X ^ (m + 1) := by
  have hz0 : ρ < ‖(![(1 : ℂ)] : Fin 1 → ℂ) 0‖ := by
    simpa only [Matrix.cons_val_zero, norm_one] using hρ1
  rw [secondFilterPoly_fin_one_eq ![(1 : ℂ)] m hρ0 hz0, Matrix.cons_val_zero, inv_one, one_pow,
    map_one, one_mul]

/-- Closed-form calculation for `n = 2, k = 1` at `z = ![1, 0]` (`0 < ρ < 1`), showing that a zero
far-cluster node is handled cleanly and produces the sharp top-degree monomial `X ^ (m + 2)`
(`\ref{ex:turan-concrete-filter-witnesses}`). -/
theorem secondFilterPoly_pair_one_zero (m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    secondFilterPoly ![(1 : ℂ), 0] m 1 ρ = Polynomial.X ^ (m + 2) := by
  let z : Fin 2 → ℂ := ![(1 : ℂ), 0]
  have hfar_denom : ∀ ζ : ℂ, farRecipDenom z 1 ζ = 1 := fun ζ ↦ by
    rw [farRecipDenom_def, farIdx_two_one, Finset.prod_singleton]
    simp only [z, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, sub_zero]
  have hz0 : ρ < ‖z 0‖ := by simpa only [z, Matrix.cons_val_zero, norm_one] using hρ1
  have hcoeff : contourNewtonCoeff z m 1 0 ρ = 1 := by
    rw [contourNewtonCoeff_zero_of_far_one z m 1 hρ0 hz0 hfar_denom]
    simp only [z, Matrix.cons_val_zero, inv_one, one_pow]
  have hterm : secondFilterTerm z 1 0 m = Polynomial.X ^ (m + 2) := by
    rw [secondFilterTerm_def, Nat.sub_zero, farIdx_two_one, nearBelow_zero, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
    simp only [z, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, sub_zero, ← pow_succ]
  change secondFilterPoly z m 1 ρ = Polynomial.X ^ (m + 2)
  rw [secondFilterPoly_def, Finset.range_one, Finset.sum_singleton, hterm, hcoeff, map_one, one_mul]

/-- Non-vacuity witness instantiating all hypotheses of `coeff_norm_sum_secondFilterPoly_le` at
`n = 2, k = 1, z = ![1, 0], ρ = 1 / 2, Δ = 1` (`\ref{ex:turan-concrete-filter-witnesses}`). -/
theorem coeff_norm_sum_pair_one_zero_witness (m : ℕ) :
    (secondFilterPoly ![(1 : ℂ), 0] m 1 (1 / 2)).eval 1 = 1 ∧
      (secondFilterPoly ![(1 : ℂ), 0] m 1 (1 / 2)).eval 0 = 0 ∧
      ∑ ν ∈ (secondFilterPoly ![(1 : ℂ), 0] m 1 (1 / 2)).support,
          ‖(secondFilterPoly ![(1 : ℂ), 0] m 1 (1 / 2)).coeff ν‖ ≤
        (1 / 2 : ℝ) * (1 / (1 / 2 : ℝ)) ^ (m + 2) * (8 / (1 : ℝ)) ^ 2 := by
  let z : Fin 2 → ℂ := ![(1 : ℂ), 0]
  have hnear : ∀ i : Fin 2, (i : ℕ) < 1 → (1 / 2 : ℝ) < ‖z i‖ ∧ ‖z i‖ ≤ 1 := by
    intro i hi
    rcases fin_two_eq_zero_or_one i with rfl | rfl
    · simp only [z, Matrix.cons_val_zero, norm_one, le_refl, and_true]
      norm_num
    · exact absurd hi (Nat.lt_irrefl 1)
  have hfar : ∀ j : Fin 2, 1 ≤ (j : ℕ) → ‖z j‖ < (1 / 2 : ℝ) := by
    intro j hj
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · exact absurd hj (Nat.not_le_of_lt Nat.zero_lt_one)
    · simp only [z, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero]
      norm_num
  have hsep : 2 * ((1 : ℝ) / 4) ^ 2 ≤ ∏ j : Fin 2, |(1 / 2 : ℝ) - ‖z j‖| := by
    rw [Fin.prod_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one,
      norm_zero]
    norm_num
  refine ⟨?_, ?_, coeff_norm_sum_secondFilterPoly_le z m 1 (1 / 2) 1 le_rfl (by decide)
    (by norm_num) (by norm_num) zero_lt_one hnear hfar hsep⟩
  · simpa only [z, Matrix.cons_val_zero] using eval_secondFilterPoly_lt z m 1 (1 / 2) le_rfl
      (by decide) (by norm_num) (fun i hi ↦ (hnear i hi).1) hfar (i := 0) Nat.zero_lt_one
  · simpa only [z, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      eval_secondFilterPoly_ge z m 1 (1 / 2) (j := 1) le_rfl

/-- Closed-form calculation for repeated near-cluster nodes `z = ![1, 1]` (`n = 2, k = 2, m = 0`,
`0 < ρ < 1`), showing Hermite osculatory interpolation `2 X - X ^ 2` without distinctness
assumptions (`\ref{ex:turan-concrete-filter-witnesses}`). -/
theorem secondFilterPoly_pair_one_one_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    secondFilterPoly ![(1 : ℂ), 1] 0 2 ρ = Polynomial.C 2 * Polynomial.X - Polynomial.X ^ 2 := by
  let z : Fin 2 → ℂ := ![(1 : ℂ), 1]
  have hz_eq : ∀ r : Fin 2, z r = 1 := fun r ↦ by
    rcases fin_two_eq_zero_or_one r with rfl | rfl
    · rfl
    · rfl
  have hnearBelow21 : nearBelow 2 1 = {0} := by
    change nearBelow 2 (0 + 1) = {0}
    rw [nearBelow_succ_eq_nearLe, nearLe_succ_zero 1]
  have hnearLe21 : nearLe 2 1 = Finset.univ := by
    ext r
    simp only [mem_nearLe, Finset.mem_univ, iff_true]
    omega
  have hz0 : ρ < ‖(1 : ℂ)‖ := by simpa only [norm_one] using hρ1
  have hw_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ⁻¹ := by
    simpa only [inv_one] using inv_near_mem_ball hρ0 hz0
  have h1_not_sphere : (1 : ℂ) ∉ Metric.sphere (0 : ℂ) |ρ⁻¹| := by
    rw [abs_of_pos (inv_pos.mpr hρ0), mem_sphere_zero_iff_norm, norm_one]
    exact ((one_lt_inv₀ hρ0).mpr hρ1).ne
  have hterm0 : secondFilterTerm z 2 0 0 = Polynomial.X ^ 2 := by
    rw [secondFilterTerm_def, farIdx_eq_empty_of_le le_rfl, nearBelow_zero,
      Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
  have hterm1 : secondFilterTerm z 2 1 0 = Polynomial.X * (1 - Polynomial.X) := by
    rw [secondFilterTerm_def, farIdx_eq_empty_of_le le_rfl, hnearBelow21,
      Finset.prod_empty, Finset.prod_singleton, hz_eq 0, inv_one, map_one, one_mul, mul_one]
    exact congrArg (· * (1 - Polynomial.X)) (pow_one Polynomial.X)
  have hcoeff0 : contourNewtonCoeff z 0 2 0 ρ = 1 := by
    rw [contourNewtonCoeff_zero_of_far_one z 0 2 hρ0 (by simpa only [hz_eq 0] using hz0)
      (farRecipDenom_of_le z le_rfl), hz_eq 0, inv_one, one_pow]
  have hcoeff1 : contourNewtonCoeff z 0 2 1 ρ = 2 := by
    rw [contourNewtonCoeff_def]
    let f1 : ℂ → ℂ := fun ζ ↦ (ζ - 1) ^ (0 : ℤ)
    let f2 : ℂ → ℂ := fun ζ ↦ (2 : ℂ) * (ζ - 1)⁻¹
    let f3 : ℂ → ℂ := fun ζ ↦ (ζ - 1) ^ (-2 : ℤ)
    have hcongr : EqOn
        (fun ζ : ℂ ↦ ζ ^ (0 + 2) / (farRecipDenom z 2 ζ * ∏ r ∈ nearLe 2 1, (ζ - (z r)⁻¹)))
        (fun ζ : ℂ ↦ (f1 + f2) ζ + f3 ζ) (Metric.sphere (0 : ℂ) ρ⁻¹) := by
      intro ζ hζ
      dsimp only [Pi.add_apply, f1, f2, f3]
      have hne : ζ - 1 ≠ 0 := by
        simpa only [inv_one] using sub_inv_near_ne_zero_on_sphere hρ0 hz0 hζ
      rw [farRecipDenom_of_le z le_rfl, hnearLe21, Fin.prod_univ_two, hz_eq 0, hz_eq 1, inv_one,
        one_mul, zero_add, zpow_zero, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg,
        zpow_natCast, sq]
      field_simp [hne]
      ring
    have hf1_int : CircleIntegrable f1 0 ρ⁻¹ :=
      circleIntegrable_sub_zpow_iff.mpr (Or.inr (Or.inl le_rfl))
    have hf2_int : CircleIntegrable f2 0 ρ⁻¹ :=
      (circleIntegrable_sub_inv_iff.mpr (Or.inr h1_not_sphere)).const_smul (a := (2 : ℂ))
    have hf3_int : CircleIntegrable f3 0 ρ⁻¹ :=
      circleIntegrable_sub_zpow_iff.mpr (Or.inr (Or.inr h1_not_sphere))
    have h12 : (∮ ζ in C(0, ρ⁻¹), (f1 + f2) ζ) =
        (∮ ζ in C(0, ρ⁻¹), f1 ζ) + ∮ ζ in C(0, ρ⁻¹), f2 ζ :=
      circleIntegral.integral_add hf1_int hf2_int
    rw [circleIntegral.integral_congr (inv_nonneg.mpr hρ0.le) hcongr,
      circleIntegral.integral_add (hf1_int.add hf2_int) hf3_int, h12,
      circleIntegral.integral_sub_zpow_of_ne (by decide : (0 : ℤ) ≠ -1) 0 1 ρ⁻¹,
      circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) 0 1 ρ⁻¹]
    dsimp only [f2]
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hw_ball,
      zero_add, add_zero]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  change secondFilterPoly z 0 2 ρ = Polynomial.C 2 * Polynomial.X - Polynomial.X ^ 2
  rw [secondFilterPoly_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    hterm0, hterm1, hcoeff0, hcoeff1, map_one, one_mul, map_ofNat]
  ring

/-- **Algebraic Cutoff Separation Obstruction** (`\ref{prop:turan-cutoff-separation-sharpness}`).
No polynomial `P : Polynomial ℂ` can simultaneously evaluate to `1` at `w₁` and `0` at `w₂`
when `w₁ = w₂`. -/
theorem not_exists_poly_eval_one_and_zero_of_eq {w₁ w₂ : ℂ} (heq : w₁ = w₂) :
    ¬ ∃ P : Polynomial ℂ, P.eval w₁ = 1 ∧ P.eval w₂ = 0 := by
  rintro ⟨P, h1, h0⟩
  exact zero_ne_one (h0 ▸ heq ▸ h1)

/-- **Filter Collapse Under Cross-Cutoff Node Collision**
(`\ref{prop:turan-cutoff-separation-sharpness}`).
If `(i : ℕ) < k`, `k ≤ (j : ℕ)`, and `z i = z j`, then `i ≠ j` yet `secondFilterPoly z m k ρ`
evaluates to `0` rather than `1` at `z i`. -/
theorem eval_secondFilterPoly_eq_zero_of_eq_across_cutoff {n : ℕ} (z : Fin n → ℂ) (m k : ℕ)
    (ρ : ℝ) {i j : Fin n} (hi : (i : ℕ) < k) (hj : k ≤ (j : ℕ)) (hij : z i = z j) :
    i ≠ j ∧ (secondFilterPoly z m k ρ).eval (z i) = 0 ∧
      (secondFilterPoly z m k ρ).eval (z i) ≠ 1 := by
  have hne_idx : i ≠ j := fun h ↦ absurd (h ▸ hi) (not_lt_of_ge hj)
  have heval : (secondFilterPoly z m k ρ).eval (z i) = 0 :=
    hij ▸ eval_secondFilterPoly_ge z m k ρ hj
  exact ⟨hne_idx, heval, heval.symm ▸ zero_ne_one⟩

/-- **Contour Degeneration on the Cutoff Circle** (`\ref{prop:turan-cutoff-separation-sharpness}`).
When `n = 1, k = 1, m = 0, ρ = 1` and `z = ![1]` lies on `‖z 0‖ = ρ`, the contour integrand has a
non-integrable pole on `C(0, 1)`, causing `secondFilterPoly` to collapse to `0`. -/
theorem secondFilterPoly_on_cutoff_circle_eq_zero :
    secondFilterPoly ![(1 : ℂ)] 0 1 1 = 0 ∧ (secondFilterPoly ![(1 : ℂ)] 0 1 1).eval 1 = 0 := by
  let z : Fin 1 → ℂ := ![(1 : ℂ)]
  let g : ℂ → ℂ :=
    fun ζ ↦ ζ ^ (0 + 1) / (farRecipDenom z 1 ζ * ∏ r ∈ nearLe 1 0, (ζ - (z r)⁻¹))
  have hnl10 : nearLe 1 0 = {0} := nearLe_succ_zero 0
  have hz0_inv : (z 0)⁻¹ = 1 := by simp only [z, Matrix.cons_val_zero, inv_one]
  have hnot_int : ¬ CircleIntegrable g 0 (1 : ℝ)⁻¹ := by
    rw [inv_one]
    intro hg
    have hsub : CircleIntegrable (fun ζ : ℂ ↦ g ζ - 1) 0 1 :=
      hg.sub (circleIntegrable_const (1 : ℂ) 0 1)
    have hcnt : (circleMap 0 1 ⁻¹' {(1 : ℂ)}).Countable :=
      (Set.countable_singleton (1 : ℂ)).preimage_circleMap 0 one_ne_zero
    have hae :
        (fun θ : ℝ ↦ g (circleMap 0 1 θ) - 1) =ᶠ[ae (volume.restrict (Set.uIoc 0 (2 * Real.pi)))]
          (fun θ : ℝ ↦ (circleMap 0 1 θ - 1)⁻¹) := by
      refine (hcnt.ae_notMem _).mono fun θ hθ ↦ ?_
      have hne : circleMap 0 1 θ - 1 ≠ 0 := sub_ne_zero.mpr hθ
      dsimp only [g]
      rw [farRecipDenom_of_le z le_rfl, hnl10, Finset.prod_singleton, one_mul, hz0_inv,
        zero_add, pow_one]
      field_simp [hne]
      ring
    have hinv : CircleIntegrable (fun ζ : ℂ ↦ (ζ - 1)⁻¹) 0 1 := by
      rw [circleIntegrable_def] at hsub ⊢
      exact hsub.congr_ae hae
    rcases circleIntegrable_sub_inv_iff.mp hinv with h10 | hnot_mem
    · exact one_ne_zero h10
    · apply hnot_mem
      rw [abs_one, mem_sphere_zero_iff_norm, norm_one]
  have hcoeff0 : contourNewtonCoeff z 0 1 0 1 = 0 := by
    rw [contourNewtonCoeff_def, circleIntegral.integral_undef hnot_int, mul_zero]
  have hpoly0 : secondFilterPoly z 0 1 1 = 0 := by
    rw [secondFilterPoly_def, Finset.range_one, Finset.sum_singleton, hcoeff0, map_zero, zero_mul]
  refine ⟨hpoly0, ?_⟩
  change (secondFilterPoly z 0 1 1).eval 1 = 0
  rw [hpoly0, Polynomial.eval_zero]

end TuranSecond
