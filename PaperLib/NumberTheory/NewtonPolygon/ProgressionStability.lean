/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Analysis.Convex.Sequence.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arithmetic-Progression Slope Stability and Agreement Radii for Newton Polygons

For a sequence of Newton slope multisets $S_n$ indexed by levels $n \ge 1$ and a base integer
$p \ge 2$, strong arithmetic-progression slope stability requires the existence of a starting
level $n_0 \ge 1$ such that for all $n \ge n_0$,
$$
  S_n = \left(\bigsqcup_{j = 0}^{p^{n - n_0} - 1}
    \frac{j + (\{0\} \sqcup S_{n_0})}{p^{n - n_0}}\right) \setminus \{0\},
$$
where all unions preserve multiplicity and the final operation removes one occurrence of $0$.
Restricting the adjacent-level transition to the open interval $(0, b / p)$ for $1 \le b \le p$
defines eventual stability of the first $b$ slope blocks:
$$
  S_{n + 1} \cap (0, b / p) = \bigsqcup_{j = 0}^{b - 1} \frac{j + S_n}{p}
    \sqcup \left\{\frac{1}{p}, \dots, \frac{b - 1}{p}\right\}.
$$

This module develops the general multiset theory of arithmetic-progression slope operators,
block propagation, reflection symmetry $S = 1 - S$, quantitative left-interval propagation,
continuous piecewise-linear interpolation of discrete height sequences $N : \mathbb{N} \to
\mathbb{R} \cup \{\infty\}$, initial agreement radii in $[0, \infty]$, and quadratic Hodge and
contact-chord bounds.

## Main definitions

* `NewtonPolygon.slopeScale`, `NewtonPolygon.slopeShiftDiv`, `NewtonPolygon.slopeReflect`,
  `NewtonPolygon.slopeOpenInterval`, `NewtonPolygon.slopeGrid`: multiset scaling, affine block
  shifts, reflection about $1/2$, open-interval restriction, and interior $p$-adic grid slopes.
* `NewtonPolygon.slopeBlockSum`: the $b$-block adjacent progression multiset.
* `NewtonPolygon.slopeProgression`: the $k$-step progression operator from level $n_0$ to
  $n_0 + k$.
* `NewtonPolygon.IsProgressionSlopeStable`, `NewtonPolygon.IsAdjacentSlopeStable`,
  `NewtonPolygon.IsFirstBlockStable`, `NewtonPolygon.maxStableBlocks`: full and partial block
  slope-stability predicates and maximal stable block count.
* `NewtonPolygon.piecewiseLinearEval`, `NewtonPolygon.agreementRadius`: continuous
  piecewise-linear extension on $[0, \infty)$ and initial agreement radius in `ℝ≥0∞`.
* `NewtonPolygon.hodgeOrdinate`, `NewtonPolygon.contactChordOrdinate`: quadratic Hodge ordinate
  and linear contact-chord ordinate between consecutive residue contacts modulo $d$.

## Main results

* `NewtonPolygon.isProgressionSlopeStable_iff_isAdjacentSlopeStable`: equivalence of multi-step
  progression slope stability and adjacent-level $p$-block stability with the same starting level.
* `NewtonPolygon.eventually_break_mul_of_isProgressionSlopeStable`: progression slope stability
  forces eventual geometric growth $s_{n + 1} = p s_n$ of the conductor sequence $s_n = |S_n| + 1$.
* `NewtonPolygon.isFirstBlockStable_self_iff_isProgressionSlopeStable`: for $(0, 1)$-supported
  slope multisets, stability of the first $p$ blocks is equivalent to full slope stability.
* `NewtonPolygon.isProgressionSlopeStable_of_half_blocks`: under $(0, 1)$-support, reflection
  symmetry $S_n = 1 - S_n$, and cardinality growth $|S_{n + 1}| + 1 = p (|S_n| + 1)$, stability
  of the first $\lceil p / 2 \rceil$ blocks suffices for full slope stability.
* `NewtonPolygon.exists_growing_left_interval_of_loss` and
  `NewtonPolygon.eventually_fixed_left_interval_of_growing`: quantitative bounded-loss partial
  stability implies growing left-interval stability and eventual stability on every fixed
  open interval $(0, c/p)$ with $0 < c < 1$.
* `NewtonPolygon.agreementRadius_eq_top_iff` and `NewtonPolygon.natCast_le_agreementRadius_iff`:
  characterizations of infinite and integer initial agreement radii.
* `NewtonPolygon.contactChordOrdinate_sub_hodgeOrdinate_le` and
  `NewtonPolygon.contactChordOrdinate_sub_hodgeOrdinate_le_floor`: sharp real and integer bounds
  for the vertical excess of a contact chord over the quadratic Hodge ordinate.

## References

* C. Davis, D. Wan, and L. Xiao, *Newton slopes for Artin–Schreier–Witt towers*, Math. Ann. 364
  (2016), 1451–1468.
* M. Kosters and H. J. Zhu, *On slopes of $L$-functions of $\mathbb{Z}_p$-covers over the
  projective line*, J. Number Theory 187 (2018), 430–452, §8.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace NewtonPolygon

section FieldMultisetOperators

variable {K : Type*} [Field K]

/-- Scale every element of a slope multiset `M` by `c`, retaining multiplicities. -/
def slopeScale (c : K) (M : Multiset K) : Multiset K :=
  M.map (c * ·)

/-- Unfolding equation for `NewtonPolygon.slopeScale`. -/
theorem slopeScale_def (c : K) (M : Multiset K) :
    slopeScale c M = M.map (c * ·) := rfl

@[simp]
theorem card_slopeScale (c : K) (M : Multiset K) :
    (slopeScale c M).card = M.card :=
  Multiset.card_map _ _

/-- Affine block shift `(j + M) / p` mapping each slope `α ∈ M` to `(j + α) / p`. -/
def slopeShiftDiv (p j : ℕ) (M : Multiset K) : Multiset K :=
  M.map (fun α ↦ ((j : K) + α) / (p : K))

/-- Unfolding equation for `NewtonPolygon.slopeShiftDiv`. -/
theorem slopeShiftDiv_def (p j : ℕ) (M : Multiset K) :
    slopeShiftDiv p j M = M.map (fun α ↦ ((j : K) + α) / (p : K)) := rfl

@[simp]
theorem card_slopeShiftDiv (p j : ℕ) (M : Multiset K) :
    (slopeShiftDiv p j M).card = M.card :=
  Multiset.card_map _ _

@[simp]
theorem slopeShiftDiv_zero_left (p : ℕ) (M : Multiset K) :
    slopeShiftDiv p 0 M = slopeScale (p : K)⁻¹ M := by
  simp only [slopeShiftDiv, slopeScale, Nat.cast_zero, zero_add, div_eq_inv_mul]

/-- Reflection `1 - M` of a slope multiset about `1 / 2`. -/
def slopeReflect (M : Multiset K) : Multiset K :=
  M.map (fun α ↦ 1 - α)

/-- Unfolding equation for `NewtonPolygon.slopeReflect`. -/
theorem slopeReflect_def (M : Multiset K) :
    slopeReflect M = M.map (fun α ↦ 1 - α) := rfl

@[simp]
theorem slopeReflect_involutive (M : Multiset K) :
    slopeReflect (slopeReflect M) = M := by
  simp only [slopeReflect, Multiset.map_map, Function.comp_def, sub_sub_cancel, Multiset.map_id']

@[simp]
theorem card_slopeReflect (M : Multiset K) :
    (slopeReflect M).card = M.card :=
  Multiset.card_map _ _

/-- Interior grid multiset `{1/p, 2/p, ..., (b - 1)/p}` of multiplicity one at each point. -/
def slopeGrid (p b : ℕ) : Multiset K :=
  (Finset.Ico 1 b).val.map (fun j : ℕ ↦ (j : K) / (p : K))

/-- Unfolding equation for `NewtonPolygon.slopeGrid`. -/
theorem slopeGrid_def (p b : ℕ) :
    slopeGrid p b = (Finset.Ico 1 b).val.map (fun j : ℕ ↦ (j : K) / (p : K)) := rfl

@[simp]
theorem slopeGrid_one (p : ℕ) : (slopeGrid p 1 : Multiset K) = 0 := by
  simp [slopeGrid]

@[simp]
theorem card_slopeGrid (p b : ℕ) : (slopeGrid p b : Multiset K).card = b - 1 := by
  simp [slopeGrid]

/-- Adjacent-level $b$-block progression multiset
`⨆_{j < b} (j + M) / p + {1/p, ..., (b - 1)/p}`. -/
def slopeBlockSum (p b : ℕ) (M : Multiset K) : Multiset K :=
  (∑ j ∈ Finset.range b, slopeShiftDiv p j M) + slopeGrid p b

/-- Unfolding equation for `NewtonPolygon.slopeBlockSum`. -/
theorem slopeBlockSum_def (p b : ℕ) (M : Multiset K) :
    slopeBlockSum p b M = (∑ j ∈ Finset.range b, slopeShiftDiv p j M) + slopeGrid p b := rfl

@[simp]
theorem slopeBlockSum_one (p : ℕ) (M : Multiset K) :
    slopeBlockSum p 1 M = slopeScale (p : K)⁻¹ M := by
  simp [slopeBlockSum]

@[simp]
theorem card_slopeBlockSum (p b : ℕ) (M : Multiset K) :
    (slopeBlockSum p b M).card = b * M.card + (b - 1) := by
  simp [slopeBlockSum, Multiset.card_sum]

/-- Adjacent-level `p`-block slope stability: for some `n₀ ≥ 1` and all `n ≥ n₀`,
`S (n + 1) = slopeBlockSum p p (S n)`. -/
def IsAdjacentSlopeStable (p : ℕ) (S : ℕ → Multiset K) : Prop :=
  ∃ n₀ ≥ 1, ∀ n ≥ n₀, S (n + 1) = slopeBlockSum p p (S n)

/-- Unfolding equivalence for `NewtonPolygon.IsAdjacentSlopeStable`. -/
theorem isAdjacentSlopeStable_iff (p : ℕ) (S : ℕ → Multiset K) :
    IsAdjacentSlopeStable p S ↔
      ∃ n₀ ≥ 1, ∀ n ≥ n₀, S (n + 1) = slopeBlockSum p p (S n) := Iff.rfl

end FieldMultisetOperators

section LinearOrderInterval

variable {K : Type*} [LinearOrder K]

/-- Restriction `M ∩ (a, b)` of a slope multiset `M` to the open interval `(a, b)`,
preserving multiplicities. -/
def slopeOpenInterval (a b : K) (M : Multiset K) : Multiset K :=
  M.filter (fun α ↦ a < α ∧ α < b)

/-- Unfolding equation for `NewtonPolygon.slopeOpenInterval`. -/
theorem slopeOpenInterval_def (a b : K) (M : Multiset K) :
    slopeOpenInterval a b M = M.filter (fun α ↦ a < α ∧ α < b) := rfl

@[simp]
theorem count_slopeOpenInterval (a b : K) (M : Multiset K) (x : K) :
    (slopeOpenInterval a b M).count x = if a < x ∧ x < b then M.count x else 0 := by
  rw [slopeOpenInterval, Multiset.count_filter]

theorem mem_slopeOpenInterval {a b : K} {M : Multiset K} {x : K} :
    x ∈ slopeOpenInterval a b M ↔ x ∈ M ∧ a < x ∧ x < b := by
  simp [slopeOpenInterval]

theorem slopeOpenInterval_restrict_of_le {a b₁ b₂ : K} (hb : b₁ ≤ b₂) (M : Multiset K) :
    slopeOpenInterval a b₁ (slopeOpenInterval a b₂ M) = slopeOpenInterval a b₁ M := by
  simp only [slopeOpenInterval, Multiset.filter_filter]
  congr 1
  ext x
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, lt_of_lt_of_le h.2 hb⟩⟩

end LinearOrderInterval

section PureMultisetHelpers

private lemma multiset_map_finset_val_eq_sum {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ x ∈ s, ({f x} : Multiset β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha, ← ih,
      Multiset.singleton_add]

private lemma multiset_map_finset_sum {α β γ : Type*} (s : Finset α) (g : α → Multiset β)
    (f : β → γ) :
    (∑ x ∈ s, g x).map f = ∑ x ∈ s, (g x).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

end PureMultisetHelpers

section ConsZeroBlockHelper

variable {K : Type*} [Field K]

private lemma cons_zero_slopeBlockSum {p b : ℕ} (hb : 1 ≤ b) (M : Multiset K) :
    0 ::ₘ slopeBlockSum p b M =
      ∑ j ∈ Finset.range b, slopeShiftDiv p j (0 ::ₘ M) := by
  have hrange : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hgrid : (0 : K) ::ₘ slopeGrid p b =
      (Finset.range b).val.map (fun j : ℕ ↦ (j : K) / (p : K)) := by
    rw [hrange, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Nat.cast_zero,
      zero_div, slopeGrid]
  have hsum_single :
      (Finset.range b).val.map (fun j : ℕ ↦ (j : K) / (p : K)) =
        ∑ j ∈ Finset.range b, ({(j : K) / (p : K)} : Multiset K) :=
    multiset_map_finset_val_eq_sum (Finset.range b) _
  calc
    0 ::ₘ slopeBlockSum p b M
        = (0 ::ₘ slopeGrid p b) + ∑ j ∈ Finset.range b, slopeShiftDiv p j M := by
          rw [slopeBlockSum, add_comm, Multiset.cons_add]
    _ = (∑ j ∈ Finset.range b, ({(j : K) / (p : K)} : Multiset K)) +
          ∑ j ∈ Finset.range b, slopeShiftDiv p j M := by
          rw [hgrid, hsum_single]
    _ = ∑ j ∈ Finset.range b,
          (({(j : K) / (p : K)} : Multiset K) + slopeShiftDiv p j M) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range b, slopeShiftDiv p j (0 ::ₘ M) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [slopeShiftDiv, Multiset.singleton_add]

end ConsZeroBlockHelper

section FieldLinearOrderDefs

variable {K : Type*} [Field K] [LinearOrder K]

/-- Multi-step arithmetic-progression operator taking a slope multiset `M` across `k` levels of
a `ℤ_p`-tower: `(⨆_{j < p^k} (j + ({0} + M)) / p^k).erase 0`. -/
def slopeProgression (p k : ℕ) (M : Multiset K) : Multiset K :=
  (∑ j ∈ Finset.range (p ^ k), slopeShiftDiv (p ^ k) j (0 ::ₘ M)).erase 0

/-- Unfolding equation for `NewtonPolygon.slopeProgression`. -/
theorem slopeProgression_def (p k : ℕ) (M : Multiset K) :
    slopeProgression p k M =
      (∑ j ∈ Finset.range (p ^ k), slopeShiftDiv (p ^ k) j (0 ::ₘ M)).erase 0 := rfl

/-- Adjoining `0` to `slopeProgression p k M` recovers the unpunctured `p^k`-block sum. -/
theorem cons_zero_slopeProgression {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (M : Multiset K) :
    0 ::ₘ slopeProgression p k M =
      ∑ j ∈ Finset.range (p ^ k), slopeShiftDiv (p ^ k) j (0 ::ₘ M) := by
  rw [slopeProgression]
  apply Multiset.cons_erase
  have h0 : 0 ∈ Finset.range (p ^ k) := Finset.mem_range.mpr (Nat.pow_pos (by omega))
  rw [Multiset.mem_sum]
  refine ⟨0, h0, ?_⟩
  simp [slopeShiftDiv]

@[simp]
theorem slopeProgression_zero {p : ℕ} (hp : 1 ≤ p) (M : Multiset K) :
    slopeProgression p 0 M = M := by
  apply (Multiset.cons_inj_right 0).mp
  rw [cons_zero_slopeProgression hp 0 M]
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, slopeShiftDiv, Nat.cast_zero,
    Nat.cast_one, zero_add, div_one, Multiset.map_id']

/-- One step of `slopeProgression` equals the `p`-block adjacent progression `slopeBlockSum p p`. -/
theorem slopeProgression_one {p : ℕ} (hp : 1 ≤ p) (M : Multiset K) :
    slopeProgression p 1 M = slopeBlockSum p p M := by
  apply (Multiset.cons_inj_right 0).mp
  rw [cons_zero_slopeProgression hp 1 M, pow_one, cons_zero_slopeBlockSum hp M]

/-- Cardinality evolution under `k` steps of `slopeProgression`:
`|slopeProgression p k M| + 1 = p^k * (|M| + 1)`. -/
theorem card_slopeProgression_add_one {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (M : Multiset K) :
    (slopeProgression p k M).card + 1 = p ^ k * (M.card + 1) := by
  have h := congrArg Multiset.card (cons_zero_slopeProgression hp k M)
  simpa [Multiset.card_sum] using h

/-- Every slope in `M` lies strictly inside the open unit interval `(0, 1)`. -/
def IsUnitIntervalSupported (M : Multiset K) : Prop :=
  ∀ α ∈ M, 0 < α ∧ α < 1

/-- Unfolding equivalence for `NewtonPolygon.IsUnitIntervalSupported`. -/
@[simp]
theorem isUnitIntervalSupported_iff {M : Multiset K} :
    IsUnitIntervalSupported M ↔ ∀ α ∈ M, 0 < α ∧ α < 1 := Iff.rfl

/-- Strong arithmetic-progression slope stability of a slope-multiset sequence `S`:
for some `n₀ ≥ 1` and all `n ≥ n₀`, `S n = slopeProgression p (n - n₀) (S n₀)`. -/
def IsProgressionSlopeStable (p : ℕ) (S : ℕ → Multiset K) : Prop :=
  ∃ n₀ ≥ 1, ∀ n ≥ n₀, S n = slopeProgression p (n - n₀) (S n₀)

/-- Unfolding equivalence for `NewtonPolygon.IsProgressionSlopeStable`. -/
theorem isProgressionSlopeStable_iff (p : ℕ) (S : ℕ → Multiset K) :
    IsProgressionSlopeStable p S ↔
      ∃ n₀ ≥ 1, ∀ n ≥ n₀, S n = slopeProgression p (n - n₀) (S n₀) := Iff.rfl

/-- Eventual stability of the first `b` slope blocks: for some `n₀ ≥ 1` and all `n ≥ n₀`,
`S (n + 1) ∩ (0, b / p) = slopeBlockSum p b (S n)`. -/
def IsFirstBlockStable (p b : ℕ) (S : ℕ → Multiset K) : Prop :=
  ∃ n₀ ≥ 1, ∀ n ≥ n₀,
    slopeOpenInterval 0 ((b : K) / (p : K)) (S (n + 1)) = slopeBlockSum p b (S n)

/-- Unfolding equivalence for `NewtonPolygon.IsFirstBlockStable`. -/
theorem isFirstBlockStable_iff (p b : ℕ) (S : ℕ → Multiset K) :
    IsFirstBlockStable p b S ↔
      ∃ n₀ ≥ 1, ∀ n ≥ n₀,
        slopeOpenInterval 0 ((b : K) / (p : K)) (S (n + 1)) = slopeBlockSum p b (S n) := Iff.rfl

/-- Largest `b ∈ {0, 1, ..., p}` for which the first `b` blocks of `S` are eventually stable,
with `0` meaning even the first block fails to stabilize. -/
noncomputable def maxStableBlocks (p : ℕ) (S : ℕ → Multiset K) : ℕ := by
  classical
  exact ((Finset.Icc 1 p).filter (fun b ↦ IsFirstBlockStable p b S)).sup id

/-- Unfolding equation for `NewtonPolygon.maxStableBlocks`. -/
theorem maxStableBlocks_def (p : ℕ) (S : ℕ → Multiset K) :
    maxStableBlocks p S =
      (@Finset.filter ℕ (fun b ↦ IsFirstBlockStable p b S)
        (Classical.decPred _) (Finset.Icc 1 p)).sup id := rfl

theorem maxStableBlocks_le (p : ℕ) (S : ℕ → Multiset K) :
    maxStableBlocks p S ≤ p := by
  classical
  rw [maxStableBlocks]
  refine Finset.sup_le fun b hb ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hb
  exact hb.1.2

end FieldLinearOrderDefs

section OrderedFieldTheorems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Scaling commutes with open-interval restriction for a positive factor `0 < c`. -/
theorem slopeOpenInterval_slopeScale {c a b : K} (hc : 0 < c) (M : Multiset K) :
    slopeOpenInterval (c * a) (c * b) (slopeScale c M) =
      slopeScale c (slopeOpenInterval a b M) := by
  ext x
  rw [count_slopeOpenInterval]
  split_ifs with hx
  · have hxc : x = c * (x / c) := by field_simp [ne_of_gt hc]
    have hab : a < x / c ∧ x / c < b :=
      ⟨(lt_div_iff₀ hc).mpr (by linarith [hx.1]), (div_lt_iff₀ hc).mpr (by linarith [hx.2])⟩
    have hinj : Function.Injective (c * · : K → K) := mul_right_injective₀ (ne_of_gt hc)
    conv_lhs => rw [hxc, slopeScale, Multiset.count_map_eq_count' _ _ hinj]
    conv_rhs => rw [hxc, slopeScale, Multiset.count_map_eq_count' _ _ hinj]
    simp [count_slopeOpenInterval, hab]
  · symm
    rw [Multiset.count_eq_zero]
    intro hmem
    rw [slopeScale, Multiset.mem_map] at hmem
    rcases hmem with ⟨α, hα, rfl⟩
    rw [mem_slopeOpenInterval] at hα
    exact hx ⟨mul_lt_mul_of_pos_left hα.2.1 hc, mul_lt_mul_of_pos_left hα.2.2 hc⟩

/-- Semigroup law for multi-step progression operators: applying a single step after `k` steps
equals the `(k + 1)`-step progression operator. -/
theorem slopeProgression_succ {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (M : Multiset K) :
    slopeProgression p 1 (slopeProgression p k M) = slopeProgression p (k + 1) M := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpk0 : ((p ^ k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.pow_pos (by omega)))
  apply (Multiset.cons_inj_right 0).mp
  rw [cons_zero_slopeProgression hp 1, pow_one, cons_zero_slopeProgression hp k,
    cons_zero_slopeProgression hp (k + 1)]
  have hexpand :
      (∑ j₁ ∈ Finset.range p,
        slopeShiftDiv p j₁ (∑ j₂ ∈ Finset.range (p ^ k), slopeShiftDiv (p ^ k) j₂ (0 ::ₘ M))) =
      ∑ x ∈ Finset.range p ×ˢ Finset.range (p ^ k),
        slopeShiftDiv (p ^ (k + 1)) (x.1 * p ^ k + x.2) (0 ::ₘ M) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [slopeShiftDiv, multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp only [slopeShiftDiv, Multiset.map_map]
    congr 1
    ext α
    simp only [Function.comp_apply, pow_succ', Nat.cast_mul, Nat.cast_add]
    field_simp [hp0, hpk0]
    ring
  rw [hexpand]
  refine Finset.sum_bij (fun x _ ↦ x.1 * p ^ k + x.2) ?_ ?_ ?_ ?_
  · rintro ⟨j₁, j₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    rw [Finset.mem_range, pow_succ']
    nlinarith [Nat.pow_pos (a := p) (n := k) (by omega)]
  · rintro ⟨j₁, j₂⟩ hx ⟨i₁, i₂⟩ hy h
    simp only [Finset.mem_product, Finset.mem_range] at hx hy
    dsimp at h
    have hlt1 : ¬ (j₁ < i₁) := fun hlt ↦ by
      have hm : (j₁ + 1) * p ^ k ≤ i₁ * p ^ k := Nat.mul_le_mul_right (p ^ k) hlt
      nlinarith
    have hlt2 : ¬ (i₁ < j₁) := fun hlt ↦ by
      have hm : (i₁ + 1) * p ^ k ≤ j₁ * p ^ k := Nat.mul_le_mul_right (p ^ k) hlt
      nlinarith
    have hq : j₁ = i₁ := by omega
    subst hq
    exact Prod.ext rfl (by omega)
  · intro m hm
    rw [Finset.mem_range, pow_succ'] at hm
    have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
    refine ⟨⟨m / p ^ k, m % p ^ k⟩, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt m hpk_pos⟩
    · have hdiv := Nat.div_add_mod m (p ^ k)
      linarith
  · intros
    rfl

/-- General additivity `slopeProgression p k₂ (slopeProgression p k₁ M) =
slopeProgression p (k₁ + k₂) M`. -/
theorem slopeProgression_add {p : ℕ} (hp : 1 ≤ p) (k₁ k₂ : ℕ) (M : Multiset K) :
    slopeProgression p k₂ (slopeProgression p k₁ M) = slopeProgression p (k₁ + k₂) M := by
  induction k₂ with
  | zero => simp [hp]
  | succ k₂ ih =>
    calc
      slopeProgression p (k₂ + 1) (slopeProgression p k₁ M)
          = slopeProgression p 1 (slopeProgression p k₂ (slopeProgression p k₁ M)) :=
            (slopeProgression_succ hp k₂ _).symm
      _ = slopeProgression p 1 (slopeProgression p (k₁ + k₂) M) := by rw [ih]
      _ = slopeProgression p ((k₁ + k₂) + 1) M := slopeProgression_succ hp (k₁ + k₂) M
      _ = slopeProgression p (k₁ + (k₂ + 1)) M := by rw [Nat.add_assoc]

/-- Exact equivalence at a fixed starting level `n₀` between multi-step progression stability
and adjacent-level `p`-block stability. -/
theorem forall_slopeProgression_iff_forall_slopeBlockSum {p : ℕ} (hp : 1 ≤ p)
    (S : ℕ → Multiset K) (n₀ : ℕ) :
    (∀ n ≥ n₀, S n = slopeProgression p (n - n₀) (S n₀)) ↔
      (∀ n ≥ n₀, S (n + 1) = slopeBlockSum p p (S n)) := by
  constructor
  · intro h n hn
    have hn1 : n + 1 - n₀ = (n - n₀) + 1 := by omega
    rw [h (n + 1) (by omega), hn1, ← slopeProgression_succ hp, ← h n hn, slopeProgression_one hp]
  · intro h
    have hstep : ∀ k : ℕ, S (n₀ + k) = slopeProgression p k (S n₀) := by
      intro k
      induction k with
      | zero => simp [hp]
      | succ k ih =>
        rw [← Nat.add_assoc, h (n₀ + k) (by omega), ih, ← slopeProgression_one hp,
          slopeProgression_succ hp]
    intro n hn
    have hn_eq : n₀ + (n - n₀) = n := by omega
    simpa [hn_eq] using hstep (n - n₀)

/-- Multi-step progression slope stability is equivalent to adjacent-level `p`-block stability. -/
theorem isProgressionSlopeStable_iff_isAdjacentSlopeStable {p : ℕ} (hp : 1 ≤ p)
    (S : ℕ → Multiset K) :
    IsProgressionSlopeStable p S ↔ IsAdjacentSlopeStable p S := by
  simp only [IsProgressionSlopeStable, IsAdjacentSlopeStable,
    forall_slopeProgression_iff_forall_slopeBlockSum hp]

/-- Necessary geometric growth of conductor breaks: if `|S n| = s n - 1` with `s n ≥ 1` and `S`
is progression slope stable, then `s (n + 1) = p * s n` for all sufficiently large `n`. -/
theorem eventually_break_mul_of_isProgressionSlopeStable {p : ℕ} (hp : 1 ≤ p)
    {S : ℕ → Multiset K} {s : ℕ → ℕ}
    (hs : ∀ n ≥ 1, 1 ≤ s n ∧ (S n).card = s n - 1)
    (hstab : IsProgressionSlopeStable p S) :
    ∃ n₀ ≥ 1, ∀ n ≥ n₀, s (n + 1) = p * s n := by
  rcases (isProgressionSlopeStable_iff_isAdjacentSlopeStable hp S).mp hstab with ⟨n₀, hn₀, h⟩
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  have hcard := congrArg Multiset.card (h n hn)
  rw [card_slopeBlockSum] at hcard
  obtain ⟨hs1, hc1⟩ := hs n (by omega)
  obtain ⟨hs2, hc2⟩ := hs (n + 1) (by omega)
  rw [hc1, hc2] at hcard
  zify [hp, hs1, hs2] at hcard ⊢
  linarith

private lemma mem_slopeBlockSum_bounds {p b : ℕ} (hp : 1 ≤ p)
    {M : Multiset K} (hM : IsUnitIntervalSupported M) {x : K}
    (hx : x ∈ slopeBlockSum p b M) :
    0 < x ∧ x < (b : K) / (p : K) := by
  have hp_pos : (0 : K) < p := Nat.cast_pos.mpr (by omega)
  rw [slopeBlockSum, Multiset.mem_add] at hx
  rcases hx with hx | hx
  · rw [Multiset.mem_sum] at hx
    rcases hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rw [slopeShiftDiv, Multiset.mem_map] at hxj
    rcases hxj with ⟨α, hα, rfl⟩
    obtain ⟨hα0, hα1⟩ := hM α hα
    have hj0 : (0 : K) ≤ j := Nat.cast_nonneg j
    have hjb : (j : K) + 1 ≤ b := by exact_mod_cast hj
    exact ⟨div_pos (by linarith) hp_pos, (div_lt_div_iff_of_pos_right hp_pos).mpr (by linarith)⟩
  · rw [slopeGrid, Multiset.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_val, Finset.mem_Ico] at hj
    have hj1 : (1 : K) ≤ j := by exact_mod_cast hj.1
    have hjb : (j : K) < b := by exact_mod_cast hj.2
    exact ⟨div_pos (by linarith) hp_pos, (div_lt_div_iff_of_pos_right hp_pos).mpr hjb⟩

/-- Restricting a `b₂`-block progression sum to `(0, b₁ / p)` for `1 ≤ b₁ ≤ b₂` recovers the
`b₁`-block progression sum whenever `M` is supported in `(0, 1)`. -/
theorem slopeOpenInterval_slopeBlockSum {p b₁ b₂ : ℕ} (hp : 1 ≤ p) (hb₁ : 1 ≤ b₁)
    (hbb : b₁ ≤ b₂) {M : Multiset K} (hM : IsUnitIntervalSupported M) :
    slopeOpenInterval 0 ((b₁ : K) / (p : K)) (slopeBlockSum p b₂ M) =
      slopeBlockSum p b₁ M := by
  have hp_pos : (0 : K) < p := Nat.cast_pos.mpr (by omega)
  have hdisj1 : Disjoint (Finset.range b₁) (Finset.Ico b₁ b₂) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  have hdisj2 : Disjoint (Finset.Ico 1 b₁) (Finset.Ico b₁ b₂) :=
    Finset.Ico_disjoint_Ico_consecutive 1 b₁ b₂
  have hsplit_range : Finset.range b₂ = (Finset.range b₁).disjUnion (Finset.Ico b₁ b₂) hdisj1 := by
    ext j
    simp only [Finset.mem_range, Finset.mem_disjUnion, Finset.mem_Ico]
    omega
  have hsplit_ico : Finset.Ico 1 b₂ = (Finset.Ico 1 b₁).disjUnion (Finset.Ico b₁ b₂) hdisj2 := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_disjUnion]
    omega
  have hdecomp : slopeBlockSum p b₂ M = slopeBlockSum p b₁ M +
      ((∑ j ∈ Finset.Ico b₁ b₂, slopeShiftDiv p j M) +
        (Finset.Ico b₁ b₂).val.map (fun j : ℕ ↦ (j : K) / (p : K))) := by
    simp only [slopeBlockSum, slopeGrid]
    rw [hsplit_range, Finset.sum_disjUnion, hsplit_ico, Finset.disjUnion_val, Multiset.map_add]
    abel
  rw [hdecomp, slopeOpenInterval_def, Multiset.filter_add]
  have hleft :
      Multiset.filter (fun α ↦ 0 < α ∧ α < (b₁ : K) / (p : K)) (slopeBlockSum p b₁ M) =
        slopeBlockSum p b₁ M := by
    rw [Multiset.filter_eq_self]
    intro x hx
    exact mem_slopeBlockSum_bounds hp hM hx
  have hright :
      Multiset.filter (fun α ↦ 0 < α ∧ α < (b₁ : K) / (p : K))
        ((∑ j ∈ Finset.Ico b₁ b₂, slopeShiftDiv p j M) +
          (Finset.Ico b₁ b₂).val.map (fun j : ℕ ↦ (j : K) / (p : K))) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [Multiset.mem_sum] at hx
      rcases hx with ⟨j, hj, hxj⟩
      rw [Finset.mem_Ico] at hj
      rw [slopeShiftDiv, Multiset.mem_map] at hxj
      rcases hxj with ⟨α, hα, rfl⟩
      obtain ⟨hα0, _⟩ := hM α hα
      have hjb : (b₁ : K) ≤ j := by exact_mod_cast hj.1
      have hge : (b₁ : K) / (p : K) ≤ ((j : K) + α) / (p : K) :=
        (div_le_div_iff_of_pos_right hp_pos).mpr (by linarith)
      exact fun hlt ↦ not_lt_of_ge hge hlt.2
    · rw [Multiset.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_val, Finset.mem_Ico] at hj
      have hjb : (b₁ : K) ≤ j := by exact_mod_cast hj.1
      have hge : (b₁ : K) / (p : K) ≤ (j : K) / (p : K) :=
        (div_le_div_iff_of_pos_right hp_pos).mpr hjb
      exact fun hlt ↦ not_lt_of_ge hge hlt.2
  rw [hleft, hright, add_zero]

/-- Monotonicity of block stability: if the first `b₂` blocks are eventually stable and `S n`
is supported in `(0, 1)`, then the first `b₁` blocks are eventually stable for all `1 ≤ b₁ ≤ b₂`. -/
theorem isFirstBlockStable_mono {p b₁ b₂ : ℕ} (hp : 1 ≤ p) (hb₁ : 1 ≤ b₁) (hbb : b₁ ≤ b₂)
    (hb₂ : b₂ ≤ p) {S : ℕ → Multiset K} (hsupp : ∀ n ≥ 1, IsUnitIntervalSupported (S n))
    (h : IsFirstBlockStable p b₂ S) :
    IsFirstBlockStable p b₁ S := by
  let _ := hb₂
  rcases h with ⟨n₀, hn₀, hstab⟩
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  have hp_pos : (0 : K) < p := Nat.cast_pos.mpr (by omega)
  have hle : (b₁ : K) / (p : K) ≤ (b₂ : K) / (p : K) :=
    (div_le_div_iff_of_pos_right hp_pos).mpr (by exact_mod_cast hbb)
  rw [← slopeOpenInterval_restrict_of_le hle, hstab n hn,
    slopeOpenInterval_slopeBlockSum hp hb₁ hbb (hsupp n (by omega))]

/-- For `(0, 1)`-supported slope multisets, stability of the first `p` blocks is equivalent to
full progression slope stability. -/
theorem isFirstBlockStable_self_iff_isProgressionSlopeStable {p : ℕ} (hp : 1 ≤ p)
    {S : ℕ → Multiset K} (hsupp : ∀ n ≥ 1, IsUnitIntervalSupported (S n)) :
    IsFirstBlockStable p p S ↔ IsProgressionSlopeStable p S := by
  rw [isProgressionSlopeStable_iff_isAdjacentSlopeStable hp]
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rintro ⟨n₀, hn₀, h⟩
    refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
    have hfilt : slopeOpenInterval 0 ((p : K) / (p : K)) (S (n + 1)) = S (n + 1) := by
      rw [div_self hp0, slopeOpenInterval_def, Multiset.filter_eq_self]
      exact hsupp (n + 1) (by omega)
    rw [← hfilt, h n hn]
  · rintro ⟨n₀, hn₀, h⟩
    refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
    rw [h n hn, div_self hp0, slopeOpenInterval_def, Multiset.filter_eq_self]
    intro x hx
    simpa [div_self hp0] using mem_slopeBlockSum_bounds hp (hsupp n (by omega)) hx

private lemma slopeReflect_slopeBlockSum_self {p : ℕ} (hp : 1 ≤ p) {M : Multiset K}
    (hrefl : slopeReflect M = M) :
    slopeReflect (slopeBlockSum p p M) = slopeBlockSum p p M := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [slopeBlockSum, slopeReflect, Multiset.map_add]
  congr 1
  · rw [multiset_map_finset_sum]
    conv_rhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    conv_rhs => rw [← hrefl]
    simp only [slopeShiftDiv, slopeReflect, Multiset.map_map]
    congr 1
    ext α
    have hcast : ((p - 1 - j : ℕ) : K) = (p : K) - 1 - (j : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hp, Nat.cast_one]
    simp only [Function.comp_apply, hcast]
    field_simp [hp0]
    ring
  · simp only [slopeGrid, Multiset.map_map]
    rw [multiset_map_finset_val_eq_sum, multiset_map_finset_val_eq_sum]
    refine Finset.sum_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro b hb
      rw [Finset.mem_Ico] at hb
      exact ⟨p - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [Function.comp_apply]
      congr 1
      rw [Nat.cast_sub (le_of_lt hj.2)]
      field_simp [hp0]

private lemma count_eq_count_one_sub {M : Multiset K}
    (hrefl : slopeReflect M = M) (x : K) :
    M.count x = M.count (1 - x) := by
  have hinj : Function.Injective (fun α : K ↦ 1 - α) := fun a b h ↦ by linarith
  have h1 : (slopeReflect M).count x = M.count (1 - x) := by
    have hx : x = 1 - (1 - x) := by ring
    conv_lhs => rw [hx, slopeReflect, Multiset.count_map_eq_count' _ _ hinj]
  conv_lhs => rw [← hrefl]
  exact h1

/-- **Half-block reflection criterion**: if `p ≥ 2`, each `S n` is supported in `(0, 1)` and
reflection-symmetric (`1 - S n = S n`), and the cardinalities eventually satisfy
`|S (n + 1)| + 1 = p * (|S n| + 1)`, then stability of the first `⌈p / 2⌉ = (p + 1) / 2` blocks
already implies full progression slope stability. -/
theorem isProgressionSlopeStable_of_half_blocks {p : ℕ} (hp : 2 ≤ p)
    {S : ℕ → Multiset K}
    (hsupp : ∀ n ≥ 1, IsUnitIntervalSupported (S n))
    (hrefl : ∀ n ≥ 1, slopeReflect (S n) = S n)
    (hcard : ∃ m₀ ≥ 1, ∀ n ≥ m₀, (S (n + 1)).card + 1 = p * ((S n).card + 1))
    (hhalf : IsFirstBlockStable p ((p + 1) / 2) S) :
    IsProgressionSlopeStable p S := by
  rw [isProgressionSlopeStable_iff_isAdjacentSlopeStable (by omega)]
  rcases hcard with ⟨m₀, hm₀, hcard_eq⟩
  rcases hhalf with ⟨n₀, hn₀, hhalf_eq⟩
  refine ⟨max m₀ n₀, le_trans hm₀ (le_max_left _ _), fun n hn ↦ ?_⟩
  have hnm : m₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnn : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hm₀ hnm
  set b : ℕ := (p + 1) / 2
  have hb1 : 1 ≤ b := by omega
  have hbp : b ≤ p := by omega
  have hp_pos : (0 : K) < p := Nat.cast_pos.mpr (by omega)
  have hhalf_le : (1 : K) / 2 ≤ (b : K) / (p : K) := by
    have hpb : p ≤ 2 * b := by omega
    have hpbK : (p : K) ≤ 2 * (b : K) := by exact_mod_cast hpb
    rw [div_le_div_iff₀ (by positivity) hp_pos]
    linarith
  set M₁ : Multiset K := S (n + 1)
  set M₂ : Multiset K := slopeBlockSum p p (S n)
  have hM₁_supp : IsUnitIntervalSupported M₁ := hsupp (n + 1) (by omega)
  have hM₂_supp : IsUnitIntervalSupported M₂ := fun x hx ↦ by
    have hp0 : (p : K) ≠ 0 := ne_of_gt hp_pos
    simpa [div_self hp0] using mem_slopeBlockSum_bounds (by omega) (hsupp n hn1) hx
  have hM₁_refl : slopeReflect M₁ = M₁ := hrefl (n + 1) (by omega)
  have hM₂_refl : slopeReflect M₂ = M₂ := slopeReflect_slopeBlockSum_self (by omega) (hrefl n hn1)
  have hint_eq :
      slopeOpenInterval 0 ((b : K) / (p : K)) M₁ =
        slopeOpenInterval 0 ((b : K) / (p : K)) M₂ := by
    rw [hhalf_eq n hnn, slopeOpenInterval_slopeBlockSum (by omega) hb1 hbp (hsupp n hn1)]
  have hlt_half : ∀ x : K, x < (1 : K) / 2 → M₁.count x = M₂.count x := by
    intro x hx
    by_cases hx0 : 0 < x
    · have hxb : x < (b : K) / (p : K) := lt_of_lt_of_le hx hhalf_le
      have hc := congrArg (fun M ↦ M.count x) hint_eq
      simpa [count_slopeOpenInterval, hx0, hxb] using hc
    · have h1 : M₁.count x = 0 :=
        Multiset.count_eq_zero.mpr fun hm ↦ hx0 (hM₁_supp x hm).1
      have h2 : M₂.count x = 0 :=
        Multiset.count_eq_zero.mpr fun hm ↦ hx0 (hM₂_supp x hm).1
      rw [h1, h2]
  have hne_half : ∀ x : K, x ≠ (1 : K) / 2 → M₁.count x = M₂.count x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact hlt_half x hlt
    · rw [count_eq_count_one_sub hM₁_refl x, count_eq_count_one_sub hM₂_refl x]
      exact hlt_half (1 - x) (by linarith)
  have hcard_same : M₁.card = M₂.card := by
    have hc1 := hcard_eq n hnm
    have hc2 := card_slopeBlockSum p p (S n)
    change M₁.card + 1 = p * ((S n).card + 1) at hc1
    change M₂.card = p * (S n).card + (p - 1) at hc2
    have hp1 : 1 ≤ p := by omega
    zify [hp1] at hc1 hc2 ⊢
    linarith
  have hfilt_ne : M₁.filter (· ≠ (1 : K) / 2) = M₂.filter (· ≠ (1 : K) / 2) := by
    ext x
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with h
    · exact hne_half x h
    · rfl
  have hcount_half : M₁.count ((1 : K) / 2) = M₂.count ((1 : K) / 2) := by
    have hd1 : M₁.card =
        (M₁.filter (· = (1 : K) / 2)).card + (M₁.filter (· ≠ (1 : K) / 2)).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hd2 : M₂.card =
        (M₂.filter (· = (1 : K) / 2)).card + (M₂.filter (· ≠ (1 : K) / 2)).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hce1 : (M₁.filter (· = (1 : K) / 2)).card = M₁.count ((1 : K) / 2) := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 2
      ext y
      exact eq_comm
    have hce2 : (M₂.filter (· = (1 : K) / 2)).card = M₂.count ((1 : K) / 2) := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 2
      ext y
      exact eq_comm
    rw [hce1, hfilt_ne] at hd1
    rw [hce2] at hd2
    omega
  ext x
  by_cases hx : x = (1 : K) / 2
  · subst hx
    exact hcount_half
  · exact hne_half x hx

end OrderedFieldTheorems

section GrowingAndFixedLeftIntervals

/-- From a quantitative partial-stability bound with integer horizontal loss numerator `L`,
there exists a threshold `n₀ ≥ 1` above which `S (n + 1)` and `(1 / p) • S n` agree on the
exponentially expanding interval `(0, 1 / p - 1 / p^(n - n₀ + 1))`. -/
theorem exists_growing_left_interval_of_loss {p m L : ℕ} (hp : 2 ≤ p)
    {S : ℕ → Multiset ℝ}
    (hpart : ∀ n > m, L < p ^ (n - m - 1) →
      slopeOpenInterval 0 ((1 : ℝ) / p - (L : ℝ) / (p : ℝ) ^ (n - m)) (S (n + 1)) =
        slopeOpenInterval 0 ((1 : ℝ) / p - (L : ℝ) / (p : ℝ) ^ (n - m))
          (slopeScale (p : ℝ)⁻¹ (S n))) :
    ∃ n₀ ≥ 1, ∀ n > n₀,
      slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1)) (S (n + 1)) =
        slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1))
          (slopeScale (p : ℝ)⁻¹ (S n)) := by
  refine ⟨m + 1 + L, by omega, fun n hn ↦ ?_⟩
  have hnm : m < n := by omega
  have hpowL : L < p ^ L := lt_of_lt_of_le (Nat.lt_pow_self (by omega))
    (Nat.pow_le_pow_left hp L)
  have hexp_le : L ≤ n - m - 1 := by omega
  have hL_lt : L < p ^ (n - m - 1) :=
    lt_of_lt_of_le hpowL (Nat.pow_le_pow_right (by omega) hexp_le)
  have hexp_eq : n - m = (n - (m + 1 + L) + 1) + L := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hgap_le : (L : ℝ) / (p : ℝ) ^ (n - m) ≤ 1 / (p : ℝ) ^ (n - (m + 1 + L) + 1) := by
    rw [hexp_eq, pow_add]
    have hLp : (L : ℝ) ≤ (p : ℝ) ^ L := by exact_mod_cast le_of_lt hpowL
    have hd1 : (0 : ℝ) < (p : ℝ) ^ (n - (m + 1 + L) + 1) := pow_pos hp_pos _
    have hd2 : (0 : ℝ) < (p : ℝ) ^ L := pow_pos hp_pos _
    calc
      (L : ℝ) / ((p : ℝ) ^ (n - (m + 1 + L) + 1) * (p : ℝ) ^ L)
          ≤ (p : ℝ) ^ L / ((p : ℝ) ^ (n - (m + 1 + L) + 1) * (p : ℝ) ^ L) :=
            div_le_div_of_nonneg_right hLp (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
      _ = 1 / (p : ℝ) ^ (n - (m + 1 + L) + 1) := by
            field_simp [ne_of_gt hd1, ne_of_gt hd2]
  have hend_le :
      (1 : ℝ) / p - 1 / (p : ℝ) ^ (n - (m + 1 + L) + 1) ≤
        (1 : ℝ) / p - (L : ℝ) / (p : ℝ) ^ (n - m) := by linarith
  have hr := congrArg
    (slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - (m + 1 + L) + 1)))
    (hpart n hnm hL_lt)
  rw [slopeOpenInterval_restrict_of_le hend_le, slopeOpenInterval_restrict_of_le hend_le] at hr
  exact hr

/-- Expanding left-interval stability implies eventual exact stability on every fixed open
interval `(0, c)` with `0 < c < 1 / p`. -/
theorem eventually_fixed_left_interval_of_growing {p n₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 1 ≤ n₀)
    {S : ℕ → Multiset ℝ}
    (hgrow : ∀ n > n₀,
      slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1)) (S (n + 1)) =
        slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1))
          (slopeScale (p : ℝ)⁻¹ (S n)))
    {c : ℝ} (hc0 : 0 < c) (hcp : c < (1 : ℝ) / p) :
    ∃ N ≥ 1, ∀ n ≥ N,
      slopeOpenInterval 0 c (S (n + 1)) =
        slopeOpenInterval 0 c (slopeScale (p : ℝ)⁻¹ (S n)) := by
  let _ := hc0
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ((1 : ℝ) / p - c))
  refine ⟨n₀ + max 1 k₀, by omega, fun n hn ↦ ?_⟩
  have hn_gt : n₀ < n := by omega
  have hk_le : k₀ ≤ n - n₀ + 1 := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpow_gt : (k₀ : ℝ) < (p : ℝ) ^ (n - n₀ + 1) := by
    have hnat : k₀ < p ^ (n - n₀ + 1) :=
      lt_of_le_of_lt hk_le (lt_of_lt_of_le (Nat.lt_pow_self (by omega))
        (Nat.pow_le_pow_left hp _))
    exact_mod_cast hnat
  have heps_pos : 0 < (1 : ℝ) / p - c := sub_pos.mpr hcp
  have hinv_le : 1 / (p : ℝ) ^ (n - n₀ + 1) ≤ (1 : ℝ) / p - c := by
    have hlt : 1 / ((1 : ℝ) / p - c) < (p : ℝ) ^ (n - n₀ + 1) := lt_trans hk₀ hpow_gt
    rw [div_lt_iff₀ heps_pos] at hlt
    rw [div_le_iff₀ (pow_pos hp_pos _)]
    linarith
  have hc_le : c ≤ (1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1) := by linarith
  have hr := congrArg (slopeOpenInterval 0 c) (hgrow n hn_gt)
  rw [slopeOpenInterval_restrict_of_le hc_le, slopeOpenInterval_restrict_of_le hc_le] at hr
  exact hr

/-- Expanding left-interval stability implies eventual scaled-source interval propagation
`S (n + 1) ∩ (0, c / p) = (1 / p) • (S n ∩ (0, c))` for every fixed `0 < c < 1`. -/
theorem eventually_scaled_source_interval_of_growing {p n₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 1 ≤ n₀)
    {S : ℕ → Multiset ℝ}
    (hgrow : ∀ n > n₀,
      slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1)) (S (n + 1)) =
        slopeOpenInterval 0 ((1 : ℝ) / p - 1 / (p : ℝ) ^ (n - n₀ + 1))
          (slopeScale (p : ℝ)⁻¹ (S n)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ N ≥ 1, ∀ n ≥ N,
      slopeOpenInterval 0 (c / p) (S (n + 1)) =
        slopeScale (p : ℝ)⁻¹ (slopeOpenInterval 0 c (S n)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hcp0 : 0 < c / (p : ℝ) := div_pos hc0 hp_pos
  have hcp1 : c / (p : ℝ) < (1 : ℝ) / p := (div_lt_div_iff_of_pos_right hp_pos).mpr hc1
  rcases eventually_fixed_left_interval_of_growing hp hn₀ hgrow hcp0 hcp1 with ⟨N, hN, h⟩
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  rw [h n hn]
  have hscale := slopeOpenInterval_slopeScale (a := (0 : ℝ)) (b := c)
    (inv_pos.mpr hp_pos) (S n)
  simpa [div_eq_inv_mul] using hscale

end GrowingAndFixedLeftIntervals

section PiecewiseLinearAndAgreementRadius

/-- Continuous piecewise-linear extension of a discrete height sequence `N : ℕ → WithTop ℝ`
to `x ∈ ℝ`, interpolating linearly on each unit interval `[k, k + 1]` and taking `⊤` for `x < 0`
or when an endpoint height is `⊤`. -/
noncomputable def piecewiseLinearEval (N : ℕ → WithTop ℝ) (x : ℝ) : WithTop ℝ :=
  if x < 0 then ⊤
  else
    let k : ℕ := ⌊x⌋₊
    let θ : ℝ := x - (k : ℝ)
    if θ = 0 then N k
    else match N k, N (k + 1) with
      | (y₀ : ℝ), (y₁ : ℝ) => (((1 - θ) * y₀ + θ * y₁ : ℝ) : WithTop ℝ)
      | _, _ => ⊤

/-- Unfolding equation for `NewtonPolygon.piecewiseLinearEval`. -/
theorem piecewiseLinearEval_def (N : ℕ → WithTop ℝ) (x : ℝ) :
    piecewiseLinearEval N x =
      if x < 0 then ⊤
      else
        let k : ℕ := ⌊x⌋₊
        let θ : ℝ := x - (k : ℝ)
        if θ = 0 then N k
        else match N k, N (k + 1) with
          | (y₀ : ℝ), (y₁ : ℝ) => (((1 - θ) * y₀ + θ * y₁ : ℝ) : WithTop ℝ)
          | _, _ => ⊤ := rfl

@[simp]
theorem piecewiseLinearEval_natCast (N : ℕ → WithTop ℝ) (k : ℕ) :
    piecewiseLinearEval N (k : ℝ) = N k := by
  have hk0 : ¬ ((k : ℝ) < 0) := not_lt.mpr (Nat.cast_nonneg k)
  simp [piecewiseLinearEval, hk0]

/-- Two discrete height sequences have identical piecewise-linear interpolations on `[0, K]`
for `K : ℕ` if and only if they agree at every integer index `0 ≤ k ≤ K`. -/
theorem piecewiseLinearEval_eq_on_Icc_natCast_iff (N₁ N₂ : ℕ → WithTop ℝ) (K : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) (K : ℝ), piecewiseLinearEval N₁ x = piecewiseLinearEval N₂ x) ↔
      (∀ k ≤ K, N₁ k = N₂ k) := by
  constructor
  · intro h k hk
    have hx : (k : ℝ) ∈ Set.Icc (0 : ℝ) (K : ℝ) :=
      ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩
    simpa using h (k : ℝ) hx
  · intro h x hx
    rcases hx with ⟨hx0, hxK⟩
    have hnotlt : ¬ (x < 0) := not_lt.mpr hx0
    simp only [piecewiseLinearEval, hnotlt, ↓reduceIte]
    set k : ℕ := ⌊x⌋₊
    have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le hx0
    by_cases hθ : x - (k : ℝ) = 0
    · have hkK : k ≤ K := by
        have : (k : ℝ) ≤ (K : ℝ) := le_trans hk_le_x hxK
        exact_mod_cast this
      simp [hθ, h k hkK]
    · have hkx : (k : ℝ) < x := lt_of_le_of_ne hk_le_x (fun heq ↦ hθ (by linarith))
      have hk1K : k + 1 ≤ K := by
        by_contra hgt
        have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : K ≤ k)
        linarith
      simp [hθ, h k (by omega), h (k + 1) hk1K]

/-- Initial agreement radius `sup { R ≥ 0 | N₁|_{[0, R]} = N₂|_{[0, R]} } ∈ [0, ∞]` between two
discrete height sequences `N₁, N₂ : ℕ → WithTop ℝ`. -/
noncomputable def agreementRadius (N₁ N₂ : ℕ → WithTop ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {R : ℝ | 0 ≤ R ∧
    ∀ x ∈ Set.Icc 0 R, piecewiseLinearEval N₁ x = piecewiseLinearEval N₂ x})

/-- Unfolding equation for `NewtonPolygon.agreementRadius`. -/
theorem agreementRadius_def (N₁ N₂ : ℕ → WithTop ℝ) :
    agreementRadius N₁ N₂ =
      sSup (ENNReal.ofReal '' {R : ℝ | 0 ≤ R ∧
        ∀ x ∈ Set.Icc 0 R, piecewiseLinearEval N₁ x = piecewiseLinearEval N₂ x}) := rfl

theorem agreementRadius_comm (N₁ N₂ : ℕ → WithTop ℝ) :
    agreementRadius N₁ N₂ = agreementRadius N₂ N₁ := by
  simp only [agreementRadius, eq_comm]

/-- The initial agreement radius is `⊤` if and only if `N₁` and `N₂` agree at every integer
abscissa `k : ℕ`. -/
theorem agreementRadius_eq_top_iff (N₁ N₂ : ℕ → WithTop ℝ) :
    agreementRadius N₁ N₂ = ⊤ ↔ ∀ k : ℕ, N₁ k = N₂ k := by
  constructor
  · intro htop k
    have hlt : (k : ℝ≥0∞) < agreementRadius N₁ N₂ := by
      rw [htop]
      exact ENNReal.natCast_lt_top k
    rw [agreementRadius, lt_sSup_iff] at hlt
    rcases hlt with ⟨_, ⟨R, ⟨hR0, hReq⟩, rfl⟩, hkR⟩
    have hkR_real : (k : ℝ) ≤ R := by
      by_contra hgt
      rw [not_le] at hgt
      have hle : ENNReal.ofReal R ≤ (k : ℝ≥0∞) := by
        calc
          ENNReal.ofReal R ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal (le_of_lt hgt)
          _ = (k : ℝ≥0∞) := ENNReal.ofReal_natCast k
      exact not_lt_of_ge hle hkR
    simpa using hReq (k : ℝ) ⟨Nat.cast_nonneg k, hkR_real⟩
  · intro hall
    by_contra hne
    set r : ℝ≥0 := (agreementRadius N₁ N₂).toNNReal
    have hr_eq : (r : ℝ≥0∞) = agreementRadius N₁ N₂ := ENNReal.coe_toNNReal hne
    set K : ℕ := ⌊(r : ℝ)⌋₊ + 1
    have hrK_real : (r : ℝ) < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one (r : ℝ)
    have hrK : (r : ℝ≥0∞) < (K : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by omega))).mpr hrK_real
    have hmem : (K : ℝ≥0∞) ∈ ENNReal.ofReal '' {R : ℝ | 0 ≤ R ∧
        ∀ x ∈ Set.Icc 0 R, piecewiseLinearEval N₁ x = piecewiseLinearEval N₂ x} := by
      refine ⟨(K : ℝ), ⟨Nat.cast_nonneg K, ?_⟩, ENNReal.ofReal_natCast K⟩
      exact (piecewiseLinearEval_eq_on_Icc_natCast_iff N₁ N₂ K).mpr fun k _ ↦ hall k
    have hle : (K : ℝ≥0∞) ≤ agreementRadius N₁ N₂ := le_sSup hmem
    rw [← hr_eq] at hle
    exact not_lt_of_ge hle hrK

@[simp]
theorem agreementRadius_self (N : ℕ → WithTop ℝ) :
    agreementRadius N N = ⊤ :=
  (agreementRadius_eq_top_iff N N).mpr fun _ ↦ rfl

/-- For height sequences finite on `{0, ..., K - 1}` and any integer `K ≥ 1`, the initial
agreement radius is at least `K` if and only if `N₁ k = N₂ k` for all `0 ≤ k ≤ K`. -/
theorem natCast_le_agreementRadius_iff {N₁ N₂ : ℕ → WithTop ℝ} {K : ℕ}
    (hfin : ∀ k < K, N₁ k ≠ ⊤) (hK : 1 ≤ K) :
    (K : ℝ≥0∞) ≤ agreementRadius N₁ N₂ ↔ ∀ k ≤ K, N₁ k = N₂ k := by
  constructor
  · intro hle k hk
    induction k with
    | zero =>
      have hpos : (0 : ℝ≥0∞) < agreementRadius N₁ N₂ :=
        lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < K)) hle
      by_contra hne
      have hempty : (ENNReal.ofReal '' {R : ℝ | 0 ≤ R ∧
          ∀ x ∈ Set.Icc 0 R, piecewiseLinearEval N₁ x = piecewiseLinearEval N₂ x}) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨R, ⟨hR0, hReq⟩, rfl⟩
        have h0eq := hReq ((0 : ℕ) : ℝ) ⟨by simp, by simpa using hR0⟩
        rw [piecewiseLinearEval_natCast, piecewiseLinearEval_natCast] at h0eq
        exact hne h0eq
      rw [agreementRadius, hempty, sSup_empty] at hpos
      exact lt_irrefl 0 hpos
    | succ m ih =>
      have hm_lt : m < K := by omega
      have hm_eq : N₁ m = N₂ m := ih (le_of_lt hm_lt)
      have hmid_lt : ENNReal.ofReal ((m : ℝ) + 1 / 2) < agreementRadius N₁ N₂ := by
        have hlt_K : ENNReal.ofReal ((m : ℝ) + 1 / 2) < (K : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
          have hm1 : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
          linarith
        exact lt_of_lt_of_le hlt_K hle
      rw [agreementRadius, lt_sSup_iff] at hmid_lt
      rcases hmid_lt with ⟨_, ⟨R, ⟨_, hReq⟩, rfl⟩, hRgt⟩
      have hmid_le_R : (m : ℝ) + 1 / 2 ≤ R := by
        by_contra hgt
        rw [not_le] at hgt
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_lt hgt)) hRgt
      have hfloor : ⌊(m : ℝ) + 1 / 2⌋₊ = m := by
        rw [Nat.floor_eq_iff (by positivity)]
        exact ⟨by linarith, by linarith⟩
      have hnotneg : ¬ ((m : ℝ) + 1 / 2 < 0) := not_lt.mpr (by positivity)
      have hθ : (m : ℝ) + 1 / 2 - (m : ℝ) ≠ 0 := by norm_num
      have heval := hReq ((m : ℝ) + 1 / 2) ⟨by positivity, hmid_le_R⟩
      simp only [piecewiseLinearEval, hnotneg, ↓reduceIte, hfloor, hθ] at heval
      have hNm_fin : N₁ m ≠ ⊤ := hfin m hm_lt
      lift N₁ m to ℝ using hNm_fin with y₀
      rw [← hm_eq] at heval
      cases h1 : N₁ (m + 1) with
      | top =>
        cases h2 : N₂ (m + 1) with
        | top => rfl
        | coe y₂ =>
          rw [h1, h2] at heval
          exact False.elim (WithTop.top_ne_coe heval)
      | coe y₁ =>
        cases h2 : N₂ (m + 1) with
        | top =>
          rw [h1, h2] at heval
          exact False.elim (WithTop.coe_ne_top heval)
        | coe y₂ =>
          rw [h1, h2] at heval
          have hy : (1 - ((m : ℝ) + 1 / 2 - (m : ℝ))) * y₀ +
              ((m : ℝ) + 1 / 2 - (m : ℝ)) * y₁ =
              (1 - ((m : ℝ) + 1 / 2 - (m : ℝ))) * y₀ +
              ((m : ℝ) + 1 / 2 - (m : ℝ)) * y₂ := WithTop.coe_inj.mp heval
          exact congrArg WithTop.some (by linarith)
  · intro hall
    have hmem : (K : ℝ≥0∞) ∈ ENNReal.ofReal '' {R : ℝ | 0 ≤ R ∧
        ∀ x ∈ Set.Icc 0 R, piecewiseLinearEval N₁ x = piecewiseLinearEval N₂ x} := by
      refine ⟨(K : ℝ), ⟨Nat.cast_nonneg K, ?_⟩, ENNReal.ofReal_natCast K⟩
      exact (piecewiseLinearEval_eq_on_Icc_natCast_iff N₁ N₂ K).mpr hall
    exact le_sSup hmem

end PiecewiseLinearAndAgreementRadius

section HodgeAndContactPolygons

/-- Quadratic Hodge ordinate `h_c(x) = (c / 2) * x * (x - 1)` associated with slope increment
parameter `c` (for instance `c = a * (p - 1) / δ`). -/
noncomputable def hodgeOrdinate (c x : ℝ) : ℝ :=
  (c / 2) * x * (x - 1)

/-- Unfolding equation for `NewtonPolygon.hodgeOrdinate`. -/
theorem hodgeOrdinate_def (c x : ℝ) :
    hodgeOrdinate c x = (c / 2) * x * (x - 1) := rfl

@[simp]
theorem hodgeOrdinate_zero (c : ℝ) : hodgeOrdinate c 0 = 0 := by
  simp [hodgeOrdinate]

@[simp]
theorem hodgeOrdinate_one (c : ℝ) : hodgeOrdinate c 1 = 0 := by
  simp [hodgeOrdinate]

/-- Linear chord ordinate joining the consecutive residue contact points
`(t * d + 1, h_c(t * d + 1))` and `((t + 1) * d, h_c((t + 1) * d))` evaluated at `t * d + u`. -/
noncomputable def contactChordOrdinate (c : ℝ) (d t u : ℕ) : ℝ :=
  let a : ℝ := ((t * d + 1 : ℕ) : ℝ)
  let b : ℝ := (((t + 1) * d : ℕ) : ℝ)
  hodgeOrdinate c a + (c / 2) * (a + b - 1) * (((t * d + u : ℕ) : ℝ) - a)

/-- Unfolding equation for `NewtonPolygon.contactChordOrdinate`. -/
theorem contactChordOrdinate_def (c : ℝ) (d t u : ℕ) :
    contactChordOrdinate c d t u =
      hodgeOrdinate c ((t * d + 1 : ℕ) : ℝ) +
        (c / 2) * (((t * d + 1 : ℕ) : ℝ) + (((t + 1) * d : ℕ) : ℝ) - 1) *
          (((t * d + u : ℕ) : ℝ) - ((t * d + 1 : ℕ) : ℝ)) := rfl

/-- Exact algebraic excess of the contact chord above the quadratic Hodge ordinate at
`k = t * d + u`: `contactChordOrdinate c d t u - hodgeOrdinate c (t * d + u) =
(c / 2) * (u - 1) * (d - u)`. -/
theorem contactChordOrdinate_sub_hodgeOrdinate (c : ℝ) (d t u : ℕ) :
    contactChordOrdinate c d t u - hodgeOrdinate c ((t * d + u : ℕ) : ℝ) =
      (c / 2) * ((u : ℝ) - 1) * ((d : ℝ) - (u : ℝ)) := by
  simp only [contactChordOrdinate, hodgeOrdinate, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

/-- Uniform real bound on the contact-chord vertical excess: for `c ≥ 0` and any `d, t, u : ℕ`,
`contactChordOrdinate c d t u - hodgeOrdinate c (t * d + u) ≤ c * (d - 1)^2 / 8`. -/
theorem contactChordOrdinate_sub_hodgeOrdinate_le {c : ℝ} (hc : 0 ≤ c) (d t u : ℕ) :
    contactChordOrdinate c d t u - hodgeOrdinate c ((t * d + u : ℕ) : ℝ) ≤
      c * ((d : ℝ) - 1) ^ 2 / 8 := by
  rw [contactChordOrdinate_sub_hodgeOrdinate]
  have hsq : 0 ≤ (2 * (u : ℝ) - (d : ℝ) - 1) ^ 2 := sq_nonneg _
  have hprod : 4 * (((u : ℝ) - 1) * ((d : ℝ) - (u : ℝ))) ≤ ((d : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

/-- Sharper integer-floor bound on the contact-chord vertical excess: for `c ≥ 0` and
`1 ≤ u ≤ d`, `contactChordOrdinate c d t u - hodgeOrdinate c (t * d + u) ≤
(c / 2) * ⌊(d - 1)^2 / 4⌋`. -/
theorem contactChordOrdinate_sub_hodgeOrdinate_le_floor {c : ℝ} (hc : 0 ≤ c) {d t u : ℕ}
    (hu1 : 1 ≤ u) (hud : u ≤ d) :
    contactChordOrdinate c d t u - hodgeOrdinate c ((t * d + u : ℕ) : ℝ) ≤
      (c / 2) * (((d - 1) ^ 2 / 4 : ℕ) : ℝ) := by
  rw [contactChordOrdinate_sub_hodgeOrdinate, mul_assoc]
  have hnat : (u - 1) * (d - u) ≤ (d - 1) ^ 2 / 4 := by
    have h4 : 4 * ((u - 1) * (d - u)) ≤ (d - 1) ^ 2 := by
      have hd1 : 1 ≤ d := le_trans hu1 hud
      zify [hu1, hud, hd1]
      have hsq : 0 ≤ (2 * (u : ℤ) - (d : ℤ) - 1) ^ 2 := sq_nonneg _
      nlinarith
    omega
  have hcast : ((u : ℝ) - 1) * ((d : ℝ) - (u : ℝ)) = (((u - 1) * (d - u) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hu1, Nat.cast_sub hud, Nat.cast_one]
  rw [hcast]
  have hle : (((u - 1) * (d - u) : ℕ) : ℝ) ≤ (((d - 1) ^ 2 / 4 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_left hle (div_nonneg hc (by positivity))

end HodgeAndContactPolygons

end NewtonPolygon
