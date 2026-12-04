module

public import PaperLib.Computability.DecisionTree.ObliqueDecisionTree
public import Mathlib.Algebra.Field.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Decision Tree MILP Primitives over Ordered Rings and Fields

This module provides reusable Mixed-Integer Linear Programming (MILP) primitives for Optimal
Classification Trees (OCT, OCT-H, and MIRET) over linearly ordered semirings, rings, and fields,
building on affine hyperplane evaluation (`hyperplaneEval`) and single-step oblique routing
(`routeStep`):

- Canonical big-$M$ constants (`bigMLeft`, `bigMRight`) for left and right hyperplane routing
  constraints over finite feature index sets $J$, together with positivity and monotonicity bounds
  (`bigMLeft_pos`, `one_le_bigMLeft`, `bigMRight_eq_bigMLeft_add`, `bigMRight_pos`,
  `bigMLeft_le_bigMRight`).
- Feature-sample, weight-vector, and intercept normalization predicates (`IsNormalizedSample`,
  `IsNormalizedWeight`, `IsNormalizedIntercept`) on $[0, 1]^J$ and $[-1, 1]$, together with
  absolute-value characterizations, closure under zero/negation/coordinate unit vectors, and
  nontriviality witnesses (`exists_isNormalizedSample`, `exists_not_isNormalizedSample`,
  `exists_not_isNormalizedWeight`, `exists_not_isNormalizedIntercept`).
- Sharp uniform hyperplane bounds (`abs_mul_le_one_of_normalized`,
  `abs_hyperplaneEval_le_bigMLeft`, `hyperplaneEval_le_bigMLeft`,
  `neg_bigMLeft_le_hyperplaneEval`), exact attainment witnesses (`hyperplaneEval_eq_bigMLeft`,
  `hyperplaneEval_eq_neg_bigMLeft`), big-$M$ activation/deactivation equivalences
  (`bigMLeft_routing_of_eq_one`, `bigMLeft_routing_of_eq_zero`, `bigMRight_routing_of_eq_one`,
  `bigMRight_routing_of_eq_zero`), and single-step oblique routing consequences
  (`routeStep_eq_left_of_bigMLeft`, `routeStep_eq_right_of_bigMRight`).
- Feature and node sparsity linking (`IsSparsityCompatible`), absolute-value and zero-indicator
  characterizations (`isSparsityCompatible_iff_abs_le`, `isSparsityCompatible_zero_right_iff`),
  indicator activation (`eq_one_of_isSparsityCompatible_of_ne_zero`), nonnegativity
  (`nonneg_of_isSparsityCompatible`), normalization transfer
  (`isNormalizedWeight_of_isSparsityCompatible_le_one`,
  `isNormalizedIntercept_of_isSparsityCompatible_le_one`), and active/negative witnesses.
- Linearized binary classification mismatch loss (`binaryMismatchLoss`) over fields and linearly
  ordered fields, including exact $0$-$1$ loss equivalence on $\{-1, 1\}$
  (`binaryMismatchLoss_eq_ite`), LP-relaxation bounds on $[-1, 1]$
  (`binaryMismatchLoss_nonneg_of_mem_Icc`, `binaryMismatchLoss_le_one_of_mem_Icc`,
  `binaryMismatchLoss_nonpos_iff_of_mem_Icc`), zero/one/midpoint characterizations
  (`binaryMismatchLoss_eq_zero_iff`, `binaryMismatchLoss_eq_one_iff`,
  `binaryMismatchLoss_eq_half_of_zero`), and symmetry on equal-square labels
  (`binaryMismatchLoss_comm`).

## Main declarations

- `BinaryDecisionTree.bigMLeft`, `BinaryDecisionTree.bigMRight`: canonical big-$M$ constants
  $|J| + 1$ and $|J| + 1 + \varepsilon$ for OCT/OCT-H hyperplane routing constraints.
- `BinaryDecisionTree.IsNormalizedSample`, `BinaryDecisionTree.IsNormalizedWeight`,
  `BinaryDecisionTree.IsNormalizedIntercept`: unit-box $[0, 1]^J$ and symmetric $[-1, 1]$
  normalization predicates for samples, hyperplane weights, and intercepts.
- `BinaryDecisionTree.abs_hyperplaneEval_le_bigMLeft`,
  `BinaryDecisionTree.hyperplaneEval_eq_bigMLeft`,
  `BinaryDecisionTree.hyperplaneEval_eq_neg_bigMLeft`: sharp uniform bound
  $|h(a, b, x)| \le |J| + 1$ and exact extremal witnesses on normalized inputs.
- `BinaryDecisionTree.bigMLeft_routing_of_eq_one`,
  `BinaryDecisionTree.bigMLeft_routing_of_eq_zero`,
  `BinaryDecisionTree.bigMRight_routing_of_eq_one`,
  `BinaryDecisionTree.bigMRight_routing_of_eq_zero`,
  `BinaryDecisionTree.routeStep_eq_left_of_bigMLeft`,
  `BinaryDecisionTree.routeStep_eq_right_of_bigMRight`: big-$M$ constraint activation/deactivation
  and exact single-step oblique routing implications.
- `BinaryDecisionTree.IsSparsityCompatible`,
  `BinaryDecisionTree.eq_one_of_isSparsityCompatible_of_ne_zero`,
  `BinaryDecisionTree.isNormalizedWeight_of_isSparsityCompatible_le_one`: sparsity-indicator
  linking predicate $-s \le a \le s$ and normalization transfer.
- `BinaryDecisionTree.binaryMismatchLoss`, `BinaryDecisionTree.binaryMismatchLoss_eq_ite`,
  `BinaryDecisionTree.binaryMismatchLoss_nonneg_of_mem_Icc`,
  `BinaryDecisionTree.binaryMismatchLoss_le_one_of_mem_Icc`: linearized binary classification
  mismatch loss $\frac{1}{2} \hat{y} (\hat{y} - y)$ and its exact and LP-relaxation properties.
-/

@[expose] public section

namespace BinaryDecisionTree

section BigMSemiring

variable (J : Type*) [Fintype J] {R : Type*} [Semiring R]

/-- Left-routing big-$M$ constant $M_{\mathrm{L}}(J) = |J| + 1$ for normalized affine hyperplanes
over a finite feature index type $J$ and a semiring $R$. -/
def bigMLeft : R :=
  (Fintype.card J : R) + 1

/-- Definitional equality for `bigMLeft`. -/
lemma bigMLeft_def : (bigMLeft J : R) = (Fintype.card J : R) + 1 := rfl

/-- Right-routing big-$M$ constant $M_{\mathrm{R}}(J, \varepsilon) = |J| + 1 + \varepsilon$ for
strict-margin right hyperplane routing constraints over $J$ and $R$. -/
def bigMRight (ε : R) : R :=
  (Fintype.card J : R) + 1 + ε

/-- Definitional equality for `bigMRight`. -/
lemma bigMRight_def (ε : R) : bigMRight J ε = (Fintype.card J : R) + 1 + ε := rfl

/-- The right-routing big-$M$ constant equals $M_{\mathrm{L}}(J) + \varepsilon$. -/
lemma bigMRight_eq_bigMLeft_add (ε : R) : bigMRight J ε = bigMLeft J + ε := rfl

end BigMSemiring

section BigMOrderedSemiring

variable (J : Type*) [Fintype J] {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]

/-- Over a linearly ordered semiring $R$, $1 \le M_{\mathrm{L}}(J)$. -/
lemma one_le_bigMLeft : (1 : R) ≤ bigMLeft J :=
  le_add_of_nonneg_left (Nat.cast_nonneg (Fintype.card J))

/-- Over a linearly ordered semiring $R$, $M_{\mathrm{L}}(J) \le M_{\mathrm{R}}(J, \varepsilon)$
whenever $0 \le \varepsilon$. -/
lemma bigMLeft_le_bigMRight {ε : R} (hε : 0 ≤ ε) : bigMLeft J ≤ bigMRight J ε :=
  le_add_of_nonneg_right hε

end BigMOrderedSemiring

section BigMStrictOrderedSemiring

variable (J : Type*) [Fintype J] {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over a strictly linearly ordered semiring $R$, $M_{\mathrm{L}}(J) > 0$. -/
lemma bigMLeft_pos : (0 : R) < bigMLeft J :=
  zero_lt_one.trans_le (one_le_bigMLeft J)

/-- Over a strictly linearly ordered semiring $R$, $M_{\mathrm{R}}(J, \varepsilon) > 0$
whenever $0 \le \varepsilon$. -/
lemma bigMRight_pos {ε : R} (hε : 0 ≤ ε) : (0 : R) < bigMRight J ε :=
  (bigMLeft_pos J).trans_le (bigMLeft_le_bigMRight J hε)

end BigMStrictOrderedSemiring

section NormalizedSampleSemiring

variable {J R : Type*} [Semiring R] [LinearOrder R]

/-- Feature-sample normalization predicate: every coordinate $x_j$ lies in $[0, 1]$. -/
def IsNormalizedSample (x : J → R) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j ≤ 1

/-- Definitional equality for `IsNormalizedSample`. -/
lemma isNormalizedSample_def (x : J → R) : IsNormalizedSample x = ∀ j, 0 ≤ x j ∧ x j ≤ 1 := rfl

/-- Characterization of `IsNormalizedSample` by coordinatewise $[0, 1]$ bounds. -/
@[simp, grind =]
lemma isNormalizedSample_iff (x : J → R) : IsNormalizedSample x ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := Iff.rfl

end NormalizedSampleSemiring

section NormalizedSampleOrderedSemiring

variable {J R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]

/-- Over a linearly ordered semiring $R$, the zero feature vector $0 : J \to R$ is normalized. -/
lemma isNormalizedSample_zero : IsNormalizedSample (0 : J → R) :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- Over a linearly ordered semiring $R$, the all-ones feature vector is normalized. -/
lemma isNormalizedSample_const_one : IsNormalizedSample (fun _ : J ↦ (1 : R)) :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Over a linearly ordered semiring $R$, every $\{0, 1\}$-valued feature vector is normalized. -/
lemma isNormalizedSample_of_zero_or_one {x : J → R} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    IsNormalizedSample x := by
  intro j
  rcases hx j with h | h <;> rw [h]
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Over a linearly ordered semiring $R$, there exists a normalized feature vector on $J$. -/
lemma exists_isNormalizedSample : ∃ x : J → R, IsNormalizedSample x :=
  ⟨fun _ ↦ 1, isNormalizedSample_const_one⟩

end NormalizedSampleOrderedSemiring

/-- Over a nonempty feature index type $J$ and a strictly linearly ordered semiring $R$, there
exists a feature vector failing `IsNormalizedSample`. -/
lemma exists_not_isNormalizedSample {J R : Type*} [Nonempty J] [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] : ∃ x : J → R, ¬ IsNormalizedSample x := by
  refine ⟨fun _ ↦ (2 : R), fun h ↦ ?_⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact not_le_of_gt (one_lt_two (α := R)) (h j).2

section NormalizedWeightAndInterceptRing

variable {J R : Type*} [Ring R] [LinearOrder R]

/-- Hyperplane weight normalization predicate: every coordinate $a_j$ lies in $[-1, 1]$. -/
def IsNormalizedWeight (a : J → R) : Prop :=
  ∀ j, -1 ≤ a j ∧ a j ≤ 1

/-- Definitional equality for `IsNormalizedWeight`. -/
lemma isNormalizedWeight_def (a : J → R) : IsNormalizedWeight a = ∀ j, -1 ≤ a j ∧ a j ≤ 1 := rfl

/-- Characterization of `IsNormalizedWeight` by coordinatewise $[-1, 1]$ bounds. -/
@[simp, grind =]
lemma isNormalizedWeight_iff (a : J → R) : IsNormalizedWeight a ↔ ∀ j, -1 ≤ a j ∧ a j ≤ 1 := Iff.rfl

/-- Hyperplane intercept normalization predicate: $b \in [-1, 1]$. -/
def IsNormalizedIntercept (b : R) : Prop :=
  -1 ≤ b ∧ b ≤ 1

/-- Definitional equality for `IsNormalizedIntercept`. -/
lemma isNormalizedIntercept_def (b : R) : IsNormalizedIntercept b = (-1 ≤ b ∧ b ≤ 1) := rfl

/-- Characterization of `IsNormalizedIntercept` by $-1 \le b \le 1$. -/
@[simp, grind =]
lemma isNormalizedIntercept_iff (b : R) : IsNormalizedIntercept b ↔ -1 ≤ b ∧ b ≤ 1 := Iff.rfl

end NormalizedWeightAndInterceptRing

section NormalizedWeightOrderedRing

variable {J R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Over a linearly ordered ring $R$, `IsNormalizedWeight a` holds iff $|a_j| \le 1$ for all $j$. -/
lemma isNormalizedWeight_iff_abs_le_one (a : J → R) : IsNormalizedWeight a ↔ ∀ j, |a j| ≤ 1 := by
  simp only [isNormalizedWeight_iff, abs_le]

/-- Every coordinate of a normalized weight vector $a : J \to R$ satisfies $|a_j| \le 1$. -/
lemma abs_le_one_of_isNormalizedWeight {a : J → R} (ha : IsNormalizedWeight a) (j : J) :
    |a j| ≤ 1 :=
  (isNormalizedWeight_iff_abs_le_one a).mp ha j

/-- Over a linearly ordered ring $R$, the zero weight vector $0 : J \to R$ is normalized. -/
lemma isNormalizedWeight_zero : IsNormalizedWeight (0 : J → R) :=
  fun _ ↦ ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩

/-- Over a linearly ordered ring $R$, the all-ones weight vector is normalized. -/
lemma isNormalizedWeight_const_one : IsNormalizedWeight (fun _ : J ↦ (1 : R)) :=
  fun _ ↦ ⟨(neg_nonpos.mpr zero_le_one).trans zero_le_one, le_rfl⟩

/-- Over a linearly ordered ring $R$, the constant $-1$ weight vector is normalized. -/
lemma isNormalizedWeight_const_neg_one : IsNormalizedWeight (fun _ : J ↦ (-1 : R)) :=
  fun _ ↦ ⟨le_rfl, (neg_nonpos.mpr zero_le_one).trans zero_le_one⟩

/-- Negation preserves weight-vector normalization over a linearly ordered ring $R$. -/
lemma isNormalizedWeight_neg {a : J → R} (ha : IsNormalizedWeight a) : IsNormalizedWeight (-a) :=
  fun j ↦ ⟨neg_le_neg (ha j).2, neg_le.mp (ha j).1⟩

/-- Over a linearly ordered ring $R$, every coordinate unit vector $e_j$ (`univariateWeight j`)
is a normalized weight vector. -/
lemma isNormalizedWeight_univariateWeight [DecidableEq J] (j : J) :
    IsNormalizedWeight (univariateWeight j : J → R) := by
  intro k
  rw [univWeight_apply]
  split_ifs
  · exact ⟨(neg_nonpos.mpr zero_le_one).trans zero_le_one, le_rfl⟩
  · exact ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩

end NormalizedWeightOrderedRing

section NormalizedInterceptOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Over a linearly ordered ring $R$, `IsNormalizedIntercept b` holds iff $|b| \le 1$. -/
lemma isNormalizedIntercept_iff_abs_le_one (b : R) : IsNormalizedIntercept b ↔ |b| ≤ 1 :=
  abs_le.symm

/-- Every normalized intercept $b \in R$ satisfies $|b| \le 1$. -/
lemma abs_le_one_of_isNormalizedIntercept {b : R} (hb : IsNormalizedIntercept b) : |b| ≤ 1 :=
  (isNormalizedIntercept_iff_abs_le_one b).mp hb

/-- Over a linearly ordered ring $R$, the zero intercept $0 \in R$ is normalized. -/
lemma isNormalizedIntercept_zero : IsNormalizedIntercept (0 : R) :=
  ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩

/-- Over a linearly ordered ring $R$, the intercept $1 \in R$ is normalized. -/
lemma isNormalizedIntercept_one : IsNormalizedIntercept (1 : R) :=
  ⟨(neg_nonpos.mpr zero_le_one).trans zero_le_one, le_rfl⟩

/-- Over a linearly ordered ring $R$, the intercept $-1 \in R$ is normalized. -/
lemma isNormalizedIntercept_neg_one : IsNormalizedIntercept (-1 : R) :=
  ⟨le_rfl, (neg_nonpos.mpr zero_le_one).trans zero_le_one⟩

/-- Negation preserves intercept normalization over a linearly ordered ring $R$. -/
lemma isNormalizedIntercept_neg {b : R} (hb : IsNormalizedIntercept b) :
    IsNormalizedIntercept (-b) :=
  ⟨neg_le_neg hb.2, neg_le.mp hb.1⟩

end NormalizedInterceptOrderedRing

/-- Over a nonempty feature index type $J$ and a strictly linearly ordered ring $R$, there exists a
weight vector failing `IsNormalizedWeight`. -/
lemma exists_not_isNormalizedWeight {J R : Type*} [Nonempty J] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : ∃ a : J → R, ¬ IsNormalizedWeight a := by
  refine ⟨fun _ ↦ (2 : R), fun h ↦ ?_⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact not_le_of_gt (one_lt_two (α := R)) (h j).2

/-- Over a strictly linearly ordered ring $R$, there exists an intercept failing
`IsNormalizedIntercept`. -/
lemma exists_not_isNormalizedIntercept {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : ∃ b : R, ¬ IsNormalizedIntercept b :=
  ⟨(2 : R), fun h ↦ not_le_of_gt (one_lt_two (α := R)) h.2⟩

section ProductBounds

variable {J R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- For normalized weight $a$ and sample $x$ over a linearly ordered ring $R$,
$-1 \le a_j x_j \le 1$. -/
lemma mul_bounds_of_normalized {a x : J → R} (ha : IsNormalizedWeight a)
    (hx : IsNormalizedSample x) (j : J) : -1 ≤ a j * x j ∧ a j * x j ≤ 1 := by
  have ⟨ha_lo, ha_hi⟩ := ha j
  have ⟨hx_lo, hx_hi⟩ := hx j
  refine ⟨?_, ?_⟩
  · calc
      (-1 : R) ≤ -x j := neg_le_neg hx_hi
      _ = (-1) * x j := by rw [neg_one_mul]
      _ ≤ a j * x j := mul_le_mul_of_nonneg_right ha_lo hx_lo
  · calc
      a j * x j ≤ 1 * x j := mul_le_mul_of_nonneg_right ha_hi hx_lo
      _ = x j := one_mul (x j)
      _ ≤ 1 := hx_hi

/-- For normalized weight $a$ and sample $x$ over a linearly ordered ring $R$,
$|a_j x_j| \le 1$. -/
lemma abs_mul_le_one_of_normalized {a x : J → R} (ha : IsNormalizedWeight a)
    (hx : IsNormalizedSample x) (j : J) : |a j * x j| ≤ 1 :=
  abs_le.mpr (mul_bounds_of_normalized ha hx j)

end ProductBounds

section HyperplaneBounds

variable {J R : Type*} [Fintype J] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Sharp uniform big-$M$ bound: for any normalized $(a, b, x)$ over a finite index type $J$ and
linearly ordered ring $R$, $|h(a, b, x)| \le M_{\mathrm{L}}(J) = |J| + 1$. -/
theorem abs_hyperplaneEval_le_bigMLeft {a x : J → R} {b : R} (ha : IsNormalizedWeight a)
    (hb : IsNormalizedIntercept b) (hx : IsNormalizedSample x) :
    |hyperplaneEval a b x| ≤ bigMLeft J := by
  rw [hyperplaneEval_apply, bigMLeft_def]
  have hsum : |∑ j : J, a j * x j| ≤ (Fintype.card J : R) := by
    calc
      |∑ j : J, a j * x j| ≤ ∑ j : J, |a j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, (1 : R) := Finset.sum_le_sum fun j _ ↦ abs_mul_le_one_of_normalized ha hx j
      _ = (Fintype.card J : R) := by simp
  calc
    |∑ j : J, a j * x j + b| ≤ |∑ j : J, a j * x j| + |b| := abs_add_le _ _
    _ ≤ (Fintype.card J : R) + 1 := add_le_add hsum (abs_le_one_of_isNormalizedIntercept hb)

/-- Upper half of the uniform big-$M$ bound: $h(a, b, x) \le M_{\mathrm{L}}(J)$. -/
lemma hyperplaneEval_le_bigMLeft {a x : J → R} {b : R} (ha : IsNormalizedWeight a)
    (hb : IsNormalizedIntercept b) (hx : IsNormalizedSample x) :
    hyperplaneEval a b x ≤ bigMLeft J :=
  (abs_le.mp (abs_hyperplaneEval_le_bigMLeft ha hb hx)).2

/-- Lower half of the uniform big-$M$ bound: $-M_{\mathrm{L}}(J) \le h(a, b, x)$. -/
lemma neg_bigMLeft_le_hyperplaneEval {a x : J → R} {b : R} (ha : IsNormalizedWeight a)
    (hb : IsNormalizedIntercept b) (hx : IsNormalizedSample x) :
    -bigMLeft J ≤ hyperplaneEval a b x :=
  (abs_le.mp (abs_hyperplaneEval_le_bigMLeft ha hb hx)).1

/-- Left-routing big-$M$ deactivation: when $q = 0$ and $(a, b, x)$ is normalized, the MILP
constraint $h(a, b, x) \le M_{\mathrm{L}}(J) (1 - q)$ holds automatically. -/
lemma bigMLeft_routing_of_eq_zero {a x : J → R} {b q : R} (ha : IsNormalizedWeight a)
    (hb : IsNormalizedIntercept b) (hx : IsNormalizedSample x) (hq : q = 0) :
    hyperplaneEval a b x ≤ bigMLeft J * (1 - q) := by
  rw [hq, sub_zero, mul_one]
  exact hyperplaneEval_le_bigMLeft ha hb hx

/-- Right-routing big-$M$ deactivation: when $q = 0$ and $(a, b, x)$ is normalized, the MILP
constraint $\varepsilon - M_{\mathrm{R}}(J, \varepsilon) (1 - q) \le h(a, b, x)$ holds
automatically. -/
lemma bigMRight_routing_of_eq_zero {a x : J → R} {b ε q : R} (ha : IsNormalizedWeight a)
    (hb : IsNormalizedIntercept b) (hx : IsNormalizedSample x) (hq : q = 0) :
    ε - bigMRight J ε * (1 - q) ≤ hyperplaneEval a b x := by
  rw [hq, sub_zero, mul_one, bigMRight_eq_bigMLeft_add, add_comm (bigMLeft J : R) ε,
    sub_add_cancel_left]
  exact neg_bigMLeft_le_hyperplaneEval ha hb hx

end HyperplaneBounds

/-- Upper sharpness witness for `abs_hyperplaneEval_le_bigMLeft`: setting $a_j = 1$, $b = 1$, and
$x_j = 1$ attains $h(a, b, x) = M_{\mathrm{L}}(J) = |J| + 1$. -/
theorem hyperplaneEval_eq_bigMLeft (J : Type*) [Fintype J] {R : Type*} [Semiring R] :
    hyperplaneEval (fun _ : J ↦ (1 : R)) (1 : R) (fun _ : J ↦ (1 : R)) = bigMLeft J := by
  simp [hyperplaneEval_apply, bigMLeft_def]

/-- Lower sharpness witness for `abs_hyperplaneEval_le_bigMLeft`: setting $a_j = -1$, $b = -1$,
and $x_j = 1$ attains $h(a, b, x) = -M_{\mathrm{L}}(J) = -(|J| + 1)$. -/
theorem hyperplaneEval_eq_neg_bigMLeft (J : Type*) [Fintype J] {R : Type*} [Ring R] :
    hyperplaneEval (fun _ : J ↦ (-1 : R)) (-1 : R) (fun _ : J ↦ (1 : R)) = -bigMLeft J := by
  simp [hyperplaneEval_apply, bigMLeft_def, add_comm]

section BigMActivation

variable {J R : Type*} [Fintype J] [Ring R] [LinearOrder R]

/-- Left-routing big-$M$ activation: when $q = 1$, the MILP constraint
$h(a, b, x) \le M_{\mathrm{L}}(J) (1 - q)$ is equivalent to $h(a, b, x) \le 0$. -/
lemma bigMLeft_routing_of_eq_one {a x : J → R} {b q : R} (hq : q = 1) :
    hyperplaneEval a b x ≤ bigMLeft J * (1 - q) ↔ hyperplaneEval a b x ≤ 0 := by
  rw [hq, sub_self, mul_zero]

/-- Right-routing big-$M$ activation: when $q = 1$, the MILP constraint
$\varepsilon - M_{\mathrm{R}}(J, \varepsilon) (1 - q) \le h(a, b, x)$ is equivalent to
$\varepsilon \le h(a, b, x)$. -/
lemma bigMRight_routing_of_eq_one {a x : J → R} {b ε q : R} (hq : q = 1) :
    ε - bigMRight J ε * (1 - q) ≤ hyperplaneEval a b x ↔ ε ≤ hyperplaneEval a b x := by
  rw [hq, sub_self, mul_zero, sub_zero]

/-- An active left-routing big-$M$ constraint ($q = 1$) forces single-step oblique routing at node
$t$ to branch to $\mathrm{left}(t)$. -/
theorem routeStep_eq_left_of_bigMLeft {a x : J → R} {b q : R} {t : ℕ}
    (hcon : hyperplaneEval a b x ≤ bigMLeft J * (1 - q)) (hq : q = 1) :
    routeStep a b t x = leftChild t :=
  routeStep_left ((bigMLeft_routing_of_eq_one hq).mp hcon)

/-- An active right-routing big-$M$ constraint ($q = 1$) with strictly positive margin
$0 < \varepsilon$ forces single-step oblique routing at node $t$ to branch to
$\mathrm{right}(t)$. -/
theorem routeStep_eq_right_of_bigMRight {a x : J → R} {b ε q : R} {t : ℕ}
    (hcon : ε - bigMRight J ε * (1 - q) ≤ hyperplaneEval a b x) (hq : q = 1) (hε : 0 < ε) :
    routeStep a b t x = rightChild t :=
  routeStep_right (hε.trans_le ((bigMRight_routing_of_eq_one hq).mp hcon))

end BigMActivation

section SparsityRingOrder

variable {R : Type*} [Ring R] [LinearOrder R]

/-- Sparsity linking predicate: weight $a \in R$ is compatible with sparsity indicator $s \in R$
when $-s \le a \le s$. -/
def IsSparsityCompatible (a s : R) : Prop :=
  -s ≤ a ∧ a ≤ s

/-- Definitional equality for `IsSparsityCompatible`. -/
lemma isSparsityCompatible_def (a s : R) : IsSparsityCompatible a s = (-s ≤ a ∧ a ≤ s) := rfl

/-- Characterization of `IsSparsityCompatible` by $-s \le a \le s$. -/
@[simp, grind =]
lemma isSparsityCompatible_iff (a s : R) : IsSparsityCompatible a s ↔ -s ≤ a ∧ a ≤ s := Iff.rfl

/-- A weight $a \in R$ is sparsity-compatible with $s = 0$ if and only if $a = 0$. -/
lemma isSparsityCompatible_zero_right_iff (a : R) : IsSparsityCompatible a (0 : R) ↔ a = 0 := by
  simp only [isSparsityCompatible_iff, neg_zero, le_antisymm_iff, and_comm]

/-- Binary indicator activation: if $a \ne 0$ is sparsity-compatible with a binary indicator
$s \in \{0, 1\}$, then $s = 1$. -/
theorem eq_one_of_isSparsityCompatible_of_ne_zero {a s : R} (h : IsSparsityCompatible a s)
    (hs : s = 0 ∨ s = 1) (ha : a ≠ 0) : s = 1 := by
  rcases hs with rfl | rfl
  · exact absurd ((isSparsityCompatible_zero_right_iff a).mp h) ha
  · rfl

end SparsityRingOrder

section SparsityOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Over a linearly ordered ring $R$, `IsSparsityCompatible a s` holds iff $|a| \le s$. -/
lemma isSparsityCompatible_iff_abs_le (a s : R) : IsSparsityCompatible a s ↔ |a| ≤ s :=
  abs_le.symm

/-- Negating the weight preserves sparsity compatibility over a linearly ordered ring $R$. -/
lemma isSparsityCompatible_neg_left {a s : R} (h : IsSparsityCompatible a s) :
    IsSparsityCompatible (-a) s :=
  ⟨neg_le_neg h.2, neg_le.mp h.1⟩

/-- Sparsity compatibility is invariant under weight negation over a linearly ordered ring $R$. -/
lemma isSparsityCompatible_neg_left_iff (a s : R) :
    IsSparsityCompatible (-a) s ↔ IsSparsityCompatible a s :=
  ⟨fun h ↦ by simpa using isSparsityCompatible_neg_left h, isSparsityCompatible_neg_left⟩

/-- Over a linearly ordered ring $R$, sparsity compatibility $-s \le a \le s$ forces $0 \le s$. -/
lemma nonneg_of_isSparsityCompatible {a s : R} (h : IsSparsityCompatible a s) : 0 ≤ s := by
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt (hlt.trans (neg_pos.mpr hlt)) (h.1.trans h.2)

/-- Coordinatewise sparsity compatibility with indicators bounded by $1$ implies weight
normalization. -/
theorem isNormalizedWeight_of_isSparsityCompatible_le_one {J : Type*} {a s : J → R}
    (h : ∀ j, IsSparsityCompatible (a j) (s j)) (hs : ∀ j, s j ≤ 1) : IsNormalizedWeight a :=
  fun j ↦ ⟨(neg_le_neg (hs j)).trans (h j).1, (h j).2.trans (hs j)⟩

/-- Sparsity compatibility with an indicator $d \le 1$ implies intercept normalization. -/
lemma isNormalizedIntercept_of_isSparsityCompatible_le_one {b d : R}
    (h : IsSparsityCompatible b d) (hd : d ≤ 1) : IsNormalizedIntercept b :=
  ⟨(neg_le_neg hd).trans h.1, h.2.trans hd⟩

/-- Every nonnegative element $a \ge 0$ in a linearly ordered ring $R$ is sparsity-compatible
with itself. -/
lemma isSparsityCompatible_self {a : R} (ha : 0 ≤ a) : IsSparsityCompatible a a :=
  ⟨(neg_nonpos.mpr ha).trans ha, le_rfl⟩

end SparsityOrderedRing

section SparsityStrictOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Active positive witness for `IsSparsityCompatible`: $a = 1 \ne 0$ with $s = 1$. -/
lemma exists_isSparsityCompatible : ∃ a s : R, a ≠ 0 ∧ IsSparsityCompatible a s :=
  ⟨1, 1, one_ne_zero, isSparsityCompatible_self zero_le_one⟩

/-- Negative witness for `IsSparsityCompatible`: $a = 1$ fails compatibility with $s = 0$. -/
lemma exists_not_isSparsityCompatible : ∃ a s : R, ¬ IsSparsityCompatible a s :=
  ⟨1, 0, fun h ↦ one_ne_zero ((isSparsityCompatible_zero_right_iff (1 : R)).mp h)⟩

end SparsityStrictOrderedRing

section BinaryMismatchLossField

variable {K : Type*} [Field K]

/-- Linearized binary classification mismatch loss
$\ell_{\mathrm{bin}}(\hat{y}, y) = \frac{1}{2} \hat{y} (\hat{y} - y)$ over a field $K$. On binary
labels $\hat{y}, y \in \{-1, 1\}$ over an ordered field, this reproduces the exact $0$-$1$
misclassification indicator while remaining affine in the prediction $y$. -/
def binaryMismatchLoss (yHat yPred : K) : K :=
  (1 / 2 : K) * yHat * (yHat - yPred)

/-- Definitional equality for `binaryMismatchLoss`. -/
lemma binaryMismatchLoss_def :
    (binaryMismatchLoss : K → K → K) = fun yHat yPred ↦ (1 / 2 : K) * yHat * (yHat - yPred) :=
  rfl

/-- Unfolding formula for `binaryMismatchLoss`. -/
@[grind =]
lemma binaryMismatchLoss_apply (yHat yPred : K) :
    binaryMismatchLoss yHat yPred = (1 / 2 : K) * yHat * (yHat - yPred) :=
  rfl

/-- Matching prediction and target always incurs zero mismatch loss. -/
@[simp]
lemma binaryMismatchLoss_eq_zero_of_eq (y : K) : binaryMismatchLoss y y = 0 := by
  rw [binaryMismatchLoss_apply, sub_self, mul_zero]

/-- Equal positive binary labels incur zero mismatch loss. -/
lemma binaryMismatchLoss_one_one : binaryMismatchLoss (1 : K) 1 = 0 :=
  binaryMismatchLoss_eq_zero_of_eq 1

/-- Equal negative binary labels incur zero mismatch loss. -/
lemma binaryMismatchLoss_neg_one_neg_one : binaryMismatchLoss (-1 : K) (-1) = 0 :=
  binaryMismatchLoss_eq_zero_of_eq (-1)

/-- Non-triviality separation: over any field $K$, `binaryMismatchLoss 1 1 ≠ 1`. -/
lemma binaryMismatchLoss_one_one_ne_one : binaryMismatchLoss (1 : K) 1 ≠ 1 := by
  rw [binaryMismatchLoss_one_one]
  exact zero_ne_one

/-- Predicting $0$ against any binary target $\hat{y} \in \{-1, 1\}$ incurs loss $1 / 2$. -/
lemma binaryMismatchLoss_eq_half_of_zero {yHat : K} (hyHat : yHat = -1 ∨ yHat = 1) :
    binaryMismatchLoss yHat 0 = 1 / 2 := by
  rw [binaryMismatchLoss_apply]
  rcases hyHat with rfl | rfl <;> ring

/-- Symmetry of `binaryMismatchLoss` whenever $\hat{y}^2 = y^2$. -/
lemma binaryMismatchLoss_comm_of_sq_eq {yHat yPred : K} (h : yHat ^ 2 = yPred ^ 2) :
    binaryMismatchLoss yHat yPred = binaryMismatchLoss yPred yHat := by
  rw [binaryMismatchLoss_apply, binaryMismatchLoss_apply]
  calc
    (1 / 2 : K) * yHat * (yHat - yPred) = (1 / 2 : K) * (yHat ^ 2 - yHat * yPred) := by ring
    _ = (1 / 2 : K) * (yPred ^ 2 - yHat * yPred) := by rw [h]
    _ = (1 / 2 : K) * yPred * (yPred - yHat) := by ring

/-- Symmetry of `binaryMismatchLoss` on binary labels $\hat{y}, y \in \{-1, 1\}$. -/
lemma binaryMismatchLoss_comm {yHat yPred : K} (hyHat : yHat = -1 ∨ yHat = 1)
    (hyPred : yPred = -1 ∨ yPred = 1) :
    binaryMismatchLoss yHat yPred = binaryMismatchLoss yPred yHat := by
  apply binaryMismatchLoss_comm_of_sq_eq
  rcases hyHat with rfl | rfl <;> rcases hyPred with rfl | rfl <;> ring

end BinaryMismatchLossField

section BinaryMismatchLossOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a linearly ordered field $K$, misclassifying $-1$ as $1$ incurs mismatch loss $1$. -/
@[simp]
lemma binaryMismatchLoss_neg_one_one : binaryMismatchLoss (-1 : K) 1 = 1 := by
  rw [binaryMismatchLoss_apply]
  calc
    (1 / 2 : K) * (-1) * (-1 - 1) = (1 / 2 : K) * 2 := by ring
    _ = 1 := one_div_mul_cancel two_ne_zero

/-- Over a linearly ordered field $K$, misclassifying $1$ as $-1$ incurs mismatch loss $1$. -/
@[simp]
lemma binaryMismatchLoss_one_neg_one : binaryMismatchLoss (1 : K) (-1) = 1 := by
  rw [binaryMismatchLoss_apply]
  calc
    (1 / 2 : K) * 1 * (1 - -1) = (1 / 2 : K) * 2 := by ring
    _ = 1 := one_div_mul_cancel two_ne_zero

/-- Exact $0$-$1$ classification loss characterization: for binary labels
$\hat{y}, y \in \{-1, 1\}$ over a linearly ordered field $K$,
$\ell_{\mathrm{bin}}(\hat{y}, y)$ equals $0$ if $\hat{y} = y$ and $1$ otherwise. -/
theorem binaryMismatchLoss_eq_ite {yHat yPred : K} (hyHat : yHat = -1 ∨ yHat = 1)
    (hyPred : yPred = -1 ∨ yPred = 1) :
    binaryMismatchLoss yHat yPred = if yHat = yPred then 0 else 1 := by
  have hne : (-1 : K) ≠ 1 := (neg_one_lt_zero.trans zero_lt_one).ne
  rcases hyHat with rfl | rfl <;> rcases hyPred with rfl | rfl <;> simp [hne, hne.symm]

/-- LP-relaxation lower bound: for any binary target $\hat{y} \in \{-1, 1\}$ and relaxed
prediction $y \in [-1, 1]$, the linearized mismatch loss is nonnegative. -/
theorem binaryMismatchLoss_nonneg_of_mem_Icc {yHat yPred : K} (hyHat : yHat = -1 ∨ yHat = 1)
    (hyPred : yPred ∈ Set.Icc (-1 : K) 1) : 0 ≤ binaryMismatchLoss yHat yPred := by
  rw [binaryMismatchLoss_apply]
  rcases hyHat with rfl | rfl <;> linarith [hyPred.1, hyPred.2]

/-- LP-relaxation upper bound: for any binary target $\hat{y} \in \{-1, 1\}$ and relaxed
prediction $y \in [-1, 1]$, the linearized mismatch loss is at most $1$. -/
theorem binaryMismatchLoss_le_one_of_mem_Icc {yHat yPred : K} (hyHat : yHat = -1 ∨ yHat = 1)
    (hyPred : yPred ∈ Set.Icc (-1 : K) 1) : binaryMismatchLoss yHat yPred ≤ 1 := by
  rw [binaryMismatchLoss_apply]
  rcases hyHat with rfl | rfl <;> linarith [hyPred.1, hyPred.2]

/-- Zero-loss characterization: for any nonzero target $\hat{y} \ne 0$ over a linearly ordered
field $K$, $\ell_{\mathrm{bin}}(\hat{y}, y) = 0$ if and only if $y = \hat{y}$. -/
theorem binaryMismatchLoss_eq_zero_iff {yHat yPred : K} (hyHat : yHat ≠ 0) :
    binaryMismatchLoss yHat yPred = 0 ↔ yPred = yHat := by
  rw [binaryMismatchLoss_apply]
  have hhalf : (1 / 2 : K) ≠ 0 := one_div_ne_zero two_ne_zero
  simp only [mul_eq_zero, hhalf, false_or, hyHat, sub_eq_zero]
  exact eq_comm

/-- Nonpositive-loss characterization on the LP relaxation $[-1, 1]$: for a binary target
$\hat{y} \in \{-1, 1\}$ and relaxed prediction $y \in [-1, 1]$,
$\ell_{\mathrm{bin}}(\hat{y}, y) \le 0$ if and only if $y = \hat{y}$. -/
theorem binaryMismatchLoss_nonpos_iff_of_mem_Icc {yHat yPred : K} (hyHat : yHat = -1 ∨ yHat = 1)
    (hyPred : yPred ∈ Set.Icc (-1 : K) 1) :
    binaryMismatchLoss yHat yPred ≤ 0 ↔ yPred = yHat := by
  have hne : yHat ≠ 0 := by rcases hyHat with rfl | rfl <;> simp
  refine ⟨fun hle ↦ (binaryMismatchLoss_eq_zero_iff hne).mp
    (le_antisymm hle (binaryMismatchLoss_nonneg_of_mem_Icc hyHat hyPred)), ?_⟩
  rintro rfl
  simp

/-- Unit-loss characterization: for a binary target $\hat{y} \in \{-1, 1\}$ over a linearly ordered
field $K$, $\ell_{\mathrm{bin}}(\hat{y}, y) = 1$ if and only if $y = -\hat{y}$. -/
theorem binaryMismatchLoss_eq_one_iff {yHat yPred : K} (hyHat : yHat = -1 ∨ yHat = 1) :
    binaryMismatchLoss yHat yPred = 1 ↔ yPred = -yHat := by
  rw [binaryMismatchLoss_apply]
  rcases hyHat with rfl | rfl <;> constructor <;> intro h <;> linarith

end BinaryMismatchLossOrderedField

end BinaryDecisionTree
