module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Division-Free Barycenter Variance Identity and Strict Convexity Sphere Rigidity

This module develops the division-free Euclidean quadratic algebra on the integer lattice
`Fin d → ℤ` (together with its canonical lift from the nonnegative grid `Fin d → ℕ`) that
underpins Behrend's progression-free sphere construction (1946) and Ruzsa's convex linear
relation theory (1993, §2).

Working strictly over `ℤ` without rational division, we formalize:

1. **Quadratic norm, bilinear inner product, and squared distance (`baryNormSq`, `baryInner`,
   `baryDistSq`, `natToIntVec`)**: algebraic unfolding and `@[scoped simp]` rules, symmetry,
   bilinearity, translation invariance, positive definiteness (`baryNormSq_eq_zero_iff`,
   `baryDistSq_eq_zero_iff`), polarization (`baryDistSq_eq_normSq_sub_two_inner`), the
   parallelogram law (`baryNormSq_parallelogram`), and the Lagrange–Cauchy–Schwarz identity and
   inequality (`two_mul_baryNormSq_mul_sub_sq_baryInner`, `sq_baryInner_le_baryNormSq_mul`).
2. **Division-free weighted barycenters and Huygens–Steiner identities (`baryWeightSum`,
   `IsWeightedBarycenter`)**: coordinatewise, vector-sum, and centered-orthogonality
   characterizations, uniqueness under nonzero total weight, the general division-free
   Huygens–Steiner identity `huygens_steiner_baryDistSq` at an arbitrary anchor `z`, the exact
   barycenter variance identity `barycenter_variance_eq` (at `z = 0`), discrete Jensen
   convexity, and the pairwise Lagrange variance formula `lagrange_pairwise_baryDistSq`.
3. **Strict convexity sphere and ball-vs-exterior rigidity**:
   `eq_anchor_of_isWeightedBarycenter_ball_ext` proving that a positive-weight barycenter of
   points in `{x | baryNormSq x ≤ R}` lying in `{y | R ≤ baryNormSq y}` forces `x i = y` for
   every `i`, its sphere specialization `eq_anchor_of_isWeightedBarycenter_sphere` and
   `pairwise_eq_of_isWeightedBarycenter_sphere`, strict interior norm drop, and
   additive-combinatorial exclusions for midpoints / 3-APs, two-weight Ruzsa stars, and
   equal-weight `Fin k` averages on both `Fin d → ℤ` and `Fin d → ℕ`.
4. **Concrete witnesses and hypothesis-sharpness constructions**: explicit `0`-axiom evaluations
   exhibiting strict interior norm drop (`![2, 0]` and `![0, 2]` on `R = 4` with midpoint
   `![1, 1]` of squared norm `2 < 4`), a four-dimensional sphere `R = 2` signed-weight witness
   (`w = ![1, 1, -1]` of positive sum `1`) proving that pointwise weight positivity `0 < w i` is
   indispensable, and a ball witness proving that the exterior bound `R ≤ baryNormSq y` is
   indispensable.

## Main declarations

* `Additive.ConvexShell.BarycenterVariance.baryNormSq`,
  `Additive.ConvexShell.BarycenterVariance.baryInner`,
  `Additive.ConvexShell.BarycenterVariance.baryDistSq`,
  `Additive.ConvexShell.BarycenterVariance.natToIntVec`: quadratic form, bilinear inner product,
  squared Euclidean distance on `Fin d → ℤ`, and coordinatewise lift from `Fin d → ℕ`.
* `Additive.ConvexShell.BarycenterVariance.baryNormSq_eq_zero_iff`,
  `Additive.ConvexShell.BarycenterVariance.baryDistSq_eq_zero_iff`,
  `Additive.ConvexShell.BarycenterVariance.baryDistSq_eq_normSq_sub_two_inner`,
  `Additive.ConvexShell.BarycenterVariance.baryNormSq_parallelogram`: definiteness, polarization,
  and parallelogram identity.
* `Additive.ConvexShell.BarycenterVariance.baryWeightSum`,
  `Additive.ConvexShell.BarycenterVariance.IsWeightedBarycenter`,
  `Additive.ConvexShell.BarycenterVariance.huygens_steiner_baryDistSq`,
  `Additive.ConvexShell.BarycenterVariance.barycenter_variance_eq`,
  `Additive.ConvexShell.BarycenterVariance.lagrange_pairwise_baryDistSq`: division-free weighted
  barycenter predicate, Huygens–Steiner identity, exact variance formula, and pairwise Lagrange
  variance identity.
* `Additive.ConvexShell.BarycenterVariance.eq_anchor_of_isWeightedBarycenter_ball_ext`,
  `Additive.ConvexShell.BarycenterVariance.eq_anchor_of_isWeightedBarycenter_sphere`,
  `Additive.ConvexShell.BarycenterVariance.eq_of_add_eq_two_smul_sphere`,
  `Additive.ConvexShell.BarycenterVariance.eq_of_two_weight_smul_sphere`,
  `Additive.ConvexShell.BarycenterVariance.eq_anchor_of_sum_eq_nsmul_sphere`,
  `Additive.ConvexShell.BarycenterVariance.nat_eq_of_add_eq_two_smul_sphere`,
  `Additive.ConvexShell.BarycenterVariance.nat_eq_of_two_weight_smul_sphere`,
  `Additive.ConvexShell.BarycenterVariance.nat_eq_anchor_of_sum_eq_nsmul_sphere`: ball-vs-exterior
  and sphere rigidity theorems and Behrend/Ruzsa exclusion corollaries.
* `Additive.ConvexShell.BarycenterVariance.midpoint_interior_norm_drop_witness`,
  `Additive.ConvexShell.BarycenterVariance.exists_signed_weights_sphere_sharpness`,
  `Additive.ConvexShell.BarycenterVariance.ball_without_ext_bound_sharpness`: concrete `0`-axiom
  witnesses and hypothesis-sharpness theorems.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.ConvexShell.BarycenterVariance

/-! ### 1. Quadratic Norm, Bilinear Inner Product, Squared Distance, and Nat Lift -/

section QuadraticForms

/-- Euclidean squared norm `∑ j, x j ^ 2` of an integer vector `x : Fin d → ℤ`. -/
def baryNormSq {d : ℕ} (x : Fin d → ℤ) : ℤ := ∑ j : Fin d, x j ^ 2

/-- Definitional unfolding of `baryNormSq`. -/
lemma baryNormSq_def {d : ℕ} (x : Fin d → ℤ) : baryNormSq x = ∑ j : Fin d, x j ^ 2 := rfl

/-- Standard symmetric bilinear inner product `∑ j, x j * y j` on `Fin d → ℤ`. -/
def baryInner {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ j : Fin d, x j * y j

/-- Definitional unfolding of `baryInner`. -/
lemma baryInner_def {d : ℕ} (x y : Fin d → ℤ) : baryInner x y = ∑ j : Fin d, x j * y j := rfl

/-- Squared Euclidean distance `∑ j, (x j - y j) ^ 2` between `x` and `y` in `Fin d → ℤ`. -/
def baryDistSq {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ j : Fin d, (x j - y j) ^ 2

/-- Definitional unfolding of `baryDistSq`. -/
lemma baryDistSq_def {d : ℕ} (x y : Fin d → ℤ) :
    baryDistSq x y = ∑ j : Fin d, (x j - y j) ^ 2 := rfl

/-- Coordinatewise canonical embedding of the nonnegative grid `Fin d → ℕ` into `Fin d → ℤ`. -/
def natToIntVec {d : ℕ} (v : Fin d → ℕ) : Fin d → ℤ := fun j ↦ (v j : ℤ)

/-- Definitional unfolding of `natToIntVec`. -/
lemma natToIntVec_def {d : ℕ} (v : Fin d → ℕ) : natToIntVec v = fun j ↦ (v j : ℤ) := rfl

/-- Coordinate evaluation of `natToIntVec`. -/
@[scoped simp] lemma natToIntVec_apply {d : ℕ} (v : Fin d → ℕ) (j : Fin d) :
    natToIntVec v j = (v j : ℤ) := rfl

/-- `natToIntVec` maps the zero vector in `Fin d → ℕ` to the zero vector in `Fin d → ℤ`. -/
@[scoped simp] lemma natToIntVec_zero {d : ℕ} : natToIntVec (0 : Fin d → ℕ) = 0 := by
  funext j
  simp [natToIntVec]

/-- `natToIntVec` preserves vector addition. -/
lemma natToIntVec_add {d : ℕ} (u v : Fin d → ℕ) :
    natToIntVec (u + v) = natToIntVec u + natToIntVec v := by
  funext j
  simp [natToIntVec]

/-- `natToIntVec` intertwines `ℕ`-scalar multiplication with `ℤ`-scalar multiplication. -/
lemma natToIntVec_nsmul {d : ℕ} (c : ℕ) (v : Fin d → ℕ) :
    natToIntVec (c • v) = (c : ℤ) • natToIntVec v := by
  funext j
  simp [natToIntVec]

/-- `natToIntVec` commutes with finite sums of nonnegative integer vectors. -/
lemma natToIntVec_sum {ι : Type*} [Fintype ι] {d : ℕ} (f : ι → Fin d → ℕ) :
    natToIntVec (∑ i : ι, f i) = ∑ i : ι, natToIntVec (f i) := by
  funext j
  simp [natToIntVec]

/-- Coordinatewise casting `natToIntVec` is injective on `Fin d → ℕ`. -/
lemma natToIntVec_injective {d : ℕ} : Function.Injective (@natToIntVec d) := by
  intro u v huv
  funext j
  exact Nat.cast_injective (congr_fun huv j)

/-- Equality of lifted vectors `natToIntVec u = natToIntVec v` characterizes `u = v`. -/
@[scoped simp] lemma natToIntVec_inj {d : ℕ} {u v : Fin d → ℕ} :
    natToIntVec u = natToIntVec v ↔ u = v :=
  natToIntVec_injective.eq_iff

/-- The squared Euclidean norm of the zero vector vanishes. -/
@[scoped simp] lemma baryNormSq_zero {d : ℕ} : baryNormSq (0 : Fin d → ℤ) = 0 := by
  simp [baryNormSq]

/-- Inner product with `0` on the left vanishes. -/
@[scoped simp] lemma baryInner_zero_left {d : ℕ} (y : Fin d → ℤ) : baryInner 0 y = 0 := by
  simp [baryInner]

/-- Inner product with `0` on the right vanishes. -/
@[scoped simp] lemma baryInner_zero_right {d : ℕ} (x : Fin d → ℤ) : baryInner x 0 = 0 := by
  simp [baryInner]

/-- Self-inner product `baryInner x x` coincides with `baryNormSq x`. -/
@[scoped simp] lemma baryInner_self {d : ℕ} (x : Fin d → ℤ) : baryInner x x = baryNormSq x := by
  simp only [baryInner, baryNormSq, sq]

/-- Squared distance from any vector to itself is zero. -/
@[scoped simp] lemma baryDistSq_self {d : ℕ} (x : Fin d → ℤ) : baryDistSq x x = 0 := by
  simp [baryDistSq]

/-- Squared distance from `x` to the origin equals `baryNormSq x`. -/
@[scoped simp] lemma baryDistSq_zero_right {d : ℕ} (x : Fin d → ℤ) :
    baryDistSq x 0 = baryNormSq x := by
  simp [baryDistSq, baryNormSq]

/-- Squared distance from the origin to `y` equals `baryNormSq y`. -/
@[scoped simp] lemma baryDistSq_zero_left {d : ℕ} (y : Fin d → ℤ) :
    baryDistSq 0 y = baryNormSq y := by
  simp [baryDistSq, baryNormSq]

/-- `baryNormSq` on a lifted nonnegative vector equals the cast of `∑ j, v j ^ 2`. -/
@[scoped simp] lemma baryNormSq_natToIntVec {d : ℕ} (v : Fin d → ℕ) :
    baryNormSq (natToIntVec v) = ((∑ j : Fin d, v j ^ 2 : ℕ) : ℤ) := by
  simp [baryNormSq, natToIntVec]

/-- Lifting `∑ j, v j ^ 2 = R` from `Fin d → ℕ` to `baryNormSq (natToIntVec v) = (R : ℤ)`. -/
lemma baryNormSq_natToIntVec_of_sum_eq {d R : ℕ} {v : Fin d → ℕ}
    (hv : ∑ j : Fin d, v j ^ 2 = R) : baryNormSq (natToIntVec v) = (R : ℤ) := by
  rw [baryNormSq_natToIntVec, hv]

/-- `baryInner` on lifted nonnegative vectors equals the cast of `∑ j, u j * v j`. -/
lemma baryInner_natToIntVec {d : ℕ} (u v : Fin d → ℕ) :
    baryInner (natToIntVec u) (natToIntVec v) = ((∑ j : Fin d, u j * v j : ℕ) : ℤ) := by
  simp [baryInner, natToIntVec]

/-- `baryNormSq` is invariant under negation. -/
@[scoped simp] lemma baryNormSq_neg {d : ℕ} (x : Fin d → ℤ) : baryNormSq (-x) = baryNormSq x := by
  simp [baryNormSq]

/-- `baryNormSq` is homogeneous of degree `2` under `ℤ`-scalar multiplication. -/
lemma baryNormSq_smul {d : ℕ} (c : ℤ) (x : Fin d → ℤ) :
    baryNormSq (c • x) = c ^ 2 * baryNormSq x := by
  rw [baryNormSq_def, baryNormSq_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `baryNormSq` is invariant under coordinate permutations `Fin d₁ ≃ Fin d₂`. -/
lemma baryNormSq_reindex {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (x : Fin d₂ → ℤ) :
    baryNormSq (x ∘ e) = baryNormSq x :=
  Equiv.sum_comp e fun j ↦ x j ^ 2

/-- Symmetry of the bilinear inner product `baryInner`. -/
lemma baryInner_comm {d : ℕ} (x y : Fin d → ℤ) : baryInner x y = baryInner y x := by
  rw [baryInner_def, baryInner_def]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- Negation in the first argument of `baryInner`. -/
@[scoped simp] lemma baryInner_neg_left {d : ℕ} (x y : Fin d → ℤ) :
    baryInner (-x) y = -baryInner x y := by
  simp [baryInner, sum_neg_distrib]

/-- Negation in the second argument of `baryInner`. -/
@[scoped simp] lemma baryInner_neg_right {d : ℕ} (x y : Fin d → ℤ) :
    baryInner x (-y) = -baryInner x y := by
  simp [baryInner, sum_neg_distrib]

/-- Additivity of `baryInner` in its first argument. -/
lemma baryInner_add_left {d : ℕ} (x₁ x₂ y : Fin d → ℤ) :
    baryInner (x₁ + x₂) y = baryInner x₁ y + baryInner x₂ y := by
  rw [baryInner_def, baryInner_def, baryInner_def, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Additivity of `baryInner` in its second argument. -/
lemma baryInner_add_right {d : ℕ} (x y₁ y₂ : Fin d → ℤ) :
    baryInner x (y₁ + y₂) = baryInner x y₁ + baryInner x y₂ := by
  rw [baryInner_comm, baryInner_add_left, baryInner_comm y₁ x, baryInner_comm y₂ x]

/-- Subtraction in the first argument of `baryInner`. -/
lemma baryInner_sub_left {d : ℕ} (x₁ x₂ y : Fin d → ℤ) :
    baryInner (x₁ - x₂) y = baryInner x₁ y - baryInner x₂ y := by
  rw [sub_eq_add_neg, baryInner_add_left, baryInner_neg_left, sub_eq_add_neg]

/-- Subtraction in the second argument of `baryInner`. -/
lemma baryInner_sub_right {d : ℕ} (x y₁ y₂ : Fin d → ℤ) :
    baryInner x (y₁ - y₂) = baryInner x y₁ - baryInner x y₂ := by
  rw [sub_eq_add_neg, baryInner_add_right, baryInner_neg_right, sub_eq_add_neg]

/-- Homogeneity of `baryInner` in its first argument. -/
lemma baryInner_smul_left {d : ℕ} (c : ℤ) (x y : Fin d → ℤ) :
    baryInner (c • x) y = c * baryInner x y := by
  rw [baryInner_def, baryInner_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogeneity of `baryInner` in its second argument. -/
lemma baryInner_smul_right {d : ℕ} (c : ℤ) (x y : Fin d → ℤ) :
    baryInner x (c • y) = c * baryInner x y := by
  rw [baryInner_comm, baryInner_smul_left, baryInner_comm]

/-- Finite-sum linearity of `baryInner` in its first argument. -/
lemma baryInner_sum_left {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → Fin d → ℤ) (y : Fin d → ℤ) :
    baryInner (∑ i : ι, f i) y = ∑ i : ι, baryInner (f i) y := by
  rw [baryInner_def]
  simp_rw [Finset.sum_apply, sum_mul]
  rw [sum_comm]
  rfl

/-- Finite-sum linearity of `baryInner` in its second argument. -/
lemma baryInner_sum_right {ι : Type*} [Fintype ι] {d : ℕ}
    (x : Fin d → ℤ) (g : ι → Fin d → ℤ) :
    baryInner x (∑ i : ι, g i) = ∑ i : ι, baryInner x (g i) := by
  rw [baryInner_comm, baryInner_sum_left]
  exact sum_congr rfl fun i _ ↦ baryInner_comm (g i) x

/-- `baryDistSq x y` equals the squared norm `baryNormSq (x - y)` of the difference. -/
lemma baryDistSq_eq_baryNormSq_sub {d : ℕ} (x y : Fin d → ℤ) :
    baryDistSq x y = baryNormSq (x - y) := rfl

/-- Symmetry of the squared Euclidean distance `baryDistSq`. -/
lemma baryDistSq_comm {d : ℕ} (x y : Fin d → ℤ) : baryDistSq x y = baryDistSq y x := by
  rw [baryDistSq_def, baryDistSq_def]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- Simultaneous negation preserves `baryDistSq`. -/
lemma baryDistSq_neg_neg {d : ℕ} (x y : Fin d → ℤ) : baryDistSq (-x) (-y) = baryDistSq x y := by
  rw [baryDistSq_def, baryDistSq_def]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Right translation invariance of `baryDistSq`. -/
lemma baryDistSq_add_right {d : ℕ} (x y t : Fin d → ℤ) :
    baryDistSq (x + t) (y + t) = baryDistSq x y := by
  rw [baryDistSq_def, baryDistSq_def]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Left translation invariance of `baryDistSq`. -/
lemma baryDistSq_add_left {d : ℕ} (t x y : Fin d → ℤ) :
    baryDistSq (t + x) (t + y) = baryDistSq x y := by
  rw [add_comm t x, add_comm t y]
  exact baryDistSq_add_right x y t

/-- Subtraction translation invariance of `baryDistSq`. -/
lemma baryDistSq_sub_right {d : ℕ} (x y t : Fin d → ℤ) :
    baryDistSq (x - t) (y - t) = baryDistSq x y := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact baryDistSq_add_right x y (-t)

/-- `baryDistSq` scales by `c ^ 2` under simultaneous scalar multiplication by `c : ℤ`. -/
lemma baryDistSq_smul {d : ℕ} (c : ℤ) (x y : Fin d → ℤ) :
    baryDistSq (c • x) (c • y) = c ^ 2 * baryDistSq x y := by
  rw [baryDistSq_eq_baryNormSq_sub, ← smul_sub, baryNormSq_smul, ← baryDistSq_eq_baryNormSq_sub]

end QuadraticForms

/-! ### 2. Definiteness, Polarization, Parallelogram Identity, and Cauchy–Schwarz -/

section DefinitenessAndParallelogram

/-- Every single squared coordinate `x j ^ 2` is bounded above by `baryNormSq x`. -/
lemma sq_apply_le_baryNormSq {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    x j ^ 2 ≤ baryNormSq x :=
  single_le_sum (fun k _ ↦ sq_nonneg (x k)) (mem_univ j)

/-- Every single squared coordinate difference `(x j - y j) ^ 2` is bounded by `baryDistSq x y`. -/
lemma sq_sub_le_baryDistSq {d : ℕ} (x y : Fin d → ℤ) (j : Fin d) :
    (x j - y j) ^ 2 ≤ baryDistSq x y :=
  sq_apply_le_baryNormSq (x - y) j

/-- Nonnegativity of the squared Euclidean norm `baryNormSq`. -/
lemma baryNormSq_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ baryNormSq x :=
  sum_nonneg fun j _ ↦ sq_nonneg (x j)

/-- Nonnegativity of the squared Euclidean distance `baryDistSq`. -/
lemma baryDistSq_nonneg {d : ℕ} (x y : Fin d → ℤ) : 0 ≤ baryDistSq x y :=
  sum_nonneg fun j _ ↦ sq_nonneg (x j - y j)

/-- Positive definiteness of `baryNormSq`: `baryNormSq x = 0` if and only if `x = 0`. -/
theorem baryNormSq_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} :
    baryNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    funext j
    have hj : x j ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k)).mp hx j (mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    exact baryNormSq_zero

/-- Strict positivity of `baryNormSq`: `0 < baryNormSq x` if and only if `x ≠ 0`. -/
lemma baryNormSq_pos_iff {d : ℕ} {x : Fin d → ℤ} : 0 < baryNormSq x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (baryNormSq_nonneg x), ne_comm, Ne, baryNormSq_eq_zero_iff]

/-- Definiteness of `baryDistSq`: `baryDistSq x y = 0` if and only if `x = y`. -/
theorem baryDistSq_eq_zero_iff {d : ℕ} {x y : Fin d → ℤ} :
    baryDistSq x y = 0 ↔ x = y := by
  rw [baryDistSq_eq_baryNormSq_sub, baryNormSq_eq_zero_iff, sub_eq_zero]

/-- Strict positivity of `baryDistSq`: `0 < baryDistSq x y` if and only if `x ≠ y`. -/
lemma baryDistSq_pos_iff {d : ℕ} {x y : Fin d → ℤ} : 0 < baryDistSq x y ↔ x ≠ y := by
  rw [baryDistSq_eq_baryNormSq_sub, baryNormSq_pos_iff, Ne, sub_eq_zero]

/-- Binomial expansion of `baryNormSq (x + y)` in terms of `baryInner x y`. -/
theorem baryNormSq_add {d : ℕ} (x y : Fin d → ℤ) :
    baryNormSq (x + y) = baryNormSq x + 2 * baryInner x y + baryNormSq y := by
  rw [baryNormSq_def, baryNormSq_def, baryNormSq_def, baryInner_def, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Binomial expansion of `baryNormSq (x - y)` in terms of `baryInner x y`. -/
theorem baryNormSq_sub {d : ℕ} (x y : Fin d → ℤ) :
    baryNormSq (x - y) = baryNormSq x - 2 * baryInner x y + baryNormSq y := by
  rw [sub_eq_add_neg, baryNormSq_add, baryInner_neg_right, baryNormSq_neg]
  ring

/-- Polarization expansion `baryDistSq x y = baryNormSq x - 2 * baryInner x y + baryNormSq y`. -/
theorem baryDistSq_eq_normSq_sub_two_inner {d : ℕ} (x y : Fin d → ℤ) :
    baryDistSq x y = baryNormSq x - 2 * baryInner x y + baryNormSq y :=
  baryNormSq_sub x y

/-- Polarization identity expressing `2 * baryInner x y` via squared norms and `baryDistSq`. -/
lemma two_mul_baryInner_eq {d : ℕ} (x y : Fin d → ℤ) :
    2 * baryInner x y = baryNormSq x + baryNormSq y - baryDistSq x y := by
  have h := baryDistSq_eq_normSq_sub_two_inner x y
  linarith

/-- Symmetric polarization identity
`4 * baryInner x y = baryNormSq (x + y) - baryNormSq (x - y)`. -/
lemma four_mul_baryInner_eq {d : ℕ} (x y : Fin d → ℤ) :
    4 * baryInner x y = baryNormSq (x + y) - baryNormSq (x - y) := by
  have h₁ := baryNormSq_add x y
  have h₂ := baryNormSq_sub x y
  linarith

/-- **Parallelogram Identity** on `Fin d → ℤ`:
`baryNormSq (x + y) + baryNormSq (x - y) = 2 * baryNormSq x + 2 * baryNormSq y`. -/
theorem baryNormSq_parallelogram {d : ℕ} (x y : Fin d → ℤ) :
    baryNormSq (x + y) + baryNormSq (x - y) = 2 * baryNormSq x + 2 * baryNormSq y := by
  rw [baryNormSq_add, baryNormSq_sub]
  ring

/-- Three-point quadratic shift expansion of `baryDistSq x z` through an intermediate point `y`. -/
theorem baryDistSq_shift_decomp {d : ℕ} (x y z : Fin d → ℤ) :
    baryDistSq x z = baryDistSq x y + baryDistSq y z + 2 * baryInner (x - y) (y - z) := by
  have hsplit : x - z = (x - y) + (y - z) := by module
  rw [baryDistSq_eq_baryNormSq_sub x z, hsplit, baryNormSq_add, ← baryDistSq_eq_baryNormSq_sub,
    ← baryDistSq_eq_baryNormSq_sub]
  ring

/-- Midpoint deficit identity from the parallelogram law: whenever `x + z = 2 • y`,
`4 * baryNormSq y + baryDistSq x z = 2 * baryNormSq x + 2 * baryNormSq z`. -/
theorem four_mul_baryNormSq_of_add_eq_two_smul {d : ℕ} {x y z : Fin d → ℤ}
    (hmid : x + z = 2 • y) :
    4 * baryNormSq y + baryDistSq x z = 2 * baryNormSq x + 2 * baryNormSq z := by
  have hpar := baryNormSq_parallelogram x z
  have htwo : (2 : ℕ) • y = (2 : ℤ) • y := by module
  rw [hmid, htwo, baryNormSq_smul, ← baryDistSq_eq_baryNormSq_sub] at hpar
  linarith

/-- **Division-Free Lagrange Identity** on `Fin d → ℤ`:
`2 * (baryNormSq x * baryNormSq y - baryInner x y ^ 2)` equals the sum of all squared `2 × 2`
wedge minors `(x j * y k - x k * y j) ^ 2`. -/
theorem two_mul_baryNormSq_mul_sub_sq_baryInner {d : ℕ} (x y : Fin d → ℤ) :
    2 * (baryNormSq x * baryNormSq y - baryInner x y ^ 2) =
      ∑ j : Fin d, ∑ k : Fin d, (x j * y k - x k * y j) ^ 2 := by
  have hterm : ∀ j k : Fin d,
      (x j * y k - x k * y j) ^ 2 =
        x j ^ 2 * y k ^ 2 + x k ^ 2 * y j ^ 2 - 2 * ((x j * y j) * (x k * y k)) := by
    intro j k
    ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib]
  have hsum1 : ∑ j : Fin d, ∑ k : Fin d, x j ^ 2 * y k ^ 2 = baryNormSq x * baryNormSq y := by
    rw [baryNormSq_def, baryNormSq_def, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
  have hsum2 : ∑ j : Fin d, ∑ k : Fin d, x k ^ 2 * y j ^ 2 = baryNormSq x * baryNormSq y := by
    rw [sum_comm]
    exact hsum1
  have hsum3 :
      ∑ j : Fin d, ∑ k : Fin d, 2 * ((x j * y j) * (x k * y k)) = 2 * baryInner x y ^ 2 := by
    simp_rw [← mul_sum]
    rw [baryInner_def, sq, ← sum_mul]
  rw [hsum1, hsum2, hsum3]
  ring

/-- **Cauchy–Schwarz Inequality** on `Fin d → ℤ`:
`baryInner x y ^ 2 ≤ baryNormSq x * baryNormSq y`. -/
theorem sq_baryInner_le_baryNormSq_mul {d : ℕ} (x y : Fin d → ℤ) :
    baryInner x y ^ 2 ≤ baryNormSq x * baryNormSq y := by
  have hlag := two_mul_baryNormSq_mul_sub_sq_baryInner x y
  have hnonneg : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, (x j * y k - x k * y j) ^ 2 :=
    sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg (x j * y k - x k * y j)
  linarith

end DefinitenessAndParallelogram

/-! ### 3. Division-Free Weighted Barycenters and Huygens–Steiner Variance Identities -/

section HuygensSteinerVariance

/-- Total integer weight `W = ∑ i : ι, w i` of a finite family of weights `w : ι → ℤ`. -/
def baryWeightSum {ι : Type*} [Fintype ι] (w : ι → ℤ) : ℤ := ∑ i : ι, w i

/-- Definitional unfolding of `baryWeightSum`. -/
lemma baryWeightSum_def {ι : Type*} [Fintype ι] (w : ι → ℤ) : baryWeightSum w = ∑ i : ι, w i := rfl

/-- Total weight of the identically zero weight family is `0`. -/
@[scoped simp]
lemma baryWeightSum_zero {ι : Type*} [Fintype ι] : baryWeightSum (0 : ι → ℤ) = 0 := by
  simp [baryWeightSum]

/-- Total weight of a constant weight `c` on `ι` equals `(Fintype.card ι : ℤ) * c`. -/
lemma baryWeightSum_const {ι : Type*} [Fintype ι] (c : ℤ) :
    baryWeightSum (fun _ : ι ↦ c) = (Fintype.card ι : ℤ) * c := by
  simp [baryWeightSum]

/-- Nonnegative weights have nonnegative total weight `0 ≤ baryWeightSum w`. -/
lemma baryWeightSum_nonneg {ι : Type*} [Fintype ι] {w : ι → ℤ} (hw : ∀ i : ι, 0 ≤ w i) :
    0 ≤ baryWeightSum w :=
  sum_nonneg fun i _ ↦ hw i

/-- Positive weights on a nonempty finite index type have strictly positive total weight. -/
lemma baryWeightSum_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℤ}
    (hw : ∀ i : ι, 0 < w i) :
    0 < baryWeightSum w := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact sum_pos (fun i _ ↦ hw i) ⟨i₀, mem_univ i₀⟩

/-- **Division-free weighted barycenter relation**: `y : Fin d → ℤ` is a `w`-weighted barycenter
of `x : ι → Fin d → ℤ` if `∑ i : ι, w i * x i j = (∑ i : ι, w i) * y j` for every coordinate
`j : Fin d`. -/
def IsWeightedBarycenter {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℤ) (x : ι → Fin d → ℤ) (y : Fin d → ℤ) : Prop :=
  ∀ j : Fin d, ∑ i : ι, w i * x i j = (∑ i : ι, w i) * y j

/-- Definitional unfolding of `IsWeightedBarycenter`. -/
lemma isWeightedBarycenter_def {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℤ) (x : ι → Fin d → ℤ) (y : Fin d → ℤ) :
    IsWeightedBarycenter w x y =
      (∀ j : Fin d, ∑ i : ι, w i * x i j = (∑ i : ι, w i) * y j) := rfl

/-- Characterization of `IsWeightedBarycenter` using `baryWeightSum w`. -/
lemma isWeightedBarycenter_iff_baryWeightSum {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} :
    IsWeightedBarycenter w x y ↔
      ∀ j : Fin d, ∑ i : ι, w i * x i j = baryWeightSum w * y j := Iff.rfl

/-- Vector-sum characterization of `IsWeightedBarycenter`:
`∑ i : ι, w i • x i = (∑ i : ι, w i) • y`. -/
theorem isWeightedBarycenter_iff_sum_smul {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} :
    IsWeightedBarycenter w x y ↔ ∑ i : ι, w i • x i = (∑ i : ι, w i) • y := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp [Finset.sum_apply, Pi.smul_apply]

/-- Centered-difference characterization of `IsWeightedBarycenter`:
`∑ i : ι, w i * (x i j - y j) = 0` for every coordinate `j : Fin d`. -/
theorem isWeightedBarycenter_iff_sum_mul_sub_eq_zero {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} :
    IsWeightedBarycenter w x y ↔ ∀ j : Fin d, ∑ i : ι, w i * (x i j - y j) = 0 := by
  refine forall_congr' fun j ↦ ?_
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_eq_zero]

/-- Any constant family `fun _ ↦ y` has `y` as a weighted barycenter for arbitrary weights `w`. -/
lemma isWeightedBarycenter_const {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℤ) (y : Fin d → ℤ) :
    IsWeightedBarycenter w (fun _ ↦ y) y := fun j ↦ (sum_mul univ w (y j)).symm

/-- Under identically zero weights `0 : ι → ℤ`, any vector `y` satisfies `IsWeightedBarycenter`. -/
lemma isWeightedBarycenter_zero_weights {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → Fin d → ℤ) (y : Fin d → ℤ) :
    IsWeightedBarycenter 0 x y := by
  intro j
  simp

/-- Translation covariance of `IsWeightedBarycenter` by any shift `t : Fin d → ℤ`. -/
lemma IsWeightedBarycenter.translate {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (t : Fin d → ℤ) :
    IsWeightedBarycenter w (fun i ↦ x i + t) (y + t) := by
  intro j
  simp only [Pi.add_apply]
  simp_rw [mul_add]
  rw [sum_add_distrib, hbary j, ← sum_mul]

/-- Subtraction translation covariance of `IsWeightedBarycenter` by `t : Fin d → ℤ`. -/
lemma IsWeightedBarycenter.sub_const {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (t : Fin d → ℤ) :
    IsWeightedBarycenter w (fun i ↦ x i - t) (y - t) := by
  simpa only [sub_eq_add_neg] using hbary.translate (-t)

/-- Homogeneity of `IsWeightedBarycenter` under scaling all vectors by `c : ℤ`. -/
lemma IsWeightedBarycenter.smul_vec {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (c : ℤ) :
    IsWeightedBarycenter w (fun i ↦ c • x i) (c • y) := by
  intro j
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul : ∀ i : ι, w i * (c * x i j) = c * (w i * x i j) := fun i ↦ by ring
  simp_rw [hmul, ← mul_sum, hbary j]
  ring

/-- Homogeneity of `IsWeightedBarycenter` under scaling all weights by `c : ℤ`. -/
lemma IsWeightedBarycenter.smul_weights {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (c : ℤ) :
    IsWeightedBarycenter (fun i ↦ c * w i) x y := by
  intro j
  simp_rw [mul_assoc, ← mul_sum, hbary j]
  ring

/-- Uniqueness of the weighted barycenter whenever the total weight `∑ i, w i` is nonzero. -/
theorem IsWeightedBarycenter.unique {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y₁ y₂ : Fin d → ℤ}
    (hW : ∑ i : ι, w i ≠ 0)
    (hb₁ : IsWeightedBarycenter w x y₁) (hb₂ : IsWeightedBarycenter w x y₂) :
    y₁ = y₂ := by
  funext j
  have hEq : (∑ i : ι, w i) * y₁ j = (∑ i : ι, w i) * y₂ j := by
    rw [← hb₁ j, ← hb₂ j]
  exact mul_left_cancel₀ hW hEq

/-- Centered inner-product orthogonality: if `IsWeightedBarycenter w x y`, then
`∑ i : ι, w i * baryInner (x i - y) v = 0` for every direction `v : Fin d → ℤ`. -/
lemma IsWeightedBarycenter.sum_mul_baryInner_sub_eq_zero {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (v : Fin d → ℤ) :
    ∑ i : ι, w i * baryInner (x i - y) v = 0 := by
  have hcent := isWeightedBarycenter_iff_sum_mul_sub_eq_zero.mp hbary
  simp_rw [← baryInner_smul_left]
  rw [← baryInner_sum_left]
  have hzero : ∑ i : ι, w i • (x i - y) = 0 := by
    funext j
    simpa [Finset.sum_apply, Pi.smul_apply] using hcent j
  rw [hzero, baryInner_zero_left]

/-- Inner-product linearity of `IsWeightedBarycenter` against any test vector `v : Fin d → ℤ`. -/
lemma IsWeightedBarycenter.sum_mul_baryInner_eq {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (v : Fin d → ℤ) :
    ∑ i : ι, w i * baryInner (x i) v = (∑ i : ι, w i) * baryInner y v := by
  have horth := hbary.sum_mul_baryInner_sub_eq_zero v
  simp_rw [baryInner_sub_left, mul_sub] at horth
  rw [sum_sub_distrib, ← sum_mul, sub_eq_zero] at horth
  exact horth

/-- **Unconditional Shifted Quadratic Decomposition**: for arbitrary weights `w`, points `x`, and
anchors `y, z : Fin d → ℤ`, the weighted moment around `z` splits into the moment around `y`,
the anchor shift `(∑ i, w i) * baryDistSq y z`, and `2 * ∑ i, w i * baryInner (x i - y) (y - z)`. -/
theorem sum_mul_baryDistSq_decomp {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℤ) (x : ι → Fin d → ℤ) (y z : Fin d → ℤ) :
    ∑ i : ι, w i * baryDistSq (x i) z =
      (∑ i : ι, w i * baryDistSq (x i) y) + (∑ i : ι, w i) * baryDistSq y z +
        2 * ∑ i : ι, w i * baryInner (x i - y) (y - z) := by
  have hterm : ∀ i : ι,
      w i * baryDistSq (x i) z =
        w i * baryDistSq (x i) y + w i * baryDistSq y z +
          2 * (w i * baryInner (x i - y) (y - z)) := by
    intro i
    rw [baryDistSq_shift_decomp (x i) y z]
    ring
  simp_rw [hterm]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]

/-- **General Division-Free Huygens–Steiner Identity**: whenever `IsWeightedBarycenter w x y`
holds, for every anchor `z : Fin d → ℤ`,
`∑ i, w i * baryDistSq (x i) z = (∑ i, w i * baryDistSq (x i) y) + (∑ i, w i) * baryDistSq y z`. -/
theorem huygens_steiner_baryDistSq {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (z : Fin d → ℤ) :
    ∑ i : ι, w i * baryDistSq (x i) z =
      (∑ i : ι, w i * baryDistSq (x i) y) + (∑ i : ι, w i) * baryDistSq y z := by
  rw [sum_mul_baryDistSq_decomp w x y z, hbary.sum_mul_baryInner_sub_eq_zero (y - z), mul_zero,
    add_zero]

/-- Huygens–Steiner identity expressed via `baryWeightSum w`. -/
lemma huygens_steiner_baryDistSq_baryWeightSum {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) (z : Fin d → ℤ) :
    ∑ i : ι, w i * baryDistSq (x i) z =
      (∑ i : ι, w i * baryDistSq (x i) y) + baryWeightSum w * baryDistSq y z :=
  huygens_steiner_baryDistSq hbary z

/-- Variational optimality of the weighted barycenter: under nonnegative weights `0 ≤ w i`,
`y` minimizes `z ↦ ∑ i, w i * baryDistSq (x i) z` over all `z : Fin d → ℤ`. -/
theorem sum_mul_baryDistSq_le_anchor {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hw : ∀ i : ι, 0 ≤ w i) (hbary : IsWeightedBarycenter w x y) (z : Fin d → ℤ) :
    ∑ i : ι, w i * baryDistSq (x i) y ≤ ∑ i : ι, w i * baryDistSq (x i) z := by
  rw [huygens_steiner_baryDistSq hbary z]
  have hshift : 0 ≤ (∑ i : ι, w i) * baryDistSq y z :=
    mul_nonneg (sum_nonneg fun i _ ↦ hw i) (baryDistSq_nonneg y z)
  linarith

/-- **Exact Division-Free Barycenter Variance Identity** (Huygens–Steiner at `z = 0`):
`∑ i, w i * baryDistSq (x i) y = (∑ i, w i * baryNormSq (x i)) - (∑ i, w i) * baryNormSq y`. -/
theorem barycenter_variance_eq {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) :
    ∑ i : ι, w i * baryDistSq (x i) y =
      (∑ i : ι, w i * baryNormSq (x i)) - (∑ i : ι, w i) * baryNormSq y := by
  have h0 := huygens_steiner_baryDistSq hbary 0
  simp only [baryDistSq_zero_right] at h0
  linarith

/-- Additive rearrangement of the barycenter variance identity:
`∑ i, w i * baryNormSq (x i) = (∑ i, w i * baryDistSq (x i) y) + (∑ i, w i) * baryNormSq y`. -/
lemma sum_mul_baryNormSq_eq_variance_add {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) :
    ∑ i : ι, w i * baryNormSq (x i) =
      (∑ i : ι, w i * baryDistSq (x i) y) + (∑ i : ι, w i) * baryNormSq y := by
  have hvar := barycenter_variance_eq hbary
  linarith

/-- Discrete division-free Jensen inequality for `baryNormSq` under nonnegative weights:
`(∑ i, w i) * baryNormSq y ≤ ∑ i, w i * baryNormSq (x i)`. -/
theorem weightSum_mul_baryNormSq_le {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hw : ∀ i : ι, 0 ≤ w i) (hbary : IsWeightedBarycenter w x y) :
    (∑ i : ι, w i) * baryNormSq y ≤ ∑ i : ι, w i * baryNormSq (x i) := by
  rw [sum_mul_baryNormSq_eq_variance_add hbary]
  have hvar_nonneg : 0 ≤ ∑ i : ι, w i * baryDistSq (x i) y :=
    sum_nonneg fun i _ ↦ mul_nonneg (hw i) (baryDistSq_nonneg (x i) y)
  linarith

/-- **Pairwise Division-Free Lagrange Variance Identity**: whenever `IsWeightedBarycenter w x y`
holds,
`2 * (∑ i, w i) * ∑ i, w i * baryDistSq (x i) y = ∑ i, ∑ i', w i * w i' * baryDistSq (x i) (x i')`.
Notice that no factor of `1 / 2` or division by `∑ i, w i` is needed over `ℤ`. -/
theorem lagrange_pairwise_baryDistSq {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ}
    (hbary : IsWeightedBarycenter w x y) :
    2 * (∑ i : ι, w i) * ∑ i : ι, w i * baryDistSq (x i) y =
      ∑ i : ι, ∑ i' : ι, w i * w i' * baryDistSq (x i) (x i') := by
  have hinner : ∀ i' : ι,
      w i' * ∑ i : ι, w i * baryDistSq (x i) (x i') =
        w i' * (∑ i : ι, w i * baryDistSq (x i) y) +
          (∑ i : ι, w i) * (w i' * baryDistSq (x i') y) := by
    intro i'
    rw [huygens_steiner_baryDistSq hbary (x i'), baryDistSq_comm y (x i')]
    ring
  have hsum :
      ∑ i' : ι, w i' * ∑ i : ι, w i * baryDistSq (x i) (x i') =
        2 * (∑ i : ι, w i) * ∑ i : ι, w i * baryDistSq (x i) y := by
    simp_rw [hinner]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  rw [← hsum, sum_comm]
  refine sum_congr rfl fun i' _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Unconditional Pairwise Lagrange–Cauchy Identity** (without any barycenter anchor `y`):
`2 * (∑ i, w i) * (∑ i, w i * baryNormSq (x i)) - 2 * ∑ j, (∑ i, w i * x i j) ^ 2`
equals `∑ i, ∑ i', w i * w i' * baryDistSq (x i) (x i')`. -/
theorem lagrange_unconditional_baryNormSq {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℤ) (x : ι → Fin d → ℤ) :
    2 * (∑ i : ι, w i) * (∑ i : ι, w i * baryNormSq (x i)) -
        2 * ∑ j : Fin d, (∑ i : ι, w i * x i j) ^ 2 =
      ∑ i : ι, ∑ i' : ι, w i * w i' * baryDistSq (x i) (x i') := by
  have hexp : ∀ i i' : ι,
      w i * w i' * baryDistSq (x i) (x i') =
        w i' * (w i * baryNormSq (x i)) + w i * (w i' * baryNormSq (x i')) -
          2 * (w i * w i' * baryInner (x i) (x i')) := by
    intro i i'
    rw [baryDistSq_eq_normSq_sub_two_inner]
    ring
  simp_rw [hexp, sum_sub_distrib, sum_add_distrib]
  have h1 :
      ∑ i : ι, ∑ i' : ι, w i' * (w i * baryNormSq (x i)) =
        (∑ i : ι, w i) * ∑ i : ι, w i * baryNormSq (x i) := by
    simp_rw [← sum_mul]
    rw [← mul_sum]
  have h2 :
      ∑ i : ι, ∑ i' : ι, w i * (w i' * baryNormSq (x i')) =
        (∑ i : ι, w i) * ∑ i : ι, w i * baryNormSq (x i) := by
    rw [sum_comm]
    exact h1
  have h3 :
      ∑ i : ι, ∑ i' : ι, 2 * (w i * w i' * baryInner (x i) (x i')) =
        2 * ∑ j : Fin d, (∑ i : ι, w i * x i j) ^ 2 := by
    simp_rw [← mul_sum]
    congr 1
    have hinner_j : ∀ i i' : ι,
        w i * w i' * baryInner (x i) (x i') =
          ∑ j : Fin d, (w i * x i j) * (w i' * x i' j) := by
      intro i i'
      rw [baryInner_def, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hinner_j]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := univ (α := Fin d))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sq, sum_mul, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
  rw [h1, h2, h3]
  ring

end HuygensSteinerVariance

/-! ### 4. Strict Convexity Rigidity: Ball-vs-Exterior and Sphere Theorems -/

section StrictConvexityRigidity

/-- **Variance Vanishing for Ball-vs-Exterior Barycenters**: if `0 ≤ w i` for all `i`,
`IsWeightedBarycenter w x y` holds, every `x i` lies in `baryNormSq (x i) ≤ R`, and `y` satisfies
`R ≤ baryNormSq y`, then `∑ i, w i * baryDistSq (x i) y = 0`. -/
lemma variance_eq_zero_of_isWeightedBarycenter_ball_ext {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 ≤ w i) (hbary : IsWeightedBarycenter w x y)
    (hball : ∀ i : ι, baryNormSq (x i) ≤ R) (hext : R ≤ baryNormSq y) :
    ∑ i : ι, w i * baryDistSq (x i) y = 0 := by
  have hvar_nonneg : 0 ≤ ∑ i : ι, w i * baryDistSq (x i) y :=
    sum_nonneg fun i _ ↦ mul_nonneg (hw i) (baryDistSq_nonneg (x i) y)
  have hupper1 : ∑ i : ι, w i * baryNormSq (x i) ≤ (∑ i : ι, w i) * R := by
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hball i) (hw i)
  have hupper2 : (∑ i : ι, w i) * R ≤ (∑ i : ι, w i) * baryNormSq y :=
    mul_le_mul_of_nonneg_left hext (sum_nonneg fun i _ ↦ hw i)
  have hvar_eq := barycenter_variance_eq hbary
  linarith

/-- **Support Rigidity under Nonnegative Weights**: if `0 ≤ w i` for all `i`,
`IsWeightedBarycenter w x y`, `baryNormSq (x i) ≤ R` for all `i`, and `R ≤ baryNormSq y`, then
`x i = y` holds at every index `i` of nonzero weight `w i ≠ 0`. -/
theorem eq_anchor_of_nonneg_weights_ball_ext {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 ≤ w i) (hbary : IsWeightedBarycenter w x y)
    (hball : ∀ i : ι, baryNormSq (x i) ≤ R) (hext : R ≤ baryNormSq y)
    {i : ι} (hwi : w i ≠ 0) :
    x i = y := by
  have hzero := variance_eq_zero_of_isWeightedBarycenter_ball_ext hw hbary hball hext
  have hterm : w i * baryDistSq (x i) y = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw k) (baryDistSq_nonneg (x k) y)).mp hzero i (mem_univ i)
  exact baryDistSq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hwi)

/-- **Ball-vs-Exterior Strict Convexity Rigidity**: if `0 < w i` for all `i : ι`,
`IsWeightedBarycenter w x y`, every `x i` satisfies `baryNormSq (x i) ≤ R`, and the barycenter
satisfies `R ≤ baryNormSq y`, then every point coincides with the anchor (`∀ i : ι, x i = y`). -/
theorem eq_anchor_of_isWeightedBarycenter_ball_ext {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 < w i) (hbary : IsWeightedBarycenter w x y)
    (hball : ∀ i : ι, baryNormSq (x i) ≤ R) (hext : R ≤ baryNormSq y) :
    ∀ i : ι, x i = y :=
  fun i ↦ eq_anchor_of_nonneg_weights_ball_ext (fun k ↦ (hw k).le) hbary hball hext (hw i).ne'

/-- On a nonempty index type `ι`, ball-vs-exterior rigidity also forces `baryNormSq y = R` (the
barycenter cannot lie strictly outside the sphere of radius `√R`). -/
lemma baryNormSq_anchor_eq_of_isWeightedBarycenter_ball_ext {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 < w i) (hbary : IsWeightedBarycenter w x y)
    (hball : ∀ i : ι, baryNormSq (x i) ≤ R) (hext : R ≤ baryNormSq y) :
    baryNormSq y = R := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀ := eq_anchor_of_isWeightedBarycenter_ball_ext hw hbary hball hext i₀
  exact le_antisymm (hi₀ ▸ hball i₀) hext

/-- **Strict Interior Norm Drop**: if `0 < w i` for all `i : ι`, `IsWeightedBarycenter w x y`,
`baryNormSq (x i) ≤ R` for all `i`, and at least one `x i` differs from `y`, then `y` lies
strictly inside the ball (`baryNormSq y < R`). -/
theorem baryNormSq_lt_of_isWeightedBarycenter_ball_exists_ne {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 < w i) (hbary : IsWeightedBarycenter w x y)
    (hball : ∀ i : ι, baryNormSq (x i) ≤ R) (hne : ∃ i : ι, x i ≠ y) :
    baryNormSq y < R := by
  refine lt_of_not_ge fun hge ↦ ?_
  obtain ⟨i, hi⟩ := hne
  exact hi (eq_anchor_of_isWeightedBarycenter_ball_ext hw hbary hball hge i)

/-- **Sphere Rigidity Theorem** (Behrend 1946; Ruzsa 1993, §2): if `0 < w i` for all `i : ι`,
`IsWeightedBarycenter w x y`, every `x i` lies on the sphere `baryNormSq (x i) = R`, and the
barycenter `y` also lies on the sphere `baryNormSq y = R`, then `x i = y` for every `i : ι`. -/
theorem eq_anchor_of_isWeightedBarycenter_sphere {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 < w i) (hbary : IsWeightedBarycenter w x y)
    (hsphere : ∀ i : ι, baryNormSq (x i) = R) (hy : baryNormSq y = R) :
    ∀ i : ι, x i = y :=
  eq_anchor_of_isWeightedBarycenter_ball_ext hw hbary (fun i ↦ (hsphere i).le) hy.ge

/-- Pairwise equality consequence of `eq_anchor_of_isWeightedBarycenter_sphere`: under positive
weights on a Euclidean sphere `baryNormSq = R`, all indexed points coincide (`x i = x i'`). -/
theorem pairwise_eq_of_isWeightedBarycenter_sphere {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 < w i) (hbary : IsWeightedBarycenter w x y)
    (hsphere : ∀ i : ι, baryNormSq (x i) = R) (hy : baryNormSq y = R) :
    ∀ i i' : ι, x i = x i' := by
  have hall := eq_anchor_of_isWeightedBarycenter_sphere hw hbary hsphere hy
  intro i i'
  rw [hall i, hall i']

/-- **Shifted Ball-vs-Exterior Rigidity** around an arbitrary center `c : Fin d → ℤ`: if
`0 < w i` for all `i`, `IsWeightedBarycenter w x y`, `baryDistSq (x i) c ≤ R` for all `i`, and
`R ≤ baryDistSq y c`, then `x i = y` for every `i : ι`. -/
theorem eq_anchor_of_isWeightedBarycenter_shifted_ball_ext {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℤ} {x : ι → Fin d → ℤ} {y c : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : ι, 0 < w i) (hbary : IsWeightedBarycenter w x y)
    (hball : ∀ i : ι, baryDistSq (x i) c ≤ R) (hext : R ≤ baryDistSq y c) :
    ∀ i : ι, x i = y := by
  have hall := eq_anchor_of_isWeightedBarycenter_ball_ext hw (hbary.sub_const c) hball hext
  exact fun i ↦ sub_left_inj.mp (hall i)

end StrictConvexityRigidity

/-! ### 5. Additive-Combinatorial Corollaries on `Fin d → ℤ` and `Fin d → ℕ` -/

section AdditiveCorollaries

/-- Two-term linear relation `c₁ • x₁ + c₂ • x₂ = (c₁ + c₂) • x₃` packaged as
`IsWeightedBarycenter ![c₁, c₂] ![x₁, x₂] x₃`. -/
lemma isWeightedBarycenter_two_of_smul_eq {d : ℕ} {c₁ c₂ : ℤ} {x₁ x₂ x₃ : Fin d → ℤ}
    (hrel : c₁ • x₁ + c₂ • x₂ = (c₁ + c₂) • x₃) :
    IsWeightedBarycenter ![c₁, c₂] ![x₁, x₂] x₃ := by
  rw [isWeightedBarycenter_iff_sum_smul]
  simpa [Fin.sum_univ_two] using hrel

/-- Midpoint / 3-AP relation `x + z = 2 • y` packaged as
`IsWeightedBarycenter ![(1 : ℤ), 1] ![x, z] y`. -/
lemma isWeightedBarycenter_midpoint_of_add_eq_two_smul {d : ℕ} {x y z : Fin d → ℤ}
    (hmid : x + z = 2 • y) :
    IsWeightedBarycenter ![(1 : ℤ), 1] ![x, z] y := by
  apply isWeightedBarycenter_two_of_smul_eq
  have htwo : (2 : ℕ) • y = ((1 : ℤ) + 1) • y := by module
  simpa [htwo] using hmid

/-- **Two-Weight Ruzsa Star Exclusion (Ball-vs-Exterior on `Fin d → ℤ`)**: if `1 ≤ c₁`, `1 ≤ c₂`,
`baryNormSq x₁ ≤ R`, `baryNormSq x₂ ≤ R`, `R ≤ baryNormSq x₃`, and
`c₁ • x₁ + c₂ • x₂ = (c₁ + c₂) • x₃`, then `x₁ = x₃ ∧ x₂ = x₃`. -/
theorem eq_of_two_weight_smul_ball_ext {d : ℕ} {c₁ c₂ R : ℤ} {x₁ x₂ x₃ : Fin d → ℤ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hx₁ : baryNormSq x₁ ≤ R) (hx₂ : baryNormSq x₂ ≤ R) (hx₃ : R ≤ baryNormSq x₃)
    (hrel : c₁ • x₁ + c₂ • x₂ = (c₁ + c₂) • x₃) :
    x₁ = x₃ ∧ x₂ = x₃ := by
  have hw : ∀ i : Fin 2, 0 < (![c₁, c₂] i) := by
    intro i
    fin_cases i
    · dsimp
      linarith
    · dsimp
      linarith
  have hball : ∀ i : Fin 2, baryNormSq (![x₁, x₂] i) ≤ R := by
    intro i
    fin_cases i
    · exact hx₁
    · exact hx₂
  have hall := eq_anchor_of_isWeightedBarycenter_ball_ext hw
    (isWeightedBarycenter_two_of_smul_eq hrel) hball hx₃
  exact ⟨hall 0, hall 1⟩

/-- **Two-Weight Ruzsa Star Exclusion on Euclidean Spheres (`Fin d → ℤ`)**: if `1 ≤ c₁`,
`1 ≤ c₂`, `x₁, x₂, x₃` all lie on `baryNormSq = R`, and `c₁ • x₁ + c₂ • x₂ = (c₁ + c₂) • x₃`,
then `x₁ = x₃ ∧ x₂ = x₃`. -/
theorem eq_of_two_weight_smul_sphere {d : ℕ} {c₁ c₂ R : ℤ} {x₁ x₂ x₃ : Fin d → ℤ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hx₁ : baryNormSq x₁ = R) (hx₂ : baryNormSq x₂ = R) (hx₃ : baryNormSq x₃ = R)
    (hrel : c₁ • x₁ + c₂ • x₂ = (c₁ + c₂) • x₃) :
    x₁ = x₃ ∧ x₂ = x₃ :=
  eq_of_two_weight_smul_ball_ext hc₁ hc₂ hx₁.le hx₂.le hx₃.ge hrel

/-- **Midpoint Exclusion (Ball-vs-Exterior on `Fin d → ℤ`)**: if `baryNormSq x ≤ R`,
`baryNormSq z ≤ R`, `R ≤ baryNormSq y`, and `x + z = 2 • y`, then `x = y ∧ z = y`. -/
theorem eq_of_add_eq_two_smul_ball_ext {d : ℕ} {R : ℤ} {x y z : Fin d → ℤ}
    (hx : baryNormSq x ≤ R) (hz : baryNormSq z ≤ R) (hy : R ≤ baryNormSq y)
    (hmid : x + z = 2 • y) :
    x = y ∧ z = y := by
  have hrel : (1 : ℤ) • x + (1 : ℤ) • z = ((1 : ℤ) + 1) • y := by
    have htwo : (2 : ℕ) • y = ((1 : ℤ) + 1) • y := by module
    simpa [htwo] using hmid
  exact eq_of_two_weight_smul_ball_ext (le_refl 1) (le_refl 1) hx hz hy hrel

/-- **Three-Term Arithmetic Progression / Midpoint Exclusion on Spheres (`Fin d → ℤ`)**:
if `x, y, z` lie on the sphere `baryNormSq = R` and `x + z = 2 • y`, then `x = y ∧ z = y`. -/
theorem eq_of_add_eq_two_smul_sphere {d : ℕ} {R : ℤ} {x y z : Fin d → ℤ}
    (hx : baryNormSq x = R) (hy : baryNormSq y = R) (hz : baryNormSq z = R)
    (hmid : x + z = 2 • y) :
    x = y ∧ z = y :=
  eq_of_add_eq_two_smul_ball_ext hx.le hz.le hy.ge hmid

/-- **Common-Difference Form of 3-AP Exclusion on Spheres (`Fin d → ℤ`)**: if `a`, `a + s`, and
`a + 2 • s` all have squared norm `R`, then the step vector vanishes (`s = 0`). -/
theorem step_eq_zero_of_three_ap_sphere {d : ℕ} {R : ℤ} {a s : Fin d → ℤ}
    (h0 : baryNormSq a = R) (h1 : baryNormSq (a + s) = R) (h2 : baryNormSq (a + 2 • s) = R) :
    s = 0 := by
  have hmid : a + (a + 2 • s) = 2 • (a + s) := by module
  have heq := (eq_of_add_eq_two_smul_sphere h0 h1 h2 hmid).1
  funext j
  have hj := congr_fun heq j
  simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
  linarith

/-- Unweighted `Fin k` sum `∑ i : Fin k, x i = k • y` packaged as an equal-weight `(fun _ ↦ 1)`
barycenter relation on `Fin d → ℤ`. -/
lemma isWeightedBarycenter_ones_of_sum_eq_nsmul {k d : ℕ}
    {x : Fin k → Fin d → ℤ} {y : Fin d → ℤ}
    (hsum : ∑ i : Fin k, x i = k • y) :
    IsWeightedBarycenter (fun _ : Fin k ↦ (1 : ℤ)) x y := by
  intro j
  have hj := congr_fun hsum j
  simpa [Finset.sum_apply, Pi.smul_apply] using hj

/-- **Equal-Weight `Fin k` Average Exclusion (Ball-vs-Exterior on `Fin d → ℤ`)**: if
`baryNormSq (x i) ≤ R` for all `i : Fin k`, `R ≤ baryNormSq y`, and `∑ i : Fin k, x i = k • y`,
then `x i = y` for every `i : Fin k`. -/
theorem eq_anchor_of_sum_eq_nsmul_ball_ext {k d : ℕ} {R : ℤ}
    {x : Fin k → Fin d → ℤ} {y : Fin d → ℤ}
    (hball : ∀ i : Fin k, baryNormSq (x i) ≤ R) (hext : R ≤ baryNormSq y)
    (hsum : ∑ i : Fin k, x i = k • y) :
    ∀ i : Fin k, x i = y :=
  eq_anchor_of_isWeightedBarycenter_ball_ext (fun _ ↦ Int.zero_lt_one)
    (isWeightedBarycenter_ones_of_sum_eq_nsmul hsum) hball hext

/-- **Equal-Weight `Fin k` Average Exclusion on Spheres (`Fin d → ℤ`)**: if `baryNormSq (x i) = R`
for all `i : Fin k`, `baryNormSq y = R`, and `∑ i : Fin k, x i = k • y`, then `x i = y` for
every `i : Fin k`. -/
theorem eq_anchor_of_sum_eq_nsmul_sphere {k d : ℕ} {R : ℤ}
    {x : Fin k → Fin d → ℤ} {y : Fin d → ℤ}
    (hsphere : ∀ i : Fin k, baryNormSq (x i) = R) (hy : baryNormSq y = R)
    (hsum : ∑ i : Fin k, x i = k • y) :
    ∀ i : Fin k, x i = y :=
  eq_anchor_of_sum_eq_nsmul_ball_ext (fun i ↦ (hsphere i).le) hy.ge hsum

/-- When `1 ≤ k`, equal-weight ball-vs-exterior rigidity `∑ i : Fin k, x i = k • y` simultaneously
pins the anchor onto the boundary sphere (`baryNormSq y = R`) and forces `∀ i : Fin k, x i = y`. -/
theorem baryNormSq_eq_and_eq_of_sum_eq_nsmul_ball_ext {k d : ℕ} {R : ℤ}
    {x : Fin k → Fin d → ℤ} {y : Fin d → ℤ} (hk : 1 ≤ k)
    (hball : ∀ i : Fin k, baryNormSq (x i) ≤ R) (hext : R ≤ baryNormSq y)
    (hsum : ∑ i : Fin k, x i = k • y) :
    baryNormSq y = R ∧ ∀ i : Fin k, x i = y := by
  have hall := eq_anchor_of_sum_eq_nsmul_ball_ext hball hext hsum
  let i₀ : Fin k := ⟨0, hk⟩
  exact ⟨le_antisymm (hall i₀ ▸ hball i₀) hext, hall⟩

/-- Coordinatewise weighted relation on `Fin d → ℕ` lifted to `IsWeightedBarycenter` via
`natToIntVec`. -/
lemma isWeightedBarycenter_natToIntVec_of_weighted_sum {ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℕ} {u : ι → Fin d → ℕ} {v : Fin d → ℕ}
    (hrel : ∀ j : Fin d, ∑ i : ι, w i * u i j = (∑ i : ι, w i) * v j) :
    IsWeightedBarycenter (fun i ↦ (w i : ℤ)) (fun i ↦ natToIntVec (u i)) (natToIntVec v) := by
  intro j
  have hj := congr_arg (Nat.cast (R := ℤ)) (hrel j)
  simpa [natToIntVec] using hj

/-- **Positive-`ℕ`-Weighted Sphere Rigidity on `Fin d → ℕ`** (Behrend–Ruzsa digit-grid bridge):
if `1 ≤ w i` for all `i : ι`, `∑ j, u i j ^ 2 = R` for all `i`, `∑ j, v j ^ 2 = R`, and
`∑ i, w i * u i j = (∑ i, w i) * v j` in every coordinate `j`, then `u i = v` for every `i : ι`. -/
theorem nat_eq_anchor_of_weighted_sum_sphere {ι : Type*} [Fintype ι] {d R : ℕ}
    {w : ι → ℕ} {u : ι → Fin d → ℕ} {v : Fin d → ℕ}
    (hw : ∀ i : ι, 1 ≤ w i)
    (hu : ∀ i : ι, ∑ j : Fin d, u i j ^ 2 = R) (hv : ∑ j : Fin d, v j ^ 2 = R)
    (hrel : ∀ j : Fin d, ∑ i : ι, w i * u i j = (∑ i : ι, w i) * v j) :
    ∀ i : ι, u i = v := by
  have hall := eq_anchor_of_isWeightedBarycenter_sphere
    (fun i ↦ Nat.cast_pos.mpr (hw i))
    (isWeightedBarycenter_natToIntVec_of_weighted_sum hrel)
    (fun i ↦ baryNormSq_natToIntVec_of_sum_eq (hu i))
    (baryNormSq_natToIntVec_of_sum_eq hv)
  exact fun i ↦ natToIntVec_injective (hall i)

/-- **Midpoint / 3-AP Exclusion on `Fin d → ℕ` Spheres**: if `u, w_mid, v : Fin d → ℕ` satisfy
`∑ j, u j ^ 2 = R`, `∑ j, w_mid j ^ 2 = R`, `∑ j, v j ^ 2 = R`, and `u + v = 2 • w_mid`, then
`u = w_mid ∧ v = w_mid`. -/
theorem nat_eq_of_add_eq_two_smul_sphere {d R : ℕ} {u w_mid v : Fin d → ℕ}
    (hu : ∑ j : Fin d, u j ^ 2 = R) (hw : ∑ j : Fin d, w_mid j ^ 2 = R)
    (hv : ∑ j : Fin d, v j ^ 2 = R) (hmid : u + v = 2 • w_mid) :
    u = w_mid ∧ v = w_mid := by
  have hmidZ : natToIntVec u + natToIntVec v = 2 • natToIntVec w_mid := by
    have h1 := congr_arg natToIntVec hmid
    rw [natToIntVec_add, natToIntVec_nsmul] at h1
    have htwo : ((2 : ℕ) : ℤ) • natToIntVec w_mid = 2 • natToIntVec w_mid := by module
    rwa [htwo] at h1
  have heq := eq_of_add_eq_two_smul_sphere
    (baryNormSq_natToIntVec_of_sum_eq hu)
    (baryNormSq_natToIntVec_of_sum_eq hw)
    (baryNormSq_natToIntVec_of_sum_eq hv) hmidZ
  exact ⟨natToIntVec_injective heq.1, natToIntVec_injective heq.2⟩

/-- **Two-Weight Ruzsa Star Exclusion on `Fin d → ℕ` Spheres**: if `1 ≤ c₁`, `1 ≤ c₂`,
`u₁, u₂, u₃ : Fin d → ℕ` all lie on `∑ j, · ^ 2 = R`, and `c₁ • u₁ + c₂ • u₂ = (c₁ + c₂) • u₃`,
then `u₁ = u₃ ∧ u₂ = u₃`. -/
theorem nat_eq_of_two_weight_smul_sphere {d R c₁ c₂ : ℕ} {u₁ u₂ u₃ : Fin d → ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hu₁ : ∑ j : Fin d, u₁ j ^ 2 = R) (hu₂ : ∑ j : Fin d, u₂ j ^ 2 = R)
    (hu₃ : ∑ j : Fin d, u₃ j ^ 2 = R) (hrel : c₁ • u₁ + c₂ • u₂ = (c₁ + c₂) • u₃) :
    u₁ = u₃ ∧ u₂ = u₃ := by
  have hrelZ :
      (c₁ : ℤ) • natToIntVec u₁ + (c₂ : ℤ) • natToIntVec u₂ =
        ((c₁ : ℤ) + (c₂ : ℤ)) • natToIntVec u₃ := by
    have h1 := congr_arg natToIntVec hrel
    rwa [natToIntVec_add, natToIntVec_nsmul, natToIntVec_nsmul, natToIntVec_nsmul,
      Nat.cast_add] at h1
  have heq := eq_of_two_weight_smul_sphere (by exact_mod_cast hc₁) (by exact_mod_cast hc₂)
    (baryNormSq_natToIntVec_of_sum_eq hu₁)
    (baryNormSq_natToIntVec_of_sum_eq hu₂)
    (baryNormSq_natToIntVec_of_sum_eq hu₃) hrelZ
  exact ⟨natToIntVec_injective heq.1, natToIntVec_injective heq.2⟩

/-- **Equal-Weight `Fin k` Average Exclusion on `Fin d → ℕ` Spheres**: if `∑ j, u i j ^ 2 = R`
for all `i : Fin k`, `∑ j, v j ^ 2 = R`, and `∑ i : Fin k, u i = k • v`, then `u i = v` for
every `i : Fin k`. -/
theorem nat_eq_anchor_of_sum_eq_nsmul_sphere {k d R : ℕ}
    {u : Fin k → Fin d → ℕ} {v : Fin d → ℕ}
    (hu : ∀ i : Fin k, ∑ j : Fin d, u i j ^ 2 = R)
    (hv : ∑ j : Fin d, v j ^ 2 = R) (hsum : ∑ i : Fin k, u i = k • v) :
    ∀ i : Fin k, u i = v := by
  have hsumZ : ∑ i : Fin k, natToIntVec (u i) = k • natToIntVec v := by
    have h1 := congr_arg natToIntVec hsum
    rw [natToIntVec_sum, natToIntVec_nsmul] at h1
    have hk : (k : ℤ) • natToIntVec v = k • natToIntVec v := by
      funext j
      simp [Pi.smul_apply]
    rwa [hk] at h1
  have hall := eq_anchor_of_sum_eq_nsmul_sphere
    (fun i ↦ baryNormSq_natToIntVec_of_sum_eq (hu i))
    (baryNormSq_natToIntVec_of_sum_eq hv) hsumZ
  exact fun i ↦ natToIntVec_injective (hall i)

end AdditiveCorollaries

/-! ### 6. Concrete Unconditional Witnesses and Hypothesis-Sharpness Constructions -/

section ConcreteWitnessesAndSharpness

/-- Unconditional concrete evaluations of `baryNormSq` on `![2, 0]`, `![0, 2]`, and `![1, 1]` in
`Fin 2 → ℤ`. -/
lemma baryNormSq_two_zero_witness :
    baryNormSq ![(2 : ℤ), 0] = 4 ∧
      baryNormSq ![(0 : ℤ), 2] = 4 ∧
      baryNormSq ![(1 : ℤ), 1] = 2 := by
  simp [baryNormSq, Fin.sum_univ_two]

/-- Unconditional concrete evaluations of `baryInner` on orthogonal and diagonal lattice vectors
in `Fin 2 → ℤ`. -/
lemma baryInner_two_zero_witness :
    baryInner ![(2 : ℤ), 0] ![(0 : ℤ), 2] = 0 ∧
      baryInner ![(2 : ℤ), 0] ![(1 : ℤ), 1] = 2 ∧
      baryInner ![(1 : ℤ), 1] ![(1 : ℤ), 1] = 2 := by
  simp [baryInner, Fin.sum_univ_two]

/-- Unconditional concrete evaluations of `baryDistSq` between `![2, 0]`, `![0, 2]`, and their
midpoint `![1, 1]` in `Fin 2 → ℤ`. -/
lemma baryDistSq_two_zero_witness :
    baryDistSq ![(2 : ℤ), 0] ![(1 : ℤ), 1] = 2 ∧
      baryDistSq ![(0 : ℤ), 2] ![(1 : ℤ), 1] = 2 ∧
      baryDistSq ![(2 : ℤ), 0] ![(0 : ℤ), 2] = 8 := by
  simp [baryDistSq, Fin.sum_univ_two]

/-- Helper evaluating `natToIntVec ![a, b]` in `Fin 2 → ℤ`. -/
private lemma natToIntVec_pair (a b : ℕ) : natToIntVec ![a, b] = ![(a : ℤ), (b : ℤ)] := by
  funext j
  fin_cases j
  · rfl
  · rfl

/-- Unconditional concrete evaluations of `natToIntVec` on `![2, 0]`, `![0, 2]`, and `![1, 1]`. -/
lemma natToIntVec_two_zero_witness :
    natToIntVec ![2, 0] = ![(2 : ℤ), 0] ∧
      natToIntVec ![0, 2] = ![(0 : ℤ), 2] ∧
      natToIntVec ![1, 1] = ![(1 : ℤ), 1] :=
  ⟨natToIntVec_pair 2 0, natToIntVec_pair 0 2, natToIntVec_pair 1 1⟩

/-- Unconditional concrete evaluations of `baryWeightSum` on positive and signed weight vectors. -/
lemma baryWeightSum_concrete_witnesses :
    baryWeightSum ![(1 : ℤ), 1] = 2 ∧
      baryWeightSum ![(1 : ℤ), 2] = 3 ∧
      baryWeightSum ![(1 : ℤ), 1, -1] = 1 := by
  simp [baryWeightSum, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Unconditional concrete producer witnessing `IsWeightedBarycenter` for the equal-weight
midpoint `![1, 1]` of `![2, 0]` and `![0, 2]` in `Fin 2 → ℤ`. -/
lemma isWeightedBarycenter_midpoint_two_zero_witness :
    IsWeightedBarycenter ![(1 : ℤ), 1] ![![(2 : ℤ), 0], ![(0 : ℤ), 2]] ![(1 : ℤ), 1] := by
  intro j
  fin_cases j
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- **Concrete Interior Norm-Drop and Exact Variance Witness**: `x₀ = ![2, 0]` and `x₁ = ![0, 2]`
lie on the sphere `baryNormSq = 4`, their equal-weight midpoint `y = ![1, 1]` drops strictly into
the interior (`baryNormSq ![1, 1] = 2 < 4`), and the variance identity evaluates concretely to
`1 * 2 + 1 * 2 = (1 * 4 + 1 * 4) - 2 * 2 = 4`. -/
theorem midpoint_interior_norm_drop_witness :
    IsWeightedBarycenter ![(1 : ℤ), 1] ![![(2 : ℤ), 0], ![(0 : ℤ), 2]] ![(1 : ℤ), 1] ∧
      baryNormSq ![(1 : ℤ), 1] < 4 ∧
      (∑ i : Fin 2,
          (![(1 : ℤ), 1] i) * baryDistSq (![![(2 : ℤ), 0], ![(0 : ℤ), 2]] i) ![(1 : ℤ), 1]) = 4 ∧
      (∑ i : Fin 2, (![(1 : ℤ), 1] i) * baryNormSq (![![(2 : ℤ), 0], ![(0 : ℤ), 2]] i)) -
          baryWeightSum ![(1 : ℤ), 1] * baryNormSq ![(1 : ℤ), 1] = 4 := by
  refine ⟨isWeightedBarycenter_midpoint_two_zero_witness, ?_, ?_, ?_⟩
  · simp [baryNormSq, Fin.sum_univ_two]
  · simp [baryDistSq, Fin.sum_univ_two]
  · simp [baryNormSq, baryWeightSum, Fin.sum_univ_two]

/-- **Asymmetric Positive-Weight Barycenter Witness**: for `w = ![1, 2]` (total weight `3`),
`x₀ = ![0, 3]` and `x₁ = ![3, 0]` lie on `baryNormSq = 9`, have weighted barycenter `y = ![2, 1]`
with `baryNormSq ![2, 1] = 5 < 9`, and satisfy `1 * 8 + 2 * 2 = (9 + 18) - 3 * 5 = 12`. -/
theorem asymmetric_barycenter_variance_witness :
    IsWeightedBarycenter ![(1 : ℤ), 2] ![![(0 : ℤ), 3], ![(3 : ℤ), 0]] ![(2 : ℤ), 1] ∧
      baryNormSq ![(0 : ℤ), 3] = 9 ∧
      baryNormSq ![(3 : ℤ), 0] = 9 ∧
      baryNormSq ![(2 : ℤ), 1] = 5 ∧
      (∑ i : Fin 2,
          (![(1 : ℤ), 2] i) *
            baryDistSq (![![(0 : ℤ), 3], ![(3 : ℤ), 0]] i) ![(2 : ℤ), 1]) = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
  · simp [baryNormSq, Fin.sum_univ_two]
  · simp [baryNormSq, Fin.sum_univ_two]
  · simp [baryNormSq, Fin.sum_univ_two]
  · simp [baryDistSq, Fin.sum_univ_two]

/-- All four binary vectors `x₀ = ![1, 1, 0, 0]`, `x₁ = ![0, 0, 1, 1]`, `x₂ = ![0, 1, 1, 0]`,
and `y = ![1, 0, 0, 1]` in `Fin 4 → ℤ` lie on the sphere `baryNormSq = 2`. -/
lemma baryNormSq_signed_four_sphere_witness :
    baryNormSq ![(1 : ℤ), 1, 0, 0] = 2 ∧
      baryNormSq ![(0 : ℤ), 0, 1, 1] = 2 ∧
      baryNormSq ![(0 : ℤ), 1, 1, 0] = 2 ∧
      baryNormSq ![(1 : ℤ), 0, 0, 1] = 2 := by
  simp [baryNormSq, Fin.sum_univ_four]

/-- Under signed weights `w = ![1, 1, -1]` of positive sum `1`, `y = ![1, 0, 0, 1]` is the
weighted barycenter of `x₀ = ![1, 1, 0, 0]`, `x₁ = ![0, 0, 1, 1]`, and `x₂ = ![0, 1, 1, 0]`
(`x₀ + x₁ - x₂ = 1 • y`). -/
lemma isWeightedBarycenter_signed_four_sphere_witness :
    IsWeightedBarycenter ![(1 : ℤ), 1, -1]
      ![![(1 : ℤ), 1, 0, 0], ![(0 : ℤ), 0, 1, 1], ![(0 : ℤ), 1, 1, 0]]
      ![(1 : ℤ), 0, 0, 1] := by
  intro j
  fin_cases j
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]

/-- Pairwise distinctness of the four sphere vectors `![1, 1, 0, 0]`, `![0, 0, 1, 1]`,
`![0, 1, 1, 0]`, and `![1, 0, 0, 1]` in `Fin 4 → ℤ`, expressed as injectivity of the `Fin 4`
enumeration. -/
private lemma injective_signed_four_sphere_family :
    Function.Injective
      ![![(1 : ℤ), 1, 0, 0], ![(0 : ℤ), 0, 1, 1], ![(0 : ℤ), 1, 1, 0], ![(1 : ℤ), 0, 0, 1]] := by
  decide

/-- Explicit pairwise distinctness among `x₀ = ![1, 1, 0, 0]`, `x₁ = ![0, 0, 1, 1]`,
`x₂ = ![0, 1, 1, 0]`, and the signed barycenter `y = ![1, 0, 0, 1]` on `baryNormSq = 2`. -/
theorem pairwise_ne_signed_four_sphere_witness :
    (![(1 : ℤ), 1, 0, 0] : Fin 4 → ℤ) ≠ ![(0 : ℤ), 0, 1, 1] ∧
      (![(1 : ℤ), 1, 0, 0] : Fin 4 → ℤ) ≠ ![(0 : ℤ), 1, 1, 0] ∧
      (![(0 : ℤ), 0, 1, 1] : Fin 4 → ℤ) ≠ ![(0 : ℤ), 1, 1, 0] ∧
      (![(1 : ℤ), 1, 0, 0] : Fin 4 → ℤ) ≠ ![(1 : ℤ), 0, 0, 1] ∧
      (![(0 : ℤ), 0, 1, 1] : Fin 4 → ℤ) ≠ ![(1 : ℤ), 0, 0, 1] ∧
      (![(0 : ℤ), 1, 1, 0] : Fin 4 → ℤ) ≠ ![(1 : ℤ), 0, 0, 1] := by
  have hinj := injective_signed_four_sphere_family
  exact ⟨fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 1) h) (by decide),
    fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 2) h) (by decide),
    fun h ↦ absurd (hinj (a₁ := 1) (a₂ := 2) h) (by decide),
    fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 3) h) (by decide),
    fun h ↦ absurd (hinj (a₁ := 1) (a₂ := 3) h) (by decide),
    fun h ↦ absurd (hinj (a₁ := 2) (a₂ := 3) h) (by decide)⟩

/-- **Sharpness Theorem 1 (Pointwise Positivity `0 < w i` Is Essential Even When `∑ w i > 0`)**:
on the sphere `baryNormSq = 2` in `Fin 4 → ℤ`, there exist integer weights `w = ![1, 1, -1]`
with strictly positive total weight `∑ i, w i = 1 > 0` and four pairwise distinct sphere vectors
`x₀, x₁, x₂, y` satisfying `IsWeightedBarycenter w x y`. -/
theorem exists_signed_weights_sphere_sharpness :
    ∃ (w : Fin 3 → ℤ) (x : Fin 3 → Fin 4 → ℤ) (y : Fin 4 → ℤ),
      0 < ∑ i : Fin 3, w i ∧ IsWeightedBarycenter w x y ∧
        (∀ i : Fin 3, baryNormSq (x i) = 2) ∧ baryNormSq y = 2 ∧
        Function.Injective ![x 0, x 1, x 2, y] := by
  refine ⟨![(1 : ℤ), 1, -1],
    ![![(1 : ℤ), 1, 0, 0], ![(0 : ℤ), 0, 1, 1], ![(0 : ℤ), 1, 1, 0]],
    ![(1 : ℤ), 0, 0, 1], by simp [Fin.sum_univ_three],
    isWeightedBarycenter_signed_four_sphere_witness, ?_,
    baryNormSq_signed_four_sphere_witness.2.2.2, injective_signed_four_sphere_family⟩
  intro i
  fin_cases i
  · exact baryNormSq_signed_four_sphere_witness.1
  · exact baryNormSq_signed_four_sphere_witness.2.1
  · exact baryNormSq_signed_four_sphere_witness.2.2.1

/-- **Sharpness Theorem 2 (Exterior Bound `R ≤ baryNormSq y` Is Essential on the Ball)**:
on the ball `baryNormSq ≤ 4` in `Fin 2 → ℤ`, `x₀ = ![2, 0]` and `x₁ = ![0, 2]` have strictly
positive weights `w = ![1, 1]` and weighted barycenter `y = ![1, 1]` also inside the ball
`baryNormSq y ≤ 4`, yet both `x₀ ≠ y` and `x₁ ≠ y`. -/
theorem ball_without_ext_bound_sharpness :
    (∀ i : Fin 2, 0 < (![(1 : ℤ), 1] i)) ∧
      IsWeightedBarycenter ![(1 : ℤ), 1] ![![(2 : ℤ), 0], ![(0 : ℤ), 2]] ![(1 : ℤ), 1] ∧
      (∀ i : Fin 2, baryNormSq (![![(2 : ℤ), 0], ![(0 : ℤ), 2]] i) ≤ 4) ∧
      baryNormSq ![(1 : ℤ), 1] ≤ 4 ∧
      (![(2 : ℤ), 0] : Fin 2 → ℤ) ≠ ![(1 : ℤ), 1] ∧
      (![(0 : ℤ), 2] : Fin 2 → ℤ) ≠ ![(1 : ℤ), 1] := by
  refine ⟨by decide, isWeightedBarycenter_midpoint_two_zero_witness, ?_,
    by linarith [baryNormSq_two_zero_witness.2.2], by decide, by decide⟩
  intro i
  fin_cases i
  · exact baryNormSq_two_zero_witness.1.le
  · exact baryNormSq_two_zero_witness.2.1.le

/-- Existential formulation of ball sharpness without the lower bound `R ≤ baryNormSq y`. -/
theorem exists_ball_barycenter_ne_anchor :
    ∃ (w : Fin 2 → ℤ) (x : Fin 2 → Fin 2 → ℤ) (y : Fin 2 → ℤ),
      (∀ i : Fin 2, 0 < w i) ∧ IsWeightedBarycenter w x y ∧
        (∀ i : Fin 2, baryNormSq (x i) ≤ 4) ∧ baryNormSq y ≤ 4 ∧ (∀ i : Fin 2, x i ≠ y) := by
  obtain ⟨hw, hbary, hball, hy, h0, h1⟩ := ball_without_ext_bound_sharpness
  refine ⟨![(1 : ℤ), 1], ![![(2 : ℤ), 0], ![(0 : ℤ), 2]], ![(1 : ℤ), 1], hw, hbary, hball, hy, ?_⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1

end ConcreteWitnessesAndSharpness

end Additive.ConvexShell.BarycenterVariance
