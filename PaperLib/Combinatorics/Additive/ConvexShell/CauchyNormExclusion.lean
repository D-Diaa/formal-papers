module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Lagrange–Cauchy–Schwarz Rigidity and Euclidean Sphere Linear Exclusion

This module develops the discrete inner-product, squared-norm, and Cauchy–Schwarz rigidity calculus
underlying Behrend–Elkin convex-shell constructions in additive combinatorics. Working over the
integer and natural-number coordinate lattices `Fin d → ℤ` and `Fin d → ℕ`, we classify when
weighted vector linear relations `∑ i : Fin k, a i * x i j = 0` admit solutions on a discrete
Euclidean sphere `∑ j : Fin d, x j ^ 2 = R`, and contrast the strict convexity of the `ℓ²` norm
against the failure of progression exclusion on `ℓ¹` and `ℓ^∞` spheres.

## Mathematical overview

1. **Discrete inner product and squared Euclidean norm** (`csDotInt`, `csNormSqInt`):
   bilinearity, symmetry, scalar homogeneity, polarization identities, the discrete parallelogram
   law, positive definiteness, and equal-radius chord identities
   `csNormSqInt (x - y) = 2 * (R - csDotInt x y)` and
   `csNormSqInt (x + y) = 2 * (R + csDotInt x y)`.
2. **Lagrange's identity and equal-radius Cauchy–Schwarz rigidity**:
   the exact algebraic identity
   `2 * (csNormSqInt x * csNormSqInt y - (csDotInt x y) ^ 2) =
     ∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2`,
   the integer Cauchy–Schwarz inequality `(csDotInt x y) ^ 2 ≤ csNormSqInt x * csNormSqInt y`,
   cross-determinant proportionality at equality, equal-radius bounds `|csDotInt x y| ≤ R`, and
   exact sphere rigidity `csDotInt x y = R ↔ x = y` together with antipodal rigidity
   `csDotInt x y = -R ↔ x = -y`.
3. **Balanced single-negative-pivot exclusion (`∑ i, a i = 0`)**:
   for `IsZeroVecLinearRel a x` on a sphere `csNormSqInt (x i) = R`, projecting against a pivot
   `x i₀` with `∀ i ≠ i₀, 0 ≤ a i` and `∑ i, a i = 0` yields the defect identity
   `∑ i ∈ Finset.univ.erase i₀, a i * (R - csDotInt (x i) (x i₀)) = 0`, forcing `x i = x i₀` for
   every index `i ≠ i₀` with `0 < a i`. Specializing gives three-term arithmetic progression
   rigidity (`u + w = 2 • v → u = v ∧ w = v`) and positive-weight convex-combination rigidity.
4. **Dominant-pivot total exclusion (`∑ i ≠ i₀, a i < -a i₀`) and nonnegative-orthant exclusion**:
   when `(∑ i ∈ Finset.univ.erase i₀, a i) < -a i₀` with `∀ i ≠ i₀, 0 ≤ a i` (more generally,
   `(∑ i ∈ Finset.univ.erase i₀, |a i|) < |a i₀|`), Cauchy–Schwarz excludes all solutions—even
   constant ones—on every positive-radius sphere `0 < R`. On the nonnegative orthant `0 ≤ x i j`,
   inner products are nonnegative (`0 ≤ csDotInt x y`), ruling out antipodal pairs and excluding
   every nontrivial nonnegative-weight zero-sum relation (including `a₁ x₁ + a₂ x₂ = 0` with
   `0 < a₁` and `0 < a₂`) on `0 < R`.
5. **Norm comparison and carry-free base-`B` digit evaluation**
   (`csL1NormNat`, `csLInfNormNat`, `csBaseEvalNat`):
   sharp comparison bounds among `ℓ^∞`, `ℓ¹`, and `ℓ²` norms (including the Cauchy–Schwarz bound
   `(csL1NormNat v : ℤ) ^ 2 ≤ d * csNormSqInt (fun j ↦ (v j : ℤ))`), injectivity of
   `csBaseEvalNat B` on `{0, ..., B - 1} ^ d`, and carry-free `ℓ²`-sphere progression exclusion.
6. **Sharpness counterexamples**:
   explicit three-term progressions on the `ℓ¹`-sphere `csL1NormNat v = 2` (`![0, 2]`, `![1, 1]`,
   `![2, 0]`) and the `ℓ^∞`-sphere `csLInfNormNat v = 2` (`![2, 0]`, `![2, 1]`, `![2, 2]`) in
   every base `B ≥ 3`, the zero-radius boundary witness `R = 0` for `x₁ + x₂ - 3 x₃ = 0`, and the
   signed antipodal witness `![1, 0], ![-1, 0]` at `R = 1` for `x₁ + x₂ = 0`.

## Main declarations

* `Additive.ConvexShell.CauchyNormExclusion.csDotInt`,
  `Additive.ConvexShell.CauchyNormExclusion.csNormSqInt`,
  `Additive.ConvexShell.CauchyNormExclusion.lagrange_identity_csDotInt`,
  `Additive.ConvexShell.CauchyNormExclusion.sq_csDotInt_le_mul_csNormSqInt`,
  `Additive.ConvexShell.CauchyNormExclusion.abs_csDotInt_le_of_csNormSqInt_eq`,
  `Additive.ConvexShell.CauchyNormExclusion.csDotInt_eq_radius_iff`,
  `Additive.ConvexShell.CauchyNormExclusion.csDotInt_eq_neg_radius_iff`.
* `Additive.ConvexShell.CauchyNormExclusion.IsZeroVecLinearRel`,
  `Additive.ConvexShell.CauchyNormExclusion.balanced_pivot_defect_sum_eq_zero`,
  `Additive.ConvexShell.CauchyNormExclusion.eq_pivot_of_balanced_nonneg_off_pivot`,
  `Additive.ConvexShell.CauchyNormExclusion.eq_pivot_of_balanced_single_neg_pivot`,
  `Additive.ConvexShell.CauchyNormExclusion.three_ap_sphere_rigidity`,
  `Additive.ConvexShell.CauchyNormExclusion.not_isZeroVecLinearRel_of_dominant_pivot`,
  `Additive.ConvexShell.CauchyNormExclusion.not_binary_pos_rel_of_nonneg_orthant`.
* `Additive.ConvexShell.CauchyNormExclusion.csL1NormNat`,
  `Additive.ConvexShell.CauchyNormExclusion.csLInfNormNat`,
  `Additive.ConvexShell.CauchyNormExclusion.csBaseEvalNat`,
  `Additive.ConvexShell.CauchyNormExclusion.csBaseEvalNat_injective_of_lt_base`,
  `Additive.ConvexShell.CauchyNormExclusion.l1_sphere_fails_three_ap_exclusion`,
  `Additive.ConvexShell.CauchyNormExclusion.linf_sphere_fails_three_ap_exclusion`,
  `Additive.ConvexShell.CauchyNormExclusion.zero_radius_allows_dominant_pivot_rel`,
  `Additive.ConvexShell.CauchyNormExclusion.signed_sphere_allows_binary_pos_rel`.
-/

public section

open Finset
open scoped BigOperators

namespace Additive.ConvexShell.CauchyNormExclusion

/-! ### Discrete Euclidean Inner Product and Squared Norm Calculus -/

section InnerProductAndNormSq

/-- Standard integer dot product `∑ j : Fin d, x j * y j` on the lattice `Fin d → ℤ`. -/
@[expose]
def csDotInt {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ j : Fin d, x j * y j

/-- Squared Euclidean `ℓ²` norm `∑ j : Fin d, x j ^ 2` on the integer lattice `Fin d → ℤ`. -/
@[expose]
def csNormSqInt {d : ℕ} (x : Fin d → ℤ) : ℤ := ∑ j : Fin d, x j ^ 2

/-- Definitional unfolding of `csDotInt`. -/
lemma csDotInt_def {d : ℕ} (x y : Fin d → ℤ) : csDotInt x y = ∑ j : Fin d, x j * y j := rfl

/-- Definitional unfolding of `csNormSqInt`. -/
lemma csNormSqInt_def {d : ℕ} (x : Fin d → ℤ) : csNormSqInt x = ∑ j : Fin d, x j ^ 2 := rfl

/-- Dotting the zero vector on the left yields `0`. -/
@[scoped simp]
lemma csDotInt_zero_left {d : ℕ} (y : Fin d → ℤ) : csDotInt (0 : Fin d → ℤ) y = 0 := by
  simp [csDotInt]

/-- Dotting with the zero vector on the right yields `0`. -/
@[scoped simp]
lemma csDotInt_zero_right {d : ℕ} (x : Fin d → ℤ) : csDotInt x (0 : Fin d → ℤ) = 0 := by
  simp [csDotInt]

/-- Symmetry of the integer dot product `csDotInt`. -/
lemma csDotInt_comm {d : ℕ} (x y : Fin d → ℤ) : csDotInt x y = csDotInt y x := by
  unfold csDotInt
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (y j)

/-- Self inner product equals the squared Euclidean norm `csNormSqInt`. -/
lemma csDotInt_self {d : ℕ} (x : Fin d → ℤ) : csDotInt x x = csNormSqInt x := by
  unfold csDotInt csNormSqInt
  exact Finset.sum_congr rfl fun j _ ↦ (sq (x j)).symm

/-- Left additivity of `csDotInt`. -/
lemma csDotInt_add_left {d : ℕ} (x₁ x₂ y : Fin d → ℤ) :
    csDotInt (x₁ + x₂) y = csDotInt x₁ y + csDotInt x₂ y := by
  unfold csDotInt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ add_mul (x₁ j) (x₂ j) (y j)

/-- Right additivity of `csDotInt`. -/
lemma csDotInt_add_right {d : ℕ} (x y₁ y₂ : Fin d → ℤ) :
    csDotInt x (y₁ + y₂) = csDotInt x y₁ + csDotInt x y₂ := by
  rw [csDotInt_comm, csDotInt_add_left, csDotInt_comm y₁ x, csDotInt_comm y₂ x]

/-- Left negation property of `csDotInt`. -/
@[scoped simp]
lemma csDotInt_neg_left {d : ℕ} (x y : Fin d → ℤ) : csDotInt (-x) y = -csDotInt x y := by
  unfold csDotInt
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ neg_mul (x j) (y j)

/-- Right negation property of `csDotInt`. -/
@[scoped simp]
lemma csDotInt_neg_right {d : ℕ} (x y : Fin d → ℤ) : csDotInt x (-y) = -csDotInt x y := by
  rw [csDotInt_comm, csDotInt_neg_left, csDotInt_comm y x]

/-- Left subtraction linearity of `csDotInt`. -/
lemma csDotInt_sub_left {d : ℕ} (x₁ x₂ y : Fin d → ℤ) :
    csDotInt (x₁ - x₂) y = csDotInt x₁ y - csDotInt x₂ y := by
  rw [sub_eq_add_neg, csDotInt_add_left, csDotInt_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `csDotInt`. -/
lemma csDotInt_sub_right {d : ℕ} (x y₁ y₂ : Fin d → ℤ) :
    csDotInt x (y₁ - y₂) = csDotInt x y₁ - csDotInt x y₂ := by
  rw [sub_eq_add_neg, csDotInt_add_right, csDotInt_neg_right, ← sub_eq_add_neg]

/-- Left `ℤ`-scalar homogeneity of `csDotInt`. -/
lemma csDotInt_smul_left {d : ℕ} (c : ℤ) (x y : Fin d → ℤ) :
    csDotInt (c • x) y = c * csDotInt x y := by
  unfold csDotInt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc c (x j) (y j)

/-- Right `ℤ`-scalar homogeneity of `csDotInt`. -/
lemma csDotInt_smul_right {d : ℕ} (c : ℤ) (x y : Fin d → ℤ) :
    csDotInt x (c • y) = c * csDotInt x y := by
  rw [csDotInt_comm, csDotInt_smul_left, csDotInt_comm y x]

/-- Distributivity of `csDotInt` over a finite weighted sum of integer lattice vectors. -/
lemma csDotInt_weighted_sum_left {k d : ℕ} (a : Fin k → ℤ) (x : Fin k → Fin d → ℤ)
    (y : Fin d → ℤ) :
    csDotInt (fun j ↦ ∑ i : Fin k, a i * x i j) y =
      ∑ i : Fin k, a i * csDotInt (x i) y := by
  unfold csDotInt
  have hswap :
      (∑ j : Fin d, (∑ i : Fin k, a i * x i j) * y j) =
        ∑ j : Fin d, ∑ i : Fin k, a i * (x i j * y j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc (a i) (x i j) (y j)
  rw [hswap, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ (a i)).symm

/-- Explicit two-coordinate formula for `csDotInt` on `Fin 2 → ℤ`. -/
lemma csDotInt_fin2 (a₁ a₂ b₁ b₂ : ℤ) :
    csDotInt ![a₁, a₂] ![b₁, b₂] = a₁ * b₁ + a₂ * b₂ := by
  simp [csDotInt, Fin.sum_univ_two]

/-- Concrete inner-product evaluation on the orthogonal pair `![3, 4]` and `![4, -3]`. -/
lemma csDotInt_pythagorean_orthog : csDotInt ![3, 4] ![4, -3] = 0 := by
  rw [csDotInt_fin2]
  norm_num

/-- The squared Euclidean norm of the zero vector is `0`. -/
@[scoped simp]
lemma csNormSqInt_zero {d : ℕ} : csNormSqInt (0 : Fin d → ℤ) = 0 := by
  simp [csNormSqInt]

/-- Negation invariance of `csNormSqInt`. -/
@[scoped simp]
lemma csNormSqInt_neg {d : ℕ} (x : Fin d → ℤ) : csNormSqInt (-x) = csNormSqInt x := by
  unfold csNormSqInt
  exact Finset.sum_congr rfl fun j _ ↦ neg_sq (x j)

/-- Quadratic scaling of `csNormSqInt` under integer scalar multiplication. -/
lemma csNormSqInt_smul {d : ℕ} (c : ℤ) (x : Fin d → ℤ) :
    csNormSqInt (c • x) = c ^ 2 * csNormSqInt x := by
  unfold csNormSqInt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_pow c (x j) 2

/-- Explicit two-coordinate formula for `csNormSqInt` on `Fin 2 → ℤ`. -/
lemma csNormSqInt_fin2 (a₁ a₂ : ℤ) : csNormSqInt ![a₁, a₂] = a₁ ^ 2 + a₂ ^ 2 := by
  simp [csNormSqInt, Fin.sum_univ_two]

/-- Concrete squared-norm witness on the Pythagorean lattice vector `![3, 4]`. -/
lemma csNormSqInt_three_four : csNormSqInt ![3, 4] = 25 := by
  rw [csNormSqInt_fin2]
  norm_num

/-- Nonnegativity of the squared Euclidean norm `csNormSqInt` on `Fin d → ℤ`. -/
lemma csNormSqInt_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ csNormSqInt x :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)

/-- Each squared coordinate `(x j) ^ 2` is bounded above by `csNormSqInt x`. -/
lemma sq_coord_le_csNormSqInt {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    x j ^ 2 ≤ csNormSqInt x :=
  Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)

/-- Positive definiteness of `csNormSqInt`: `csNormSqInt x = 0` if and only if `x = 0`. -/
lemma csNormSqInt_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} : csNormSqInt x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin d)), x j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp hx
    funext j
    exact sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
  · rintro rfl
    exact csNormSqInt_zero

/-- Strict positivity characterization of `csNormSqInt`: `0 < csNormSqInt x` iff `x ≠ 0`. -/
lemma csNormSqInt_pos_iff {d : ℕ} {x : Fin d → ℤ} : 0 < csNormSqInt x ↔ x ≠ 0 := by
  constructor
  · intro hpos hzero
    rw [hzero, csNormSqInt_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hnonneg : 0 ≤ csNormSqInt x := csNormSqInt_nonneg x
    have hneq : csNormSqInt x ≠ 0 := mt csNormSqInt_eq_zero_iff.mp hne
    omega

/-- Polarization identity for the squared norm of a difference `x - y`. -/
lemma csNormSqInt_sub {d : ℕ} (x y : Fin d → ℤ) :
    csNormSqInt (x - y) = csNormSqInt x + csNormSqInt y - 2 * csDotInt x y := by
  rw [← csDotInt_self, csDotInt_sub_left, csDotInt_sub_right, csDotInt_sub_right]
  rw [csDotInt_self, csDotInt_self, csDotInt_comm y x]
  ring

/-- Polarization identity for the squared norm of a sum `x + y`. -/
lemma csNormSqInt_add {d : ℕ} (x y : Fin d → ℤ) :
    csNormSqInt (x + y) = csNormSqInt x + csNormSqInt y + 2 * csDotInt x y := by
  rw [← csDotInt_self, csDotInt_add_left, csDotInt_add_right, csDotInt_add_right]
  rw [csDotInt_self, csDotInt_self, csDotInt_comm y x]
  ring

/-- Discrete Euclidean parallelogram law for `csNormSqInt`. -/
lemma csNormSqInt_add_add_csNormSqInt_sub {d : ℕ} (x y : Fin d → ℤ) :
    csNormSqInt (x + y) + csNormSqInt (x - y) = 2 * (csNormSqInt x + csNormSqInt y) := by
  rw [csNormSqInt_add, csNormSqInt_sub]
  ring

/-- Equal-radius difference identity: if `x` and `y` both lie on `csNormSqInt = R`, then
`csNormSqInt (x - y) = 2 * (R - csDotInt x y)`. -/
lemma csNormSqInt_sub_of_eq_radius {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) :
    csNormSqInt (x - y) = 2 * (R - csDotInt x y) := by
  rw [csNormSqInt_sub, hx, hy]
  ring

/-- Equal-radius sum identity: if `x` and `y` both lie on `csNormSqInt = R`, then
`csNormSqInt (x + y) = 2 * (R + csDotInt x y)`. -/
lemma csNormSqInt_add_of_eq_radius {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) :
    csNormSqInt (x + y) = 2 * (R + csDotInt x y) := by
  rw [csNormSqInt_add, hx, hy]
  ring

end InnerProductAndNormSq

/-! ### Discrete Lagrange Identity and Equal-Radius Cauchy–Schwarz Rigidity -/

section LagrangeAndCauchySchwarz

/-- **Discrete Lagrange Identity**: twice the Cauchy–Schwarz deficit
`csNormSqInt x * csNormSqInt y - (csDotInt x y) ^ 2` equals the double sum of squared `2 × 2`
cross-determinants `∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2`. -/
theorem lagrange_identity_csDotInt {d : ℕ} (x y : Fin d → ℤ) :
    2 * (csNormSqInt x * csNormSqInt y - (csDotInt x y) ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2 := by
  have hexp :
      (∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, x i ^ 2 * y j ^ 2) +
          (∑ i : Fin d, ∑ j : Fin d, x j ^ 2 * y i ^ 2) -
          (∑ i : Fin d, ∑ j : Fin d, 2 * ((x i * y i) * (x j * y j))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm1 :
      (∑ i : Fin d, ∑ j : Fin d, x i ^ 2 * y j ^ 2) = csNormSqInt x * csNormSqInt y := by
    unfold csNormSqInt
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ (x i ^ 2)).symm
  have hterm2 :
      (∑ i : Fin d, ∑ j : Fin d, x j ^ 2 * y i ^ 2) = csNormSqInt x * csNormSqInt y := by
    rw [Finset.sum_comm]
    exact hterm1
  have hdot_sq :
      (∑ i : Fin d, ∑ j : Fin d, (x i * y i) * (x j * y j)) = (csDotInt x y) ^ 2 := by
    unfold csDotInt
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ (x i * y i)).symm
  have hterm3 :
      (∑ i : Fin d, ∑ j : Fin d, 2 * ((x i * y i) * (x j * y j))) =
        2 * (csDotInt x y) ^ 2 := by
    rw [← hdot_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ 2).symm
  rw [hexp, hterm1, hterm2, hterm3]
  ring

/-- **Integer Cauchy–Schwarz Inequality**: for any lattice vectors `x y : Fin d → ℤ`,
`(csDotInt x y) ^ 2 ≤ csNormSqInt x * csNormSqInt y`. -/
theorem sq_csDotInt_le_mul_csNormSqInt {d : ℕ} (x y : Fin d → ℤ) :
    (csDotInt x y) ^ 2 ≤ csNormSqInt x * csNormSqInt y := by
  have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (x i * y j - x j * y i)
  rw [← lagrange_identity_csDotInt] at hnonneg
  linarith

/-- **Proportional Cauchy–Schwarz Equality Characterization**: `(csDotInt x y) ^ 2` attains
`csNormSqInt x * csNormSqInt y` if and only if all `2 × 2` cross-determinants vanish, i.e.,
`x i * y j = x j * y i` for all `i, j : Fin d`. -/
theorem sq_csDotInt_eq_mul_csNormSqInt_iff {d : ℕ} {x y : Fin d → ℤ} :
    (csDotInt x y) ^ 2 = csNormSqInt x * csNormSqInt y ↔
      ∀ i j : Fin d, x i * y j = x j * y i := by
  have hlag := lagrange_identity_csDotInt x y
  constructor
  · intro heq i j
    have hzero : (∑ a : Fin d, ∑ b : Fin d, (x a * y b - x b * y a) ^ 2) = 0 := by
      linarith
    have hrow :
        ∀ a ∈ (Finset.univ : Finset (Fin d)),
          (∑ b : Fin d, (x a * y b - x b * y a) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hzero
    have hcell :
        ∀ b ∈ (Finset.univ : Finset (Fin d)), (x i * y b - x b * y i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp
        (hrow i (Finset.mem_univ i))
    have hsub : x i * y j - x j * y i = 0 :=
      sq_eq_zero_iff.mp (hcell j (Finset.mem_univ j))
    linarith
  · intro hdet
    have hzero : (∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hdet i j, sub_self, sq, mul_zero]
    linarith

/-- Upper inner-product bound on an equal-radius Euclidean sphere: if `csNormSqInt x = R` and
`csNormSqInt y = R`, then `csDotInt x y ≤ R`. -/
lemma csDotInt_le_of_csNormSqInt_eq {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) : csDotInt x y ≤ R := by
  have hsub := csNormSqInt_sub_of_eq_radius hx hy
  have hnonneg := csNormSqInt_nonneg (x - y)
  linarith

/-- Lower inner-product bound on an equal-radius Euclidean sphere: if `csNormSqInt x = R` and
`csNormSqInt y = R`, then `-R ≤ csDotInt x y`. -/
lemma neg_le_csDotInt_of_csNormSqInt_eq {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) : -R ≤ csDotInt x y := by
  have hadd := csNormSqInt_add_of_eq_radius hx hy
  have hnonneg := csNormSqInt_nonneg (x + y)
  linarith

/-- **Equal-Radius Cauchy–Schwarz Absolute Bound**: if `csNormSqInt x = R` and
`csNormSqInt y = R`, then `|csDotInt x y| ≤ R`. -/
theorem abs_csDotInt_le_of_csNormSqInt_eq {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) : |csDotInt x y| ≤ R :=
  abs_le.mpr ⟨neg_le_csDotInt_of_csNormSqInt_eq hx hy, csDotInt_le_of_csNormSqInt_eq hx hy⟩

/-- **Equal-Radius Positive Cauchy–Schwarz Rigidity**: for sphere points `csNormSqInt x = R` and
`csNormSqInt y = R`, `csDotInt x y = R` holds if and only if `x = y`. -/
theorem csDotInt_eq_radius_iff {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) : csDotInt x y = R ↔ x = y := by
  have hsub := csNormSqInt_sub_of_eq_radius hx hy
  constructor
  · intro hdot
    have hnorm_zero : csNormSqInt (x - y) = 0 := by linarith
    exact sub_eq_zero.mp (csNormSqInt_eq_zero_iff.mp hnorm_zero)
  · rintro rfl
    rw [csDotInt_self, hx]

/-- **Equal-Radius Antipodal Cauchy–Schwarz Rigidity**: for sphere points `csNormSqInt x = R` and
`csNormSqInt y = R`, `csDotInt x y = -R` holds if and only if `x = -y`. -/
theorem csDotInt_eq_neg_radius_iff {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) : csDotInt x y = -R ↔ x = -y := by
  have hadd := csNormSqInt_add_of_eq_radius hx hy
  constructor
  · intro hdot
    have hnorm_zero : csNormSqInt (x + y) = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left (csNormSqInt_eq_zero_iff.mp hnorm_zero)
  · rintro rfl
    rw [csDotInt_neg_left, csDotInt_self, hy]

/-- Distinct points on `csNormSqInt = R` have strictly smaller inner product `csDotInt x y < R`. -/
lemma csDotInt_lt_radius_of_ne {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) (hne : x ≠ y) : csDotInt x y < R := by
  have hle := csDotInt_le_of_csNormSqInt_eq hx hy
  have hneq : csDotInt x y ≠ R := mt (csDotInt_eq_radius_iff hx hy).mp hne
  omega

/-- Combined modulus equality rigidity on `csNormSqInt = R`: `|csDotInt x y| = R` iff `x = y` or
`x = -y`. -/
theorem abs_csDotInt_eq_radius_iff {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hx : csNormSqInt x = R) (hy : csNormSqInt y = R) :
    |csDotInt x y| = R ↔ x = y ∨ x = -y := by
  have hR : 0 ≤ R := hx ▸ csNormSqInt_nonneg x
  rw [abs_eq hR, csDotInt_eq_radius_iff hx hy, csDotInt_eq_neg_radius_iff hx hy]

end LagrangeAndCauchySchwarz

/-! ### Weighted Vector Linear Relations and Balanced Single-Negative-Pivot Exclusion -/

section BalancedLinearExclusion

/-- Homogeneous weighted vector linear relation `∑ i : Fin k, a i * x i = 0` in `Fin d → ℤ`,
expressed coordinatewise as `∀ j : Fin d, ∑ i : Fin k, a i * x i j = 0`. -/
@[expose]
def IsZeroVecLinearRel {k d : ℕ} (a : Fin k → ℤ) (x : Fin k → Fin d → ℤ) : Prop :=
  ∀ j : Fin d, ∑ i : Fin k, a i * x i j = 0

/-- Definitional unfolding of `IsZeroVecLinearRel`. -/
lemma isZeroVecLinearRel_def {k d : ℕ} (a : Fin k → ℤ) (x : Fin k → Fin d → ℤ) :
    IsZeroVecLinearRel a x = (∀ j : Fin d, ∑ i : Fin k, a i * x i j = 0) := rfl

/-- Coordinatewise characterization of `IsZeroVecLinearRel`. -/
lemma isZeroVecLinearRel_iff {k d : ℕ} {a : Fin k → ℤ} {x : Fin k → Fin d → ℤ} :
    IsZeroVecLinearRel a x ↔ ∀ j : Fin d, ∑ i : Fin k, a i * x i j = 0 := Iff.rfl

/-- Zero weight vector satisfies `IsZeroVecLinearRel 0 x` for every vector family `x`. -/
@[scoped simp]
lemma isZeroVecLinearRel_zero_weights {k d : ℕ} (x : Fin k → Fin d → ℤ) :
    IsZeroVecLinearRel (0 : Fin k → ℤ) x := fun _ ↦ by simp

/-- Zero vector family satisfies `IsZeroVecLinearRel a 0` for every weight vector `a`. -/
@[scoped simp]
lemma isZeroVecLinearRel_zero_vecs {k d : ℕ} (a : Fin k → ℤ) :
    IsZeroVecLinearRel a (0 : Fin k → Fin d → ℤ) := fun _ ↦ by simp

/-- Every balanced weight vector (`∑ i, a i = 0`) annihilates every constant vector family
`fun _ ↦ v`. -/
lemma isZeroVecLinearRel_const_of_sum_eq_zero {k d : ℕ} {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) (v : Fin d → ℤ) :
    IsZeroVecLinearRel a (fun _ ↦ v) := by
  intro j
  rw [← Finset.sum_mul, ha, zero_mul]

/-- Scaling weights by an integer `c` preserves `IsZeroVecLinearRel`. -/
lemma IsZeroVecLinearRel.smul_weights {k d : ℕ} {a : Fin k → ℤ} {x : Fin k → Fin d → ℤ}
    (hrel : IsZeroVecLinearRel a x) (c : ℤ) : IsZeroVecLinearRel (c • a) x := by
  intro j
  have hfac : (∑ i : Fin k, (c • a) i * x i j) = c * ∑ i : Fin k, a i * x i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc c (a i) (x i j)
  rw [hfac, hrel j, mul_zero]

/-- Explicit two-term characterization of `IsZeroVecLinearRel` on `Fin 2`. -/
lemma isZeroVecLinearRel_fin2_iff {d : ℕ} {a₁ a₂ : ℤ} {u v : Fin d → ℤ} :
    IsZeroVecLinearRel ![a₁, a₂] ![u, v] ↔ ∀ j : Fin d, a₁ * u j + a₂ * v j = 0 := by
  simp [IsZeroVecLinearRel, Fin.sum_univ_two]

/-- Explicit three-term characterization of `IsZeroVecLinearRel` on `Fin 3`. -/
lemma isZeroVecLinearRel_fin3_iff {d : ℕ} {a₁ a₂ a₃ : ℤ} {u v w : Fin d → ℤ} :
    IsZeroVecLinearRel ![a₁, a₂, a₃] ![u, v, w] ↔
      ∀ j : Fin d, a₁ * u j + a₂ * v j + a₃ * w j = 0 := by
  simp [IsZeroVecLinearRel, Fin.sum_univ_three]

/-- **Inner-Product Projection of a Linear Relation**: if `IsZeroVecLinearRel a x` holds, then
dotting against any test vector `y : Fin d → ℤ` gives `∑ i : Fin k, a i * csDotInt (x i) y = 0`. -/
lemma IsZeroVecLinearRel.sum_mul_csDotInt_eq_zero {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} (hrel : IsZeroVecLinearRel a x) (y : Fin d → ℤ) :
    ∑ i : Fin k, a i * csDotInt (x i) y = 0 := by
  rw [← csDotInt_weighted_sum_left]
  have hzero : (fun j : Fin d ↦ ∑ i : Fin k, a i * x i j) = 0 := funext hrel
  rw [hzero, csDotInt_zero_left]

/-- Isolating pivot `i₀` in an inner-product projection yields
`∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) y = (-a i₀) * csDotInt (x i₀) y`. -/
lemma IsZeroVecLinearRel.erase_pivot_sum_csDotInt {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} (hrel : IsZeroVecLinearRel a x) (i₀ : Fin k) (y : Fin d → ℤ) :
    (∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) y) = (-a i₀) * csDotInt (x i₀) y := by
  have htot := hrel.sum_mul_csDotInt_eq_zero y
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at htot
  linarith

/-- Isolating pivot `i₀` and dotting with `x i₀` on `csNormSqInt (x i₀) = R` yields
`∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) (x i₀) = (-a i₀) * R`. -/
lemma IsZeroVecLinearRel.erase_pivot_sum_csDotInt_self {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} (hrel : IsZeroVecLinearRel a x) (i₀ : Fin k)
    (hx₀ : csNormSqInt (x i₀) = R) :
    (∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) (x i₀)) = (-a i₀) * R := by
  rw [hrel.erase_pivot_sum_csDotInt i₀ (x i₀), csDotInt_self, hx₀]

/-- **Balanced Pivot Defect Identity**: for any balanced weight vector (`∑ i, a i = 0`) and any
pivot `i₀ : Fin k` with `csNormSqInt (x i₀) = R`, `IsZeroVecLinearRel a x` implies
`∑ i ∈ Finset.univ.erase i₀, a i * (R - csDotInt (x i) (x i₀)) = 0`. -/
theorem balanced_pivot_defect_sum_eq_zero {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} (ha_sum : ∑ i : Fin k, a i = 0) (i₀ : Fin k)
    (hx₀ : csNormSqInt (x i₀) = R) (hrel : IsZeroVecLinearRel a x) :
    (∑ i ∈ Finset.univ.erase i₀, a i * (R - csDotInt (x i) (x i₀))) = 0 := by
  have ha_erase : (∑ i ∈ Finset.univ.erase i₀, a i) = -a i₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
    linarith
  have hproj := hrel.erase_pivot_sum_csDotInt_self i₀ hx₀
  have hexp :
      (∑ i ∈ Finset.univ.erase i₀, a i * (R - csDotInt (x i) (x i₀))) =
        (∑ i ∈ Finset.univ.erase i₀, a i) * R -
          ∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) (x i₀) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub (a i) R (csDotInt (x i) (x i₀))
  rw [hexp, ha_erase, hproj, sub_self]

/-- Squared-distance form of the balanced pivot defect identity on `csNormSqInt (x i) = R`:
`∑ i ∈ Finset.univ.erase i₀, a i * csNormSqInt (x i - x i₀) = 0`. -/
lemma balanced_pivot_normSq_sub_sum_eq_zero {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} (ha_sum : ∑ i : Fin k, a i = 0) (i₀ : Fin k)
    (hx : ∀ i : Fin k, csNormSqInt (x i) = R) (hrel : IsZeroVecLinearRel a x) :
    (∑ i ∈ Finset.univ.erase i₀, a i * csNormSqInt (x i - x i₀)) = 0 := by
  have hdef := balanced_pivot_defect_sum_eq_zero ha_sum i₀ (hx i₀) hrel
  have hrew :
      (∑ i ∈ Finset.univ.erase i₀, a i * csNormSqInt (x i - x i₀)) =
        2 * ∑ i ∈ Finset.univ.erase i₀, a i * (R - csDotInt (x i) (x i₀)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [csNormSqInt_sub_of_eq_radius (hx i) (hx i₀)]
    ring
  rw [hrew, hdef, mul_zero]

/-- **Balanced Off-Pivot Nonnegativity Exclusion**: if `∀ j ≠ i₀, 0 ≤ a j`, `∑ j, a j = 0`,
`∀ j, csNormSqInt (x j) = R`, and `IsZeroVecLinearRel a x`, then every index `i ≠ i₀` with
strictly positive weight `0 < a i` satisfies `x i = x i₀`. -/
theorem eq_pivot_of_balanced_nonneg_off_pivot {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k}
    (ha_nonneg : ∀ j : Fin k, j ≠ i₀ → 0 ≤ a j) (ha_sum : ∑ j : Fin k, a j = 0)
    (hx : ∀ j : Fin k, csNormSqInt (x j) = R) (hrel : IsZeroVecLinearRel a x)
    {i : Fin k} (hi : i ≠ i₀) (hai : 0 < a i) : x i = x i₀ := by
  have hdef := balanced_pivot_defect_sum_eq_zero ha_sum i₀ (hx i₀) hrel
  have hterm_nonneg :
      ∀ j ∈ Finset.univ.erase i₀, 0 ≤ a j * (R - csDotInt (x j) (x i₀)) := fun j hj ↦
    mul_nonneg (ha_nonneg j (Finset.ne_of_mem_erase hj))
      (sub_nonneg.mpr (csDotInt_le_of_csNormSqInt_eq (hx j) (hx i₀)))
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdef
  have hprod_zero := hall_zero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hsub_zero : R - csDotInt (x i) (x i₀) = 0 := by
    rcases mul_eq_zero.mp hprod_zero with ha_zero | hsub
    · omega
    · exact hsub
  exact (csDotInt_eq_radius_iff (hx i) (hx i₀)).mp (by linarith)

/-- A balanced weight vector with a strictly negative pivot `a i₀ < 0` and nonnegative off-pivot
weights possesses at least one off-pivot index `i ≠ i₀` with `0 < a i`. -/
lemma exists_pos_off_pivot_of_balanced_neg_pivot {k : ℕ} {a : Fin k → ℤ} {i₀ : Fin k}
    (ha_neg : a i₀ < 0) (ha_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i)
    (ha_sum : ∑ i : Fin k, a i = 0) : ∃ i : Fin k, i ≠ i₀ ∧ 0 < a i := by
  by_contra hnone
  push Not at hnone
  have herase_zero : (∑ i ∈ Finset.univ.erase i₀, a i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hle : a i ≤ 0 := hnone i hi_ne
    have hge : 0 ≤ a i := ha_nonneg i hi_ne
    omega
  have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
  linarith

/-- **Single-Negative-Pivot Balanced Relation Exclusion**: if `i₀ : Fin k` satisfies
`a i₀ < 0`, `∀ i ≠ i₀, 0 ≤ a i`, and `∑ i : Fin k, a i = 0`, then for any sphere family
`∀ i, csNormSqInt (x i) = R` satisfying `IsZeroVecLinearRel a x`, there exists `i ≠ i₀` with
`0 < a i`, and *every* `i ≠ i₀` with `0 < a i` collapses to the pivot (`x i = x i₀`). -/
theorem eq_pivot_of_balanced_single_neg_pivot {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k}
    (ha_neg : a i₀ < 0) (ha_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i)
    (ha_sum : ∑ i : Fin k, a i = 0) (hx : ∀ i : Fin k, csNormSqInt (x i) = R)
    (hrel : IsZeroVecLinearRel a x) :
    (∃ i : Fin k, i ≠ i₀ ∧ 0 < a i) ∧ ∀ i : Fin k, i ≠ i₀ → 0 < a i → x i = x i₀ :=
  ⟨exists_pos_off_pivot_of_balanced_neg_pivot ha_neg ha_nonneg ha_sum,
    fun _ hi hai ↦ eq_pivot_of_balanced_nonneg_off_pivot ha_nonneg ha_sum hx hrel hi hai⟩

/-- Constant-family collapse when every off-pivot weight is strictly positive (`∀ i ≠ i₀, 0 < a i`)
and `∑ i, a i = 0`: every `x i` equals `x i₀`. -/
theorem eq_pivot_forall_of_balanced_pos_off_pivot {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k}
    (ha_pos : ∀ i : Fin k, i ≠ i₀ → 0 < a i) (ha_sum : ∑ i : Fin k, a i = 0)
    (hx : ∀ i : Fin k, csNormSqInt (x i) = R) (hrel : IsZeroVecLinearRel a x) (i : Fin k) :
    x i = x i₀ := by
  by_cases hi : i = i₀
  · rw [hi]
  · exact eq_pivot_of_balanced_nonneg_off_pivot
      (fun j hj ↦ (ha_pos j hj).le) ha_sum hx hrel hi (ha_pos i hi)

/-- **Three-Term Arithmetic Progression Exclusion on Euclidean Spheres**: if `u, v, w : Fin d → ℤ`
all lie on `csNormSqInt = R` and satisfy `u + w = 2 • v`, then `u = v` and `w = v`. -/
theorem three_ap_sphere_rigidity {d : ℕ} {u v w : Fin d → ℤ} {R : ℤ}
    (hu : csNormSqInt u = R) (hv : csNormSqInt v = R) (hw : csNormSqInt w = R)
    (hap : u + w = (2 : ℤ) • v) : u = v ∧ w = v := by
  let a : Fin 3 → ℤ := ![1, -2, 1]
  let x : Fin 3 → Fin d → ℤ := ![u, v, w]
  have ha_pos : ∀ i : Fin 3, i ≠ 1 → 0 < a i := by
    intro i hi
    fin_cases i
    · decide
    · exact (hi rfl).elim
    · decide
  have ha_sum : ∑ i : Fin 3, a i = 0 := by simp [a, Fin.sum_univ_three]
  have hx : ∀ i : Fin 3, csNormSqInt (x i) = R := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have hrel : IsZeroVecLinearRel a x := by
    rw [isZeroVecLinearRel_fin3_iff]
    intro j
    have hj := congr_fun hap j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    linarith
  exact ⟨eq_pivot_forall_of_balanced_pos_off_pivot ha_pos ha_sum hx hrel 0,
    eq_pivot_forall_of_balanced_pos_off_pivot ha_pos ha_sum hx hrel 2⟩

/-- **Behrend–Elkin Positive-Weight Convex Combination Sphere Rigidity**: if positive integer
weights `w : Fin m → ℤ` (`∀ i, 0 < w i`) and sphere vectors `x : Fin m → Fin d → ℤ`,
`x₀ : Fin d → ℤ` on `csNormSqInt = R` satisfy
`∀ j, ∑ i, w i * x i j = (∑ i, w i) * x₀ j`, then `x i = x₀` for every `i : Fin m`. -/
theorem convex_combination_sphere_rigidity {m d : ℕ} {w : Fin m → ℤ}
    {x : Fin m → Fin d → ℤ} {x₀ : Fin d → ℤ} {R : ℤ}
    (hw : ∀ i : Fin m, 0 < w i) (hx : ∀ i : Fin m, csNormSqInt (x i) = R)
    (hx₀ : csNormSqInt x₀ = R)
    (hconv : ∀ j : Fin d, (∑ i : Fin m, w i * x i j) = (∑ i : Fin m, w i) * x₀ j) :
    ∀ i : Fin m, x i = x₀ := by
  let a : Fin (m + 1) → ℤ := Fin.snoc w (-(∑ i : Fin m, w i))
  let pts : Fin (m + 1) → Fin d → ℤ := Fin.snoc x x₀
  have ha_pos : ∀ idx : Fin (m + 1), idx ≠ Fin.last m → 0 < a idx := by
    intro idx hne
    rcases Fin.eq_castSucc_or_eq_last idx with ⟨i, rfl⟩ | rfl
    · simpa [a, Fin.snoc_castSucc] using hw i
    · exact (hne rfl).elim
  have ha_sum : ∑ idx : Fin (m + 1), a idx = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [a]
  have hpts : ∀ idx : Fin (m + 1), csNormSqInt (pts idx) = R := by
    intro idx
    rcases Fin.eq_castSucc_or_eq_last idx with ⟨i, rfl⟩ | rfl
    · simpa [pts, Fin.snoc_castSucc] using hx i
    · simpa [pts, Fin.snoc_last] using hx₀
  have hrel : IsZeroVecLinearRel a pts := by
    intro j
    rw [Fin.sum_univ_castSucc]
    simp only [a, pts, Fin.snoc_castSucc, Fin.snoc_last]
    linarith [hconv j]
  intro i
  have heq := eq_pivot_forall_of_balanced_pos_off_pivot ha_pos ha_sum hpts hrel i.castSucc
  simpa [pts, Fin.snoc_castSucc, Fin.snoc_last] using heq

end BalancedLinearExclusion

/-! ### Dominant-Pivot Total Exclusion and Nonnegative-Orthant Antipodal Exclusion -/

section DominantAndNonnegExclusion

/-- Key Cauchy–Schwarz upper bound on the off-pivot inner-product sum when off-pivot weights are
nonnegative: `(-a i₀) * R ≤ (∑ i ∈ Finset.univ.erase i₀, a i) * R`. -/
lemma neg_pivot_mul_radius_le_erase_sum_mul_radius {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k}
    (ha_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i) (hx : ∀ i : Fin k, csNormSqInt (x i) = R)
    (hrel : IsZeroVecLinearRel a x) :
    (-a i₀) * R ≤ (∑ i ∈ Finset.univ.erase i₀, a i) * R := by
  rw [← hrel.erase_pivot_sum_csDotInt_self i₀ (hx i₀), Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (csDotInt_le_of_csNormSqInt_eq (hx i) (hx i₀)) (ha_nonneg i (Finset.ne_of_mem_erase hi))

/-- **Dominant-Pivot Total Exclusion on Positive-Radius Spheres**: if `i₀ : Fin k`
satisfies `∀ i ≠ i₀, 0 ≤ a i` and `(∑ i ∈ Finset.univ.erase i₀, a i) < -a i₀`, then on every
Euclidean sphere of positive radius `0 < R` and for every family `x` with
`∀ i, csNormSqInt (x i) = R`, `¬ IsZeroVecLinearRel a x`. -/
theorem not_isZeroVecLinearRel_of_dominant_pivot {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k}
    (ha_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i)
    (ha_dom : (∑ i ∈ Finset.univ.erase i₀, a i) < -a i₀) (hR : 0 < R)
    (hx : ∀ i : Fin k, csNormSqInt (x i) = R) : ¬ IsZeroVecLinearRel a x := by
  intro hrel
  have hle := neg_pivot_mul_radius_le_erase_sum_mul_radius ha_nonneg hx hrel
  have hlt := mul_lt_mul_of_pos_right ha_dom hR
  linarith

/-- Existential form of dominant-pivot total exclusion: under
`(∑ i ∈ Finset.univ.erase i₀, a i) < -a i₀` with `∀ i ≠ i₀, 0 ≤ a i` and `0 < R`, no sphere
family `x` on `csNormSqInt = R` satisfies `IsZeroVecLinearRel a x`. -/
theorem not_exists_sphere_zeroVecLinearRel_of_dominant_pivot {k d : ℕ} {a : Fin k → ℤ}
    {R : ℤ} {i₀ : Fin k} (ha_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i)
    (ha_dom : (∑ i ∈ Finset.univ.erase i₀, a i) < -a i₀) (hR : 0 < R) :
    ¬ ∃ x : Fin k → Fin d → ℤ,
      (∀ i : Fin k, csNormSqInt (x i) = R) ∧ IsZeroVecLinearRel a x := by
  rintro ⟨x, hx, hrel⟩
  exact not_isZeroVecLinearRel_of_dominant_pivot ha_nonneg ha_dom hR hx hrel

/-- **Signed-Weight Strict Diagonal Dominance Total Exclusion**: for arbitrary signed weights
`a : Fin k → ℤ`, if `(∑ i ∈ Finset.univ.erase i₀, |a i|) < |a i₀|` and `0 < R`, then no family `x`
with `∀ i, csNormSqInt (x i) = R` satisfies `IsZeroVecLinearRel a x`. -/
theorem not_isZeroVecLinearRel_of_sum_abs_lt_abs_pivot {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k}
    (ha_abs_dom : (∑ i ∈ Finset.univ.erase i₀, |a i|) < |a i₀|) (hR : 0 < R)
    (hx : ∀ i : Fin k, csNormSqInt (x i) = R) : ¬ IsZeroVecLinearRel a x := by
  intro hrel
  have hproj := hrel.erase_pivot_sum_csDotInt_self i₀ (hx i₀)
  have habs_eq :
      |a i₀| * R = |∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) (x i₀)| := by
    rw [← abs_neg (a i₀), ← abs_of_pos hR, ← abs_mul, hproj]
  have habs_le :
      |∑ i ∈ Finset.univ.erase i₀, a i * csDotInt (x i) (x i₀)| ≤
        (∑ i ∈ Finset.univ.erase i₀, |a i|) * R := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_csDotInt_le_of_csNormSqInt_eq (hx i) (hx i₀)) (abs_nonneg (a i))
  have hlt := mul_lt_mul_of_pos_right ha_abs_dom hR
  linarith

/-- The non-balanced relation `x₁ + x₂ - 3 x₃ = 0` (`1 + 1 < 3`) has no solution on any
positive-radius sphere `0 < R`. -/
theorem not_sphere_rel_one_one_neg_three {d : ℕ} {u v w : Fin d → ℤ} {R : ℤ}
    (hR : 0 < R) (hu : csNormSqInt u = R) (hv : csNormSqInt v = R) (hw : csNormSqInt w = R) :
    ¬ IsZeroVecLinearRel ![1, 1, -3] ![u, v, w] := by
  have ha_nonneg : ∀ i : Fin 3, i ≠ 2 → 0 ≤ (![1, 1, -3] : Fin 3 → ℤ) i := by
    intro i hi
    fin_cases i
    · decide
    · decide
    · exact (hi rfl).elim
  have ha_dom :
      (∑ i ∈ Finset.univ.erase 2, (![1, 1, -3] : Fin 3 → ℤ) i) <
        -((![1, 1, -3] : Fin 3 → ℤ) 2) := by decide
  have hx : ∀ i : Fin 3, csNormSqInt ((![u, v, w] : Fin 3 → Fin d → ℤ) i) = R := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  exact not_isZeroVecLinearRel_of_dominant_pivot ha_nonneg ha_dom hR hx

/-- Inner product of two nonnegative integer vectors is nonnegative (`0 ≤ csDotInt x y`). -/
lemma csDotInt_nonneg_of_nonneg {d : ℕ} {x y : Fin d → ℤ}
    (hx_nonneg : ∀ j : Fin d, 0 ≤ x j) (hy_nonneg : ∀ j : Fin d, 0 ≤ y j) :
    0 ≤ csDotInt x y :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx_nonneg j) (hy_nonneg j)

/-- **Nonnegative-Orthant Sphere Bounds and Antipodal Exclusion**: on the nonnegative orthant
(`∀ j, 0 ≤ x j` and `∀ j, 0 ≤ y j`), any two points on a positive-radius sphere `0 < R` satisfy
`0 ≤ csDotInt x y ≤ R` and cannot be antipodal (`csDotInt x y ≠ -R` and `x ≠ -y`). -/
theorem antipodal_exclusion_nonneg_orthant {d : ℕ} {x y : Fin d → ℤ} {R : ℤ}
    (hR : 0 < R) (hx : csNormSqInt x = R) (hy : csNormSqInt y = R)
    (hx_nonneg : ∀ j : Fin d, 0 ≤ x j) (hy_nonneg : ∀ j : Fin d, 0 ≤ y j) :
    0 ≤ csDotInt x y ∧ csDotInt x y ≤ R ∧ csDotInt x y ≠ -R ∧ x ≠ -y := by
  have hge := csDotInt_nonneg_of_nonneg hx_nonneg hy_nonneg
  have hle := csDotInt_le_of_csNormSqInt_eq hx hy
  have hne_negR : csDotInt x y ≠ -R := by omega
  exact ⟨hge, hle, hne_negR, mt (csDotInt_eq_neg_radius_iff hx hy).mpr hne_negR⟩

/-- General nonnegative-orthant positive-weight exclusion: if `∀ i j, 0 ≤ x i j`, `0 < R`,
`∀ i, csNormSqInt (x i) = R`, `∀ i, 0 ≤ a i`, and some `i₀` has `0 < a i₀`, then
`¬ IsZeroVecLinearRel a x`. -/
theorem not_isZeroVecLinearRel_of_nonneg_orthant_pos_weight {k d : ℕ} {a : Fin k → ℤ}
    {x : Fin k → Fin d → ℤ} {R : ℤ} {i₀ : Fin k} (hR : 0 < R)
    (hx : ∀ i : Fin k, csNormSqInt (x i) = R) (hx_nonneg : ∀ i : Fin k, ∀ j : Fin d, 0 ≤ x i j)
    (ha_nonneg : ∀ i : Fin k, 0 ≤ a i) (ha_pos : 0 < a i₀) :
    ¬ IsZeroVecLinearRel a x := by
  intro hrel
  have hproj := hrel.sum_mul_csDotInt_eq_zero (x i₀)
  have hsingle :
      a i₀ * csDotInt (x i₀) (x i₀) ≤ ∑ i : Fin k, a i * csDotInt (x i) (x i₀) :=
    Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (ha_nonneg i) (csDotInt_nonneg_of_nonneg (hx_nonneg i) (hx_nonneg i₀)))
      (Finset.mem_univ i₀)
  rw [csDotInt_self, hx i₀, hproj] at hsingle
  linarith [mul_pos ha_pos hR]

/-- **Binary Positive-Weight Exclusion on the Nonnegative Orthant**: if `0 < R`,
`csNormSqInt x₁ = R`, `csNormSqInt x₂ = R`, `∀ j, 0 ≤ x₁ j`, `∀ j, 0 ≤ x₂ j`, and `0 < a₁`,
`0 < a₂`, then `IsZeroVecLinearRel ![a₁, a₂] ![x₁, x₂]` (`a₁ x₁ + a₂ x₂ = 0`) is impossible. -/
theorem not_binary_pos_rel_of_nonneg_orthant {d : ℕ} {a₁ a₂ : ℤ} {x₁ x₂ : Fin d → ℤ}
    {R : ℤ} (hR : 0 < R) (hx₁ : csNormSqInt x₁ = R) (hx₂ : csNormSqInt x₂ = R)
    (hx₁_nonneg : ∀ j : Fin d, 0 ≤ x₁ j) (hx₂_nonneg : ∀ j : Fin d, 0 ≤ x₂ j)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : ¬ IsZeroVecLinearRel ![a₁, a₂] ![x₁, x₂] := by
  have hx : ∀ i : Fin 2, csNormSqInt ((![x₁, x₂] : Fin 2 → Fin d → ℤ) i) = R := by
    intro i
    fin_cases i
    · exact hx₁
    · exact hx₂
  have hx_nonneg : ∀ i : Fin 2, ∀ j : Fin d, 0 ≤ (![x₁, x₂] : Fin 2 → Fin d → ℤ) i j := by
    intro i j
    fin_cases i
    · exact hx₁_nonneg j
    · exact hx₂_nonneg j
  have ha_nonneg : ∀ i : Fin 2, 0 ≤ (![a₁, a₂] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact ha₁.le
    · exact ha₂.le
  exact not_isZeroVecLinearRel_of_nonneg_orthant_pos_weight (i₀ := 0)
    hR hx hx_nonneg ha_nonneg ha₁

end DominantAndNonnegExclusion

/-! ### Discrete `ℓ¹` and `ℓ^∞` Norms and Carry-Free Base-`B` Digit Evaluation -/

section NormComparisonAndBaseEval

/-- Discrete `ℓ¹` norm `∑ j : Fin d, v j` on nonnegative digit vectors `Fin d → ℕ`. -/
@[expose]
def csL1NormNat {d : ℕ} (v : Fin d → ℕ) : ℕ := ∑ j : Fin d, v j

/-- Discrete `ℓ^∞` norm `Finset.sup Finset.univ v` on nonnegative digit vectors `Fin d → ℕ`. -/
@[expose]
def csLInfNormNat {d : ℕ} (v : Fin d → ℕ) : ℕ := Finset.sup Finset.univ v

/-- Shifted base-`B` integer encoding `1 + ∑ j : Fin d, v j * B ^ (j : ℕ)` used in Behrend sphere
subsets of `{1, ..., N}`. -/
@[expose]
def csBaseEvalNat {d : ℕ} (B : ℕ) (v : Fin d → ℕ) : ℕ := 1 + ∑ j : Fin d, v j * B ^ (j : ℕ)

/-- Definitional unfolding of `csL1NormNat`. -/
lemma csL1NormNat_def {d : ℕ} (v : Fin d → ℕ) : csL1NormNat v = ∑ j : Fin d, v j := rfl

/-- Definitional unfolding of `csLInfNormNat`. -/
lemma csLInfNormNat_def {d : ℕ} (v : Fin d → ℕ) : csLInfNormNat v = Finset.sup Finset.univ v := rfl

/-- Definitional unfolding of `csBaseEvalNat`. -/
lemma csBaseEvalNat_def {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    csBaseEvalNat B v = 1 + ∑ j : Fin d, v j * B ^ (j : ℕ) := rfl

/-- The `ℓ¹` norm of the zero digit vector is `0`. -/
@[scoped simp]
lemma csL1NormNat_zero {d : ℕ} : csL1NormNat (0 : Fin d → ℕ) = 0 := by
  simp [csL1NormNat]

/-- Additivity of `csL1NormNat` on `Fin d → ℕ` (flatness of the nonnegative `ℓ¹`-simplex). -/
lemma csL1NormNat_add {d : ℕ} (u v : Fin d → ℕ) :
    csL1NormNat (u + v) = csL1NormNat u + csL1NormNat v := by
  unfold csL1NormNat
  rw [← Finset.sum_add_distrib]
  rfl

/-- Scalar homogeneity of `csL1NormNat` on `Fin d → ℕ`. -/
lemma csL1NormNat_smul {d : ℕ} (c : ℕ) (v : Fin d → ℕ) :
    csL1NormNat (c • v) = c * csL1NormNat v := by
  unfold csL1NormNat
  rw [Finset.mul_sum]
  rfl

/-- Explicit two-coordinate formula for `csL1NormNat` on `Fin 2 → ℕ`. -/
lemma csL1NormNat_fin2 (a b : ℕ) : csL1NormNat ![a, b] = a + b := by
  simp [csL1NormNat, Fin.sum_univ_two]

/-- Positive definiteness of `csL1NormNat`. -/
lemma csL1NormNat_eq_zero_iff {d : ℕ} {v : Fin d → ℕ} : csL1NormNat v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hall := Finset.sum_eq_zero_iff.mp hv
    exact funext fun j ↦ hall j (Finset.mem_univ j)
  · rintro rfl
    exact csL1NormNat_zero

/-- The `ℓ^∞` norm of the zero digit vector is `0`. -/
@[scoped simp]
lemma csLInfNormNat_zero {d : ℕ} : csLInfNormNat (0 : Fin d → ℕ) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)

/-- Every coordinate `v j` is bounded above by `csLInfNormNat v`. -/
lemma le_csLInfNormNat {d : ℕ} (v : Fin d → ℕ) (j : Fin d) : v j ≤ csLInfNormNat v :=
  Finset.le_sup (f := v) (Finset.mem_univ j)

/-- Universal upper-bound characterization of `csLInfNormNat`: `csLInfNormNat v ≤ M` iff every
coordinate satisfies `v j ≤ M`. -/
lemma csLInfNormNat_le_iff {d : ℕ} {v : Fin d → ℕ} {M : ℕ} :
    csLInfNormNat v ≤ M ↔ ∀ j : Fin d, v j ≤ M := by
  unfold csLInfNormNat
  rw [Finset.sup_le_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Positive definiteness of `csLInfNormNat`. -/
lemma csLInfNormNat_eq_zero_iff {d : ℕ} {v : Fin d → ℕ} : csLInfNormNat v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hall : ∀ j : Fin d, v j ≤ 0 := csLInfNormNat_le_iff.mp hv.le
    exact funext fun j ↦ Nat.eq_zero_of_le_zero (hall j)
  · rintro rfl
    exact csLInfNormNat_zero

/-- Subadditivity (triangle inequality) for `csLInfNormNat` on `Fin d → ℕ`. -/
lemma csLInfNormNat_add_le {d : ℕ} (u v : Fin d → ℕ) :
    csLInfNormNat (u + v) ≤ csLInfNormNat u + csLInfNormNat v :=
  csLInfNormNat_le_iff.mpr fun j ↦ Nat.add_le_add (le_csLInfNormNat u j) (le_csLInfNormNat v j)

/-- Explicit two-coordinate formula `csLInfNormNat ![a, b] = max a b` on `Fin 2 → ℕ`. -/
lemma csLInfNormNat_fin2 (a b : ℕ) : csLInfNormNat ![a, b] = max a b := by
  apply le_antisymm
  · refine csLInfNormNat_le_iff.mpr fun j ↦ ?_
    fin_cases j
    · exact le_max_left a b
    · exact le_max_right a b
  · exact max_le (le_csLInfNormNat ![a, b] 0) (le_csLInfNormNat ![a, b] 1)

/-- Sharp norm comparison `csLInfNormNat v ≤ csL1NormNat v`. -/
lemma csLInfNormNat_le_csL1NormNat {d : ℕ} (v : Fin d → ℕ) :
    csLInfNormNat v ≤ csL1NormNat v :=
  csLInfNormNat_le_iff.mpr fun j ↦
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (v i)) (Finset.mem_univ j)

/-- Sharp norm comparison `csL1NormNat v ≤ d * csLInfNormNat v`. -/
lemma csL1NormNat_le_dim_mul_csLInfNormNat {d : ℕ} (v : Fin d → ℕ) :
    csL1NormNat v ≤ d * csLInfNormNat v := by
  unfold csL1NormNat
  calc
    (∑ j : Fin d, v j) ≤ ∑ _j : Fin d, csLInfNormNat v :=
      Finset.sum_le_sum fun j _ ↦ le_csLInfNormNat v j
    _ = d * csLInfNormNat v := by simp

/-- Squared `ℓ^∞` norm is bounded above by the squared Euclidean norm `csNormSqInt`. -/
lemma sq_csLInfNormNat_le_csNormSqInt {d : ℕ} (v : Fin d → ℕ) :
    (csLInfNormNat v : ℤ) ^ 2 ≤ csNormSqInt (fun j ↦ (v j : ℤ)) := by
  by_cases hd : d = 0
  · subst hd
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv, csLInfNormNat_zero]
    simp [csNormSqInt]
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne v
    have hsup : csLInfNormNat v = v j₀ := hj₀
    rw [hsup]
    exact sq_coord_le_csNormSqInt (fun j ↦ (v j : ℤ)) j₀

/-- Squared Euclidean norm on `ℕ^d` is bounded above by `(csL1NormNat v) ^ 2`. -/
lemma csNormSqInt_le_sq_csL1NormNat {d : ℕ} (v : Fin d → ℕ) :
    csNormSqInt (fun j ↦ (v j : ℤ)) ≤ (csL1NormNat v : ℤ) ^ 2 := by
  unfold csNormSqInt csL1NormNat
  push_cast
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (v j)) (Finset.mem_univ i))
    (Nat.cast_nonneg (v i))

/-- **Cauchy–Schwarz `ℓ¹`–`ℓ²` Norm Bound**: for every `v : Fin d → ℕ`,
`(csL1NormNat v : ℤ) ^ 2 ≤ d * csNormSqInt (fun j ↦ (v j : ℤ))`. -/
theorem sq_csL1NormNat_le_dim_mul_csNormSqInt {d : ℕ} (v : Fin d → ℕ) :
    (csL1NormNat v : ℤ) ^ 2 ≤ (d : ℤ) * csNormSqInt (fun j ↦ (v j : ℤ)) := by
  have hcs := sq_csDotInt_le_mul_csNormSqInt (fun j : Fin d ↦ (v j : ℤ)) (fun _ ↦ 1)
  have hdot : csDotInt (fun j : Fin d ↦ (v j : ℤ)) (fun _ ↦ 1) = (csL1NormNat v : ℤ) := by
    unfold csDotInt csL1NormNat
    simp
  have hones : csNormSqInt (fun _ : Fin d ↦ (1 : ℤ)) = (d : ℤ) := by
    unfold csNormSqInt
    simp
  rw [hdot, hones, mul_comm] at hcs
  exact hcs

/-- The shifted base-`B` evaluation of the zero digit vector is `1`. -/
@[scoped simp]
lemma csBaseEvalNat_zero {d : ℕ} (B : ℕ) : csBaseEvalNat B (0 : Fin d → ℕ) = 1 := by
  simp [csBaseEvalNat]

/-- Every shifted base-`B` evaluation satisfies `1 ≤ csBaseEvalNat B v`. -/
lemma one_le_csBaseEvalNat {d : ℕ} (B : ℕ) (v : Fin d → ℕ) : 1 ≤ csBaseEvalNat B v := by
  unfold csBaseEvalNat
  omega

/-- Explicit two-digit formula `csBaseEvalNat B ![a, b] = 1 + a + b * B`. -/
lemma csBaseEvalNat_fin2 (B a b : ℕ) : csBaseEvalNat B ![a, b] = 1 + a + b * B := by
  simp [csBaseEvalNat, Fin.sum_univ_two]
  ring

/-- Any vector-level midpoint relation `u + w = 2 • v` in `Fin d → ℕ` maps homomorphically to a
scalar three-term arithmetic progression `csBaseEvalNat B u + csBaseEvalNat B w =
2 * csBaseEvalNat B v` in *every* base `B : ℕ`. -/
lemma csBaseEvalNat_three_ap_of_vec_three_ap {d : ℕ} (B : ℕ) {u v w : Fin d → ℕ}
    (hap : u + w = 2 • v) :
    csBaseEvalNat B u + csBaseEvalNat B w = 2 * csBaseEvalNat B v := by
  unfold csBaseEvalNat
  have hsum :
      (∑ j : Fin d, u j * B ^ (j : ℕ)) + (∑ j : Fin d, w j * B ^ (j : ℕ)) =
        2 * ∑ j : Fin d, v j * B ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congr_fun hap j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← add_mul, hj]
    ring
  linarith

private lemma sum_nat_mul_pow_succ {d : ℕ} (B : ℕ) (w : Fin (d + 1) → ℕ) :
    (∑ j : Fin (d + 1), w j * B ^ (j : ℕ)) =
      w 0 + B * ∑ j : Fin d, w j.succ * B ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_succ, pow_succ']
  ring

private lemma eq_of_sum_nat_mul_pow_eq {d : ℕ} {B : ℕ} :
    ∀ {u v : Fin d → ℕ}, (∀ j : Fin d, u j < B) → (∀ j : Fin d, v j < B) →
      (∑ j : Fin d, u j * B ^ (j : ℕ)) = (∑ j : Fin d, v j * B ^ (j : ℕ)) → u = v := by
  induction d with
  | zero =>
      intro u v _ _ _
      exact funext fun j ↦ Fin.elim0 j
  | succ d ih =>
      intro u v hu hv hsum
      rw [sum_nat_mul_pow_succ, sum_nat_mul_pow_succ] at hsum
      have hu0 : u 0 < B := hu 0
      have hv0 : v 0 < B := hv 0
      set Su : ℕ := ∑ j : Fin d, u j.succ * B ^ (j : ℕ)
      set Sv : ℕ := ∑ j : Fin d, v j.succ * B ^ (j : ℕ)
      have hS : Su = Sv := by
        rcases lt_trichotomy Su Sv with hlt | heq | hgt
        · linarith [Nat.mul_le_mul_left B (show Su + 1 ≤ Sv from hlt)]
        · exact heq
        · linarith [Nat.mul_le_mul_left B (show Sv + 1 ≤ Su from hgt)]
      have h0 : u 0 = v 0 := by
        rw [hS] at hsum
        omega
      have htail := ih (fun j ↦ hu j.succ) (fun j ↦ hv j.succ) hS
      exact funext fun j ↦ Fin.cases h0 (fun i ↦ congr_fun htail i) j

/-- **Uniqueness of Base-`B` Digit Encodings**: `csBaseEvalNat B` is injective on the digit box
`{0, ..., B - 1} ^ d`. -/
theorem csBaseEvalNat_injective_of_lt_base {d : ℕ} {B : ℕ} {u v : Fin d → ℕ}
    (hu : ∀ j : Fin d, u j < B) (hv : ∀ j : Fin d, v j < B)
    (heval : csBaseEvalNat B u = csBaseEvalNat B v) : u = v := by
  unfold csBaseEvalNat at heval
  exact eq_of_sum_nat_mul_pow_eq hu hv (by omega)

private lemma sum_int_mul_pow_succ {d : ℕ} (B : ℤ) (c : Fin (d + 1) → ℤ) :
    (∑ j : Fin (d + 1), c j * B ^ (j : ℕ)) =
      c 0 + B * ∑ j : Fin d, c j.succ * B ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_succ, pow_succ']
  ring

private lemma eq_zero_of_sum_int_mul_pow_eq_zero {d : ℕ} {B : ℤ} :
    ∀ {c : Fin d → ℤ}, (∀ j : Fin d, |c j| < B) →
      (∑ j : Fin d, c j * B ^ (j : ℕ)) = 0 → ∀ j : Fin d, c j = 0 := by
  induction d with
  | zero =>
      intro c _ _ j
      exact Fin.elim0 j
  | succ d ih =>
      intro c hc hsum
      rw [sum_int_mul_pow_succ] at hsum
      have hc0 := abs_lt.mp (hc 0)
      have hB_pos : 0 < B := by linarith
      set S : ℤ := ∑ j : Fin d, c j.succ * B ^ (j : ℕ)
      have hS : S = 0 := by
        rcases lt_trichotomy S 0 with hneg | hzero | hpos
        · linarith [Int.mul_le_mul_of_nonneg_left (show S ≤ -1 by omega) hB_pos.le]
        · exact hzero
        · linarith [Int.mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ S by omega) hB_pos.le]
      have h0 : c 0 = 0 := by
        rw [hS, mul_zero, add_zero] at hsum
        exact hsum
      have htail := ih (fun j ↦ hc j.succ) hS
      exact fun j ↦ Fin.cases h0 (fun i ↦ htail i) j

/-- **Carry-Free `ℓ²`-Sphere Base-`B` 3-AP Exclusion**: if `u, v, w : Fin d → ℕ` have digits
strictly bounded by `M` (`∀ j, u j < M`, `v j < M`, `w j < M`), lie on the same Euclidean sphere
`csNormSqInt = R`, and the base `B` satisfies the carry-free margin `2 * M ≤ B + 1`, then any
scalar progression `csBaseEvalNat B u + csBaseEvalNat B w = 2 * csBaseEvalNat B v` forces
`u = v` and `w = v`. -/
theorem csBaseEvalNat_three_ap_rigidity_of_l2_sphere {d : ℕ} {M B : ℕ} {R : ℤ}
    {u v w : Fin d → ℕ} (hB : 2 * M ≤ B + 1)
    (huM : ∀ j : Fin d, u j < M) (hvM : ∀ j : Fin d, v j < M) (hwM : ∀ j : Fin d, w j < M)
    (huR : csNormSqInt (fun j ↦ (u j : ℤ)) = R) (hvR : csNormSqInt (fun j ↦ (v j : ℤ)) = R)
    (hwR : csNormSqInt (fun j ↦ (w j : ℤ)) = R)
    (hap : csBaseEvalNat B u + csBaseEvalNat B w = 2 * csBaseEvalNat B v) :
    u = v ∧ w = v := by
  let c : Fin d → ℤ := fun j ↦ (u j : ℤ) + (w j : ℤ) - 2 * (v j : ℤ)
  have hc_bound : ∀ j : Fin d, |c j| < (B : ℤ) := by
    intro j
    have huj := huM j
    have hvj := hvM j
    have hwj := hwM j
    rw [abs_lt]
    dsimp only [c]
    constructor
    · omega
    · omega
  have hc_sum : (∑ j : Fin d, c j * (B : ℤ) ^ (j : ℕ)) = 0 := by
    have hapZ : (csBaseEvalNat B u : ℤ) + (csBaseEvalNat B w : ℤ) =
        2 * (csBaseEvalNat B v : ℤ) := by exact_mod_cast hap
    unfold csBaseEvalNat at hapZ
    push_cast at hapZ
    have hexp :
        (∑ j : Fin d, c j * (B : ℤ) ^ (j : ℕ)) =
          (∑ j : Fin d, (u j : ℤ) * (B : ℤ) ^ (j : ℕ)) +
            (∑ j : Fin d, (w j : ℤ) * (B : ℤ) ^ (j : ℕ)) -
            2 * ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ (j : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      ring
    linarith
  have hc_zero := eq_zero_of_sum_int_mul_pow_eq_zero hc_bound hc_sum
  have hvec_ap :
      (fun j : Fin d ↦ (u j : ℤ)) + (fun j : Fin d ↦ (w j : ℤ)) =
        (2 : ℤ) • (fun j : Fin d ↦ (v j : ℤ)) := by
    funext j
    have hj := hc_zero j
    dsimp only [c] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨hu_eq, hw_eq⟩ := three_ap_sphere_rigidity huR hvR hwR hvec_ap
  exact ⟨funext fun j ↦ Int.ofNat.inj (congr_fun hu_eq j),
    funext fun j ↦ Int.ofNat.inj (congr_fun hw_eq j)⟩

end NormComparisonAndBaseEval

/-! ### Sharpness Counterexamples: `ℓ¹` Failure, `ℓ^∞` Failure, and Boundary Regimes -/

section SharpnessCounterexamples

/-- Concrete `ℓ¹`-sphere evaluation `csL1NormNat ![0, 2] = 2`. -/
lemma csL1NormNat_vec02 : csL1NormNat ![0, 2] = 2 := by rw [csL1NormNat_fin2]

/-- Concrete `ℓ¹`-sphere evaluation `csL1NormNat ![1, 1] = 2`. -/
lemma csL1NormNat_vec11 : csL1NormNat ![1, 1] = 2 := by rw [csL1NormNat_fin2]

/-- Concrete `ℓ¹`-sphere evaluation `csL1NormNat ![2, 0] = 2`. -/
lemma csL1NormNat_vec20 : csL1NormNat ![2, 0] = 2 := by rw [csL1NormNat_fin2]

/-- Base-`B` evaluation of `![0, 2]` equals `1 + 2 * B`. -/
lemma csBaseEvalNat_vec02 (B : ℕ) : csBaseEvalNat B ![0, 2] = 1 + 2 * B := by
  rw [csBaseEvalNat_fin2]

/-- Base-`B` evaluation of `![1, 1]` equals `2 + B`. -/
lemma csBaseEvalNat_vec11 (B : ℕ) : csBaseEvalNat B ![1, 1] = 2 + B := by
  rw [csBaseEvalNat_fin2]
  ring

/-- Base-`B` evaluation of `![2, 0]` equals `3`. -/
lemma csBaseEvalNat_vec20 (B : ℕ) : csBaseEvalNat B ![2, 0] = 3 := by
  rw [csBaseEvalNat_fin2]
  ring

/-- Pairwise distinctness of the three `ℓ¹`-sphere sharpness points `![0, 2]`, `![1, 1]`,
`![2, 0]` in `Fin 2 → ℕ`. -/
lemma l1_sharpness_pairwise_ne :
    (![0, 2] : Fin 2 → ℕ) ≠ ![1, 1] ∧
      (![1, 1] : Fin 2 → ℕ) ≠ ![2, 0] ∧
      (![0, 2] : Fin 2 → ℕ) ≠ ![2, 0] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun h 0
    norm_num at h0
  · have h0 := congr_fun h 0
    norm_num at h0
  · have h0 := congr_fun h 0
    norm_num at h0

/-- **Sharpness Counterexample 1 (`ℓ¹`-Sphere Fails 3-AP Exclusion)**: the three pairwise distinct
vectors `![0, 2]`, `![1, 1]`, `![2, 0]` in `{0, 1, 2} ^ 2` all lie on the `ℓ¹`-sphere
`csL1NormNat v = 2` and satisfy `![0, 2] + ![2, 0] = 2 • ![1, 1]`, so for every base `B ≥ 3` their
base-`B` encodings `1 + 2 * B`, `2 + B`, `3` form a strictly monotonic nontrivial three-term
arithmetic progression. -/
theorem l1_sphere_fails_three_ap_exclusion {B : ℕ} (hB : 3 ≤ B) :
    csL1NormNat ![0, 2] = 2 ∧
      csL1NormNat ![1, 1] = 2 ∧
      csL1NormNat ![2, 0] = 2 ∧
      (![0, 2] : Fin 2 → ℕ) + ![2, 0] = 2 • ![1, 1] ∧
      csBaseEvalNat B ![2, 0] < csBaseEvalNat B ![1, 1] ∧
      csBaseEvalNat B ![1, 1] < csBaseEvalNat B ![0, 2] ∧
      csBaseEvalNat B ![0, 2] + csBaseEvalNat B ![2, 0] = 2 * csBaseEvalNat B ![1, 1] := by
  have hap : (![0, 2] : Fin 2 → ℕ) + ![2, 0] = 2 • ![1, 1] := by
    funext j
    fin_cases j
    · decide
    · decide
  refine ⟨csL1NormNat_vec02, csL1NormNat_vec11, csL1NormNat_vec20, hap, ?_, ?_, ?_⟩
  · rw [csBaseEvalNat_vec20, csBaseEvalNat_vec11]
    omega
  · rw [csBaseEvalNat_vec11, csBaseEvalNat_vec02]
    omega
  · exact csBaseEvalNat_three_ap_of_vec_three_ap B hap

/-- Concrete `ℓ^∞`-sphere evaluation `csLInfNormNat ![2, 0] = 2`. -/
lemma csLInfNormNat_vec20 : csLInfNormNat ![2, 0] = 2 := by
  rw [csLInfNormNat_fin2]
  omega

/-- Concrete `ℓ^∞`-sphere evaluation `csLInfNormNat ![2, 1] = 2`. -/
lemma csLInfNormNat_vec21 : csLInfNormNat ![2, 1] = 2 := by
  rw [csLInfNormNat_fin2]
  omega

/-- Concrete `ℓ^∞`-sphere evaluation `csLInfNormNat ![2, 2] = 2`. -/
lemma csLInfNormNat_vec22 : csLInfNormNat ![2, 2] = 2 := by
  rw [csLInfNormNat_fin2]
  omega

/-- Base-`B` evaluation of `![2, 1]` equals `3 + B`. -/
lemma csBaseEvalNat_vec21 (B : ℕ) : csBaseEvalNat B ![2, 1] = 3 + B := by
  rw [csBaseEvalNat_fin2]
  ring

/-- Base-`B` evaluation of `![2, 2]` equals `3 + 2 * B`. -/
lemma csBaseEvalNat_vec22 (B : ℕ) : csBaseEvalNat B ![2, 2] = 3 + 2 * B := by
  rw [csBaseEvalNat_fin2]

/-- Pairwise distinctness of the three `ℓ^∞`-sphere sharpness points `![2, 0]`, `![2, 1]`,
`![2, 2]` in `Fin 2 → ℕ`. -/
lemma linf_sharpness_pairwise_ne :
    (![2, 0] : Fin 2 → ℕ) ≠ ![2, 1] ∧
      (![2, 1] : Fin 2 → ℕ) ≠ ![2, 2] ∧
      (![2, 0] : Fin 2 → ℕ) ≠ ![2, 2] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congr_fun h 1
    norm_num at h1
  · have h1 := congr_fun h 1
    norm_num at h1
  · have h1 := congr_fun h 1
    norm_num at h1

/-- **Sharpness Counterexample 2 (`ℓ^∞`-Sphere Fails 3-AP Exclusion)**: the three pairwise distinct
vectors `![2, 0]`, `![2, 1]`, `![2, 2]` in `{0, 1, 2} ^ 2` all lie on the `ℓ^∞`-sphere
`csLInfNormNat v = 2` and satisfy `![2, 0] + ![2, 2] = 2 • ![2, 1]`, so for every base `B ≥ 3`
their base-`B` encodings `3`, `3 + B`, `3 + 2 * B` form a strictly increasing nontrivial
three-term arithmetic progression (with valid base-`B` digits `< B`). -/
theorem linf_sphere_fails_three_ap_exclusion {B : ℕ} (hB : 3 ≤ B) :
    csLInfNormNat ![2, 0] = 2 ∧
      csLInfNormNat ![2, 1] = 2 ∧
      csLInfNormNat ![2, 2] = 2 ∧
      (![2, 0] : Fin 2 → ℕ) + ![2, 2] = 2 • ![2, 1] ∧
      csBaseEvalNat B ![2, 0] < csBaseEvalNat B ![2, 1] ∧
      csBaseEvalNat B ![2, 1] < csBaseEvalNat B ![2, 2] ∧
      csBaseEvalNat B ![2, 0] + csBaseEvalNat B ![2, 2] = 2 * csBaseEvalNat B ![2, 1] := by
  have hap : (![2, 0] : Fin 2 → ℕ) + ![2, 2] = 2 • ![2, 1] := by
    funext j
    fin_cases j
    · decide
    · decide
  refine ⟨csLInfNormNat_vec20, csLInfNormNat_vec21, csLInfNormNat_vec22, hap, ?_, ?_, ?_⟩
  · rw [csBaseEvalNat_vec20, csBaseEvalNat_vec21]
    omega
  · rw [csBaseEvalNat_vec21, csBaseEvalNat_vec22]
    omega
  · exact csBaseEvalNat_three_ap_of_vec_three_ap B hap

/-- **Sharpness Counterexample 3 (`R = 0` Allows Trivial Zero Solution to `x₁ + x₂ - 3 x₃ = 0`)**:
at radius `R = 0`, the constant zero family `fun _ : Fin 3 ↦ (0 : Fin d → ℤ)` lies on the sphere
`csNormSqInt = 0` and satisfies the dominant-pivot relation `IsZeroVecLinearRel ![1, 1, -3]`,
showing that the positivity hypothesis `0 < R` in `not_isZeroVecLinearRel_of_dominant_pivot` is
strictly sharp. -/
theorem zero_radius_allows_dominant_pivot_rel (d : ℕ) :
    (∀ i : Fin 3, csNormSqInt ((fun _ : Fin 3 ↦ (0 : Fin d → ℤ)) i) = 0) ∧
      (∑ i ∈ Finset.univ.erase (2 : Fin 3), (![1, 1, -3] : Fin 3 → ℤ) i) <
        -((![1, 1, -3] : Fin 3 → ℤ) 2) ∧
      IsZeroVecLinearRel ![1, 1, -3] (fun _ : Fin 3 ↦ (0 : Fin d → ℤ)) := by
  refine ⟨fun _ ↦ csNormSqInt_zero, ?_, isZeroVecLinearRel_zero_vecs ![1, 1, -3]⟩
  decide

/-- **Sharpness Counterexample 4 (Signed Sphere Points Allow Binary Positive Linear Relation)**:
without the nonnegative-orthant hypothesis `0 ≤ x i j`, the antipodal unit vectors `![1, 0]` and
`![-1, 0]` in `Fin 2 → ℤ` both lie on the positive-radius sphere `csNormSqInt = 1` yet satisfy
`IsZeroVecLinearRel ![1, 1] ![![1, 0], ![-1, 0]]`, proving sharpness of nonnegativity in
`not_binary_pos_rel_of_nonneg_orthant`. -/
theorem signed_sphere_allows_binary_pos_rel :
    csNormSqInt (![1, 0] : Fin 2 → ℤ) = 1 ∧
      csNormSqInt (![-1, 0] : Fin 2 → ℤ) = 1 ∧
      csDotInt (![1, 0] : Fin 2 → ℤ) ![-1, 0] = -1 ∧
      IsZeroVecLinearRel ![1, 1] ![![1, 0], ![-1, 0]] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [csNormSqInt_fin2]
    norm_num
  · rw [csNormSqInt_fin2]
    norm_num
  · rw [csDotInt_fin2]
    norm_num
  · rw [isZeroVecLinearRel_fin2_iff]
    intro j
    fin_cases j
    · norm_num
    · norm_num

end SharpnessCounterexamples

end Additive.ConvexShell.CauchyNormExclusion
