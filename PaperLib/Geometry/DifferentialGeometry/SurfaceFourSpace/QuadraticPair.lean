module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Pairs of Binary Quadratic Forms and Second Fundamental Forms in `ℝ⁴`

This module formalizes the classical algebraic and extrinsic differential-geometric theory of
pairs of binary quadratic forms arising as the second fundamental form of a smooth surface
$M \subset \mathbb{R}^4$ (Little 1969, Mochida–Romero-Fuster–Ruas 1995, Bruce–Tari 2002):

1. **Quadratic pairs, symmetric matrices, and the parabolic discriminant**: `QuadraticPair`
   models a pair $(Q_1, Q_2) = (a x^2 + 2 b x y + c y^2,\; l x^2 + 2 m x y + n y^2)$ with
   evaluations `eval₁`, `eval₂`, symmetric `2 × 2` matrices `mat₁`, `mat₂`, the Jacobian
   (asymptotic) quadratic form `asymptoticForm`, and the parabolic discriminant `discriminant`.
2. **Four-way point classification**: `IsLinearlyIndependent`, `IsHyperbolic`, `IsElliptic`,
   `IsParabolic`, and `IsInflection` form a pairwise disjoint, exhaustive four-way partition of
   `QuadraticPair`.
3. **`GL(2, ℝ) × GL(2, ℝ)` action and relative invariance**: congruence action on the source
   tangent plane by $A \in M_2(\mathbb{R})$ and linear action on the normal plane by
   $B \in M_2(\mathbb{R})$ satisfy the exact relative-invariant identity
   `discriminant (Q.act A B) = A.det ^ 4 * B.det ^ 2 * Q.discriminant`, proving full
   `GL(2, ℝ) × GL(2, ℝ)`-invariance of all four point-classification strata (complete Gibson
   orbit normal forms and classification are established in `GibsonClassification`).
4. **Asymptotic direction characterization**: a nonzero tangent vector $v = (x, y) \ne 0$ lies in
   the kernel of a nontrivial linear combination $u M_1 + w M_2$ if and only if
   `Q.asymptoticForm x y = 0`. Consequently, elliptic points admit no nonzero real asymptotic
   directions, parabolic points admit a unique projective asymptotic direction, and hyperbolic
   points admit two linearly independent asymptotic directions.
5. **Monge surfaces in `ℝ⁴`**: `MongeSurface4`, its height function family `heightFamily`, and
   its orthogonal projection family `orthProjFamily` along vectors in `EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- `SurfaceFourSpace.QuadraticPair`, `SurfaceFourSpace.QuadraticPair.eval₁`,
  `SurfaceFourSpace.QuadraticPair.eval₂`, `SurfaceFourSpace.QuadraticPair.mat₁`,
  `SurfaceFourSpace.QuadraticPair.mat₂`, `SurfaceFourSpace.QuadraticPair.discriminant`,
  `SurfaceFourSpace.QuadraticPair.asymptoticForm`.
- `SurfaceFourSpace.QuadraticPair.IsLinearlyIndependent`,
  `SurfaceFourSpace.QuadraticPair.IsHyperbolic`, `SurfaceFourSpace.QuadraticPair.IsElliptic`,
  `SurfaceFourSpace.QuadraticPair.IsParabolic`, `SurfaceFourSpace.QuadraticPair.IsInflection`,
  `SurfaceFourSpace.QuadraticPair.classification_partition`.
- `SurfaceFourSpace.QuadraticPair.actSource`, `SurfaceFourSpace.QuadraticPair.actTarget`,
  `SurfaceFourSpace.QuadraticPair.act`, `SurfaceFourSpace.QuadraticPair.act_act`,
  `SurfaceFourSpace.QuadraticPair.discriminant_act`,
  `SurfaceFourSpace.QuadraticPair.isHyperbolic_act_iff`,
  `SurfaceFourSpace.QuadraticPair.isElliptic_act_iff`,
  `SurfaceFourSpace.QuadraticPair.isParabolic_act_iff`,
  `SurfaceFourSpace.QuadraticPair.isInflection_act_iff`.
- `SurfaceFourSpace.QuadraticPair.exists_nontrivial_kernel_iff_asymptoticForm_eq_zero`,
  `SurfaceFourSpace.QuadraticPair.no_asymptotic_direction_of_isElliptic`,
  `SurfaceFourSpace.QuadraticPair.unique_projective_asymptotic_of_isParabolic`,
  `SurfaceFourSpace.QuadraticPair.two_indep_asymptotic_of_isHyperbolic`.
- `SurfaceFourSpace.MongeSurface4`, `SurfaceFourSpace.MongeSurface4.embed`,
  `SurfaceFourSpace.MongeSurface4.heightFamily`,
  `SurfaceFourSpace.MongeSurface4.orthProjFamily`.
-/

@[expose] public section

namespace SurfaceFourSpace

open Matrix

/-! ### Pairs of binary quadratic forms and their matrix representations -/

/-- A pair of real binary quadratic forms
`(Q₁(x, y), Q₂(x, y)) = (a x² + 2 b x y + c y², l x² + 2 m x y + n y²)` modeling the
second fundamental form of a smooth surface in `ℝ⁴`. -/
@[ext]
structure QuadraticPair where
  /-- Coefficient of `x²` in the first binary quadratic form `Q₁`. -/
  a : ℝ
  /-- Half-coefficient of `x y` in the first binary quadratic form `Q₁`. -/
  b : ℝ
  /-- Coefficient of `y²` in the first binary quadratic form `Q₁`. -/
  c : ℝ
  /-- Coefficient of `x²` in the second binary quadratic form `Q₂`. -/
  l : ℝ
  /-- Half-coefficient of `x y` in the second binary quadratic form `Q₂`. -/
  m : ℝ
  /-- Coefficient of `y²` in the second binary quadratic form `Q₂`. -/
  n : ℝ

namespace QuadraticPair

/-- Evaluation of the first binary quadratic form `Q₁(x, y) = a x² + 2 b x y + c y²`. -/
def eval₁ (Q : QuadraticPair) (x y : ℝ) : ℝ :=
  Q.a * x ^ 2 + 2 * Q.b * x * y + Q.c * y ^ 2

/-- Defining formula for `QuadraticPair.eval₁`. -/
theorem eval₁_def (Q : QuadraticPair) (x y : ℝ) :
    Q.eval₁ x y = Q.a * x ^ 2 + 2 * Q.b * x * y + Q.c * y ^ 2 := rfl

/-- Evaluation of the second binary quadratic form `Q₂(x, y) = l x² + 2 m x y + n y²`. -/
def eval₂ (Q : QuadraticPair) (x y : ℝ) : ℝ :=
  Q.l * x ^ 2 + 2 * Q.m * x * y + Q.n * y ^ 2

/-- Defining formula for `QuadraticPair.eval₂`. -/
theorem eval₂_def (Q : QuadraticPair) (x y : ℝ) :
    Q.eval₂ x y = Q.l * x ^ 2 + 2 * Q.m * x * y + Q.n * y ^ 2 := rfl

@[simp] theorem eval₁_zero (Q : QuadraticPair) : Q.eval₁ 0 0 = 0 := by simp [eval₁]

@[simp] theorem eval₂_zero (Q : QuadraticPair) : Q.eval₂ 0 0 = 0 := by simp [eval₂]

@[simp] theorem eval₁_smul (Q : QuadraticPair) (t x y : ℝ) :
    Q.eval₁ (t * x) (t * y) = t ^ 2 * Q.eval₁ x y := by simp only [eval₁]; ring

@[simp] theorem eval₂_smul (Q : QuadraticPair) (t x y : ℝ) :
    Q.eval₂ (t * x) (t * y) = t ^ 2 * Q.eval₂ x y := by simp only [eval₂]; ring

/-- Symmetric `2 × 2` matrix representing the first binary quadratic form `Q₁`. -/
def mat₁ (Q : QuadraticPair) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Q.a | 0, 1 => Q.b | 1, 0 => Q.b | 1, 1 => Q.c

/-- Symmetric `2 × 2` matrix representing the second binary quadratic form `Q₂`. -/
def mat₂ (Q : QuadraticPair) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Q.l | 0, 1 => Q.m | 1, 0 => Q.m | 1, 1 => Q.n

@[simp] theorem mat₁_zero_zero (Q : QuadraticPair) : Q.mat₁ 0 0 = Q.a := rfl

@[simp] theorem mat₁_zero_one (Q : QuadraticPair) : Q.mat₁ 0 1 = Q.b := rfl

@[simp] theorem mat₁_one_zero (Q : QuadraticPair) : Q.mat₁ 1 0 = Q.b := rfl

@[simp] theorem mat₁_one_one (Q : QuadraticPair) : Q.mat₁ 1 1 = Q.c := rfl

@[simp] theorem mat₂_zero_zero (Q : QuadraticPair) : Q.mat₂ 0 0 = Q.l := rfl

@[simp] theorem mat₂_zero_one (Q : QuadraticPair) : Q.mat₂ 0 1 = Q.m := rfl

@[simp] theorem mat₂_one_zero (Q : QuadraticPair) : Q.mat₂ 1 0 = Q.m := rfl

@[simp] theorem mat₂_one_one (Q : QuadraticPair) : Q.mat₂ 1 1 = Q.n := rfl

/-- The matrix `Q.mat₁` is symmetric. -/
@[simp] theorem mat₁_isSymm (Q : QuadraticPair) : Q.mat₁.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The matrix `Q.mat₂` is symmetric. -/
@[simp] theorem mat₂_isSymm (Q : QuadraticPair) : Q.mat₂.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Quadratic evaluation `Q.eval₁ x y` equals the bilinear pairing `vᵀ M₁ v`. -/
theorem eval₁_eq_dotProduct_mulVec (Q : QuadraticPair) (x y : ℝ) :
    Q.eval₁ x y = ![x, y] ⬝ᵥ (Q.mat₁ *ᵥ ![x, y]) := by
  simp only [eval₁, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one]; ring

/-- Quadratic evaluation `Q.eval₂ x y` equals the bilinear pairing `vᵀ M₂ v`. -/
theorem eval₂_eq_dotProduct_mulVec (Q : QuadraticPair) (x y : ℝ) :
    Q.eval₂ x y = ![x, y] ⬝ᵥ (Q.mat₂ *ᵥ ![x, y]) := by
  simp only [eval₂, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]; ring

/-- The three `2 × 2` Plücker minors of the `2 × 3` coefficient matrix
`[[a, b, c], [l, m, n]]` are `p₁ = a m - b l`, `p₂ = a n - c l`, `p₃ = b n - c m`. -/
def minor₁ (Q : QuadraticPair) : ℝ := Q.a * Q.m - Q.b * Q.l

/-- Second `2 × 2` minor `a n - c l` of the coefficient matrix of `Q`. -/
def minor₂ (Q : QuadraticPair) : ℝ := Q.a * Q.n - Q.c * Q.l

/-- Third `2 × 2` minor `b n - c m` of the coefficient matrix of `Q`. -/
def minor₃ (Q : QuadraticPair) : ℝ := Q.b * Q.n - Q.c * Q.m

/-- Defining formula for `QuadraticPair.minor₁`. -/
theorem minor₁_def (Q : QuadraticPair) : Q.minor₁ = Q.a * Q.m - Q.b * Q.l := rfl

/-- Defining formula for `QuadraticPair.minor₂`. -/
theorem minor₂_def (Q : QuadraticPair) : Q.minor₂ = Q.a * Q.n - Q.c * Q.l := rfl

/-- Defining formula for `QuadraticPair.minor₃`. -/
theorem minor₃_def (Q : QuadraticPair) : Q.minor₃ = Q.b * Q.n - Q.c * Q.m := rfl

/-- The parabolic discriminant
`δ(Q) = (a n - c l)² - 4 (a m - b l) (b n - c m)` of the quadratic pair `Q`. -/
def discriminant (Q : QuadraticPair) : ℝ :=
  (Q.a * Q.n - Q.c * Q.l) ^ 2 - 4 * (Q.a * Q.m - Q.b * Q.l) * (Q.b * Q.n - Q.c * Q.m)

/-- Defining formula for `QuadraticPair.discriminant`. -/
theorem discriminant_def (Q : QuadraticPair) :
    Q.discriminant =
      (Q.a * Q.n - Q.c * Q.l) ^ 2 - 4 * (Q.a * Q.m - Q.b * Q.l) * (Q.b * Q.n - Q.c * Q.m) := rfl

/-- The Jacobian (asymptotic) binary quadratic form
`J_Q(x, y) = (a m - b l) x² + (a n - c l) x y + (b n - c m) y²`, whose zero locus gives
the asymptotic directions of `Q`. -/
def asymptoticForm (Q : QuadraticPair) (x y : ℝ) : ℝ :=
  (Q.a * Q.m - Q.b * Q.l) * x ^ 2 + (Q.a * Q.n - Q.c * Q.l) * x * y +
    (Q.b * Q.n - Q.c * Q.m) * y ^ 2

/-- Defining formula for `QuadraticPair.asymptoticForm`. -/
theorem asymptoticForm_def (Q : QuadraticPair) (x y : ℝ) :
    Q.asymptoticForm x y =
      (Q.a * Q.m - Q.b * Q.l) * x ^ 2 + (Q.a * Q.n - Q.c * Q.l) * x * y +
        (Q.b * Q.n - Q.c * Q.m) * y ^ 2 := rfl

@[simp] theorem asymptoticForm_zero (Q : QuadraticPair) : Q.asymptoticForm 0 0 = 0 := by
  simp [asymptoticForm]

@[simp] theorem asymptoticForm_smul (Q : QuadraticPair) (t x y : ℝ) :
    Q.asymptoticForm (t * x) (t * y) = t ^ 2 * Q.asymptoticForm x y := by
  simp only [asymptoticForm]; ring

/-- The asymptotic form `Q.asymptoticForm x y` equals the `2 × 2` determinant of the column
vectors `Q.mat₁ *ᵥ ![x, y]` and `Q.mat₂ *ᵥ ![x, y]`. -/
theorem asymptoticForm_eq_det_mulVec (Q : QuadraticPair) (x y : ℝ) :
    Q.asymptoticForm x y =
      (Q.mat₁ *ᵥ ![x, y]) 0 * (Q.mat₂ *ᵥ ![x, y]) 1 -
        (Q.mat₁ *ᵥ ![x, y]) 1 * (Q.mat₂ *ᵥ ![x, y]) 0 := by
  simp only [asymptoticForm, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]
  ring

/-- The quadratic discriminant `B² - 4 A C` of `Q.asymptoticForm` equals `Q.discriminant`. -/
theorem asymptoticForm_discriminant_eq (Q : QuadraticPair) :
    Q.minor₂ ^ 2 - 4 * Q.minor₁ * Q.minor₃ = Q.discriminant := rfl

/-! ### Four-way point classification -/

/-- A quadratic pair `Q` is linearly independent if its two quadratic forms `(Q₁, Q₂)` are
linearly independent, equivalently at least one of the three `2 × 2` minors is nonzero. -/
def IsLinearlyIndependent (Q : QuadraticPair) : Prop :=
  (Q.a * Q.m - Q.b * Q.l) ≠ 0 ∨ (Q.a * Q.n - Q.c * Q.l) ≠ 0 ∨ (Q.b * Q.n - Q.c * Q.m) ≠ 0

/-- Defining equivalence for `QuadraticPair.IsLinearlyIndependent`. -/
theorem isLinearlyIndependent_iff (Q : QuadraticPair) :
    Q.IsLinearlyIndependent ↔
      (Q.a * Q.m - Q.b * Q.l) ≠ 0 ∨ (Q.a * Q.n - Q.c * Q.l) ≠ 0 ∨
        (Q.b * Q.n - Q.c * Q.m) ≠ 0 := Iff.rfl

/-- A quadratic pair `Q` is hyperbolic when its parabolic discriminant is strictly positive. -/
def IsHyperbolic (Q : QuadraticPair) : Prop := 0 < Q.discriminant

/-- Defining equivalence for `QuadraticPair.IsHyperbolic`. -/
theorem isHyperbolic_iff (Q : QuadraticPair) : Q.IsHyperbolic ↔ 0 < Q.discriminant := Iff.rfl

/-- A quadratic pair `Q` is elliptic when its parabolic discriminant is strictly negative. -/
def IsElliptic (Q : QuadraticPair) : Prop := Q.discriminant < 0

/-- Defining equivalence for `QuadraticPair.IsElliptic`. -/
theorem isElliptic_iff (Q : QuadraticPair) : Q.IsElliptic ↔ Q.discriminant < 0 := Iff.rfl

/-- A quadratic pair `Q` is parabolic when its parabolic discriminant vanishes and the two
quadratic forms are linearly independent. -/
def IsParabolic (Q : QuadraticPair) : Prop := Q.discriminant = 0 ∧ Q.IsLinearlyIndependent

/-- Defining equivalence for `QuadraticPair.IsParabolic`. -/
theorem isParabolic_iff (Q : QuadraticPair) :
    Q.IsParabolic ↔ Q.discriminant = 0 ∧ Q.IsLinearlyIndependent := Iff.rfl

/-- A quadratic pair `Q` is an inflection point when the two quadratic forms are linearly
dependent (all three `2 × 2` minors vanish). -/
def IsInflection (Q : QuadraticPair) : Prop := ¬ Q.IsLinearlyIndependent

/-- Defining equivalence for `QuadraticPair.IsInflection`. -/
theorem isInflection_iff (Q : QuadraticPair) :
    Q.IsInflection ↔
      (Q.a * Q.m - Q.b * Q.l) = 0 ∧ (Q.a * Q.n - Q.c * Q.l) = 0 ∧
        (Q.b * Q.n - Q.c * Q.m) = 0 := by
  simp only [IsInflection, IsLinearlyIndependent, not_or, not_not]

/-- At an inflection point the parabolic discriminant automatically vanishes. -/
theorem discriminant_eq_zero_of_isInflection {Q : QuadraticPair} (h : Q.IsInflection) :
    Q.discriminant = 0 := by
  rw [isInflection_iff] at h
  rcases h with ⟨h1, h2, h3⟩
  simp [discriminant, h1, h2, h3]

/-- Every hyperbolic quadratic pair is linearly independent. -/
theorem isLinearlyIndependent_of_isHyperbolic {Q : QuadraticPair} (h : Q.IsHyperbolic) :
    Q.IsLinearlyIndependent := by
  by_contra hdep
  have hz : Q.discriminant = 0 := discriminant_eq_zero_of_isInflection hdep
  rw [isHyperbolic_iff, hz] at h
  exact lt_irrefl 0 h

/-- Every elliptic quadratic pair is linearly independent. -/
theorem isLinearlyIndependent_of_isElliptic {Q : QuadraticPair} (h : Q.IsElliptic) :
    Q.IsLinearlyIndependent := by
  by_contra hdep
  have hz : Q.discriminant = 0 := discriminant_eq_zero_of_isInflection hdep
  rw [isElliptic_iff, hz] at h
  exact lt_irrefl 0 h

/-- Hyperbolic and elliptic classes are disjoint. -/
theorem not_isElliptic_of_isHyperbolic {Q : QuadraticPair} (h : Q.IsHyperbolic) :
    ¬ Q.IsElliptic := by
  intro he
  exact not_lt_of_gt h he

/-- Hyperbolic and parabolic classes are disjoint. -/
theorem not_isParabolic_of_isHyperbolic {Q : QuadraticPair} (h : Q.IsHyperbolic) :
    ¬ Q.IsParabolic := by
  rintro ⟨hd, _⟩
  rw [isHyperbolic_iff, hd] at h
  exact lt_irrefl 0 h

/-- Hyperbolic and inflection classes are disjoint. -/
theorem not_isInflection_of_isHyperbolic {Q : QuadraticPair} (h : Q.IsHyperbolic) :
    ¬ Q.IsInflection :=
  fun hi ↦ hi (isLinearlyIndependent_of_isHyperbolic h)

/-- Elliptic and parabolic classes are disjoint. -/
theorem not_isParabolic_of_isElliptic {Q : QuadraticPair} (h : Q.IsElliptic) :
    ¬ Q.IsParabolic := by
  rintro ⟨hd, _⟩
  rw [isElliptic_iff, hd] at h
  exact lt_irrefl 0 h

/-- Elliptic and inflection classes are disjoint. -/
theorem not_isInflection_of_isElliptic {Q : QuadraticPair} (h : Q.IsElliptic) :
    ¬ Q.IsInflection :=
  fun hi ↦ hi (isLinearlyIndependent_of_isElliptic h)

/-- Parabolic and inflection classes are disjoint. -/
theorem not_isInflection_of_isParabolic {Q : QuadraticPair} (h : Q.IsParabolic) :
    ¬ Q.IsInflection :=
  fun hi ↦ hi h.2

/-- **Four-way point classification partition.** Every quadratic pair `Q` satisfies at least one
of `IsHyperbolic`, `IsElliptic`, `IsParabolic`, `IsInflection`, and the four strata are pairwise
disjoint. -/
theorem classification_partition (Q : QuadraticPair) :
    (Q.IsHyperbolic ∨ Q.IsElliptic ∨ Q.IsParabolic ∨ Q.IsInflection) ∧
      (Q.IsHyperbolic → ¬ Q.IsElliptic ∧ ¬ Q.IsParabolic ∧ ¬ Q.IsInflection) ∧
      (Q.IsElliptic → ¬ Q.IsParabolic ∧ ¬ Q.IsInflection) ∧
      (Q.IsParabolic → ¬ Q.IsInflection) := by
  refine ⟨?_, fun h ↦ ⟨not_isElliptic_of_isHyperbolic h, not_isParabolic_of_isHyperbolic h,
    not_isInflection_of_isHyperbolic h⟩,
    fun h ↦ ⟨not_isParabolic_of_isElliptic h, not_isInflection_of_isElliptic h⟩,
    not_isInflection_of_isParabolic⟩
  rcases lt_trichotomy Q.discriminant 0 with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · by_cases hli : Q.IsLinearlyIndependent
    · exact Or.inr (Or.inr (Or.inl ⟨heq, hli⟩))
    · exact Or.inr (Or.inr (Or.inr hli))
  · exact Or.inl hgt

/-! ### `GL(2, ℝ) × GL(2, ℝ)` action and relative invariance -/

/-- Source change-of-coordinates action by `A ∈ M₂(ℝ)` acting by matrix congruence
`M ↦ Aᵀ M A` on both binary quadratic forms. -/
def actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) : QuadraticPair :=
  let M₁ := Aᵀ * Q.mat₁ * A
  let M₂ := Aᵀ * Q.mat₂ * A
  { a := M₁ 0 0
    b := M₁ 0 1
    c := M₁ 1 1
    l := M₂ 0 0
    m := M₂ 0 1
    n := M₂ 1 1 }

/-- Target normal-plane linear action by `B ∈ M₂(ℝ)` sending `(Q₁, Q₂)` to
`(B₀₀ Q₁ + B₀₁ Q₂, B₁₀ Q₁ + B₁₁ Q₂)`. -/
def actTarget (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) : QuadraticPair :=
  { a := B 0 0 * Q.a + B 0 1 * Q.l
    b := B 0 0 * Q.b + B 0 1 * Q.m
    c := B 0 0 * Q.c + B 0 1 * Q.n
    l := B 1 0 * Q.a + B 1 1 * Q.l
    m := B 1 0 * Q.b + B 1 1 * Q.m
    n := B 1 0 * Q.c + B 1 1 * Q.n }

/-- Combined `GL(2, ℝ) × GL(2, ℝ)` action applying source congruence `A` and target linear
transformation `B`. -/
def act (Q : QuadraticPair) (A B : Matrix (Fin 2) (Fin 2) ℝ) : QuadraticPair :=
  (Q.actSource A).actTarget B

/-- Defining formula for `QuadraticPair.act`. -/
theorem act_def (Q : QuadraticPair) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Q.act A B = (Q.actSource A).actTarget B := rfl

/-- The source action transforms `mat₁` by congruence `Aᵀ * Q.mat₁ * A`. -/
theorem mat₁_actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).mat₁ = Aᵀ * Q.mat₁ * A := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one, mat₁_one_zero, mat₁_zero_zero, mat₁_zero_one,
      mat₁_one_one, actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  · rfl

/-- The source action transforms `mat₂` by congruence `Aᵀ * Q.mat₂ * A`. -/
theorem mat₂_actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).mat₂ = Aᵀ * Q.mat₂ * A := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one, mat₂_one_zero, mat₂_zero_zero, mat₂_zero_one,
      mat₂_one_one, actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  · rfl

/-- Source action commutes with target action:
`(Q.actSource A).actTarget B = (Q.actTarget B).actSource A`. -/
theorem actSource_actTarget_comm (Q : QuadraticPair) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).actTarget B = (Q.actTarget B).actSource A := by
  ext <;>
    simp only [actSource, actTarget, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one,
      mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one] <;> ring

@[simp]
theorem actSource_one (Q : QuadraticPair) : Q.actSource 1 = Q := by
  ext <;>
    simp [actSource, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem actTarget_one (Q : QuadraticPair) : Q.actTarget 1 = Q := by
  ext <;> simp [actTarget]

@[simp]
theorem act_one_one (Q : QuadraticPair) : Q.act 1 1 = Q := by
  simp [act]

/-- Multiplicativity of the source action:
`(Q.actSource A₁).actSource A₂ = Q.actSource (A₁ * A₂)`. -/
theorem actSource_mul (Q : QuadraticPair) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A₁).actSource A₂ = Q.actSource (A₁ * A₂) := by
  have h1 : A₂ᵀ * (Q.actSource A₁).mat₁ * A₂ = (A₁ * A₂)ᵀ * Q.mat₁ * (A₁ * A₂) := by
    rw [mat₁_actSource, Matrix.transpose_mul]
    noncomm_ring
  have h2 : A₂ᵀ * (Q.actSource A₁).mat₂ * A₂ = (A₁ * A₂)ᵀ * Q.mat₂ * (A₁ * A₂) := by
    rw [mat₂_actSource, Matrix.transpose_mul]
    noncomm_ring
  ext
  · exact congrFun (congrFun h1 0) 0
  · exact congrFun (congrFun h1 0) 1
  · exact congrFun (congrFun h1 1) 1
  · exact congrFun (congrFun h2 0) 0
  · exact congrFun (congrFun h2 0) 1
  · exact congrFun (congrFun h2 1) 1

/-- Multiplicativity of the target action:
`(Q.actTarget B₁).actTarget B₂ = Q.actTarget (B₂ * B₁)`. -/
theorem actTarget_mul (Q : QuadraticPair) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B₁).actTarget B₂ = Q.actTarget (B₂ * B₁) := by
  ext <;> simp only [actTarget, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Composition law for the combined `GL(2, ℝ) × GL(2, ℝ)` action:
`(Q.act A₁ B₁).act A₂ B₂ = Q.act (A₁ * A₂) (B₂ * B₁)`. -/
theorem act_act (Q : QuadraticPair) (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.act A₁ B₁).act A₂ B₂ = Q.act (A₁ * A₂) (B₂ * B₁) := by
  rw [act, act, ← actSource_actTarget_comm, actSource_mul, actTarget_mul, act]

@[simp] theorem actTarget_a (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).a = B 0 0 * Q.a + B 0 1 * Q.l := rfl

@[simp] theorem actTarget_b (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).b = B 0 0 * Q.b + B 0 1 * Q.m := rfl

@[simp] theorem actTarget_c (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).c = B 0 0 * Q.c + B 0 1 * Q.n := rfl

@[simp] theorem actTarget_l (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).l = B 1 0 * Q.a + B 1 1 * Q.l := rfl

@[simp] theorem actTarget_m (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).m = B 1 0 * Q.b + B 1 1 * Q.m := rfl

@[simp] theorem actTarget_n (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).n = B 1 0 * Q.c + B 1 1 * Q.n := rfl

@[simp] theorem actSource_a (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).a = Q.a * A 0 0 ^ 2 + 2 * Q.b * A 0 0 * A 1 0 + Q.c * A 1 0 ^ 2 := by
  simp only [actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one]; ring

@[simp] theorem actSource_b (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).b =
      Q.a * A 0 0 * A 0 1 + Q.b * (A 0 0 * A 1 1 + A 0 1 * A 1 0) + Q.c * A 1 0 * A 1 1 := by
  simp only [actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one]; ring

@[simp] theorem actSource_c (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).c = Q.a * A 0 1 ^ 2 + 2 * Q.b * A 0 1 * A 1 1 + Q.c * A 1 1 ^ 2 := by
  simp only [actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one]; ring

@[simp] theorem actSource_l (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).l = Q.l * A 0 0 ^ 2 + 2 * Q.m * A 0 0 * A 1 0 + Q.n * A 1 0 ^ 2 := by
  simp only [actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]; ring

@[simp] theorem actSource_m (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).m =
      Q.l * A 0 0 * A 0 1 + Q.m * (A 0 0 * A 1 1 + A 0 1 * A 1 0) + Q.n * A 1 0 * A 1 1 := by
  simp only [actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]; ring

@[simp] theorem actSource_n (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).n = Q.l * A 0 1 ^ 2 + 2 * Q.m * A 0 1 * A 1 1 + Q.n * A 1 1 ^ 2 := by
  simp only [actSource, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]; ring

/-- Source evaluation formula: `(Q.actSource A).eval₁ x y` evaluates `Q.eval₁` at `A *ᵥ ![x, y]`. -/
theorem eval₁_actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (Q.actSource A).eval₁ x y = Q.eval₁ ((A *ᵥ ![x, y]) 0) ((A *ᵥ ![x, y]) 1) := by
  simp only [eval₁, actSource, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one]
  ring

/-- Source evaluation formula: `(Q.actSource A).eval₂ x y` evaluates `Q.eval₂` at `A *ᵥ ![x, y]`. -/
theorem eval₂_actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (Q.actSource A).eval₂ x y = Q.eval₂ ((A *ᵥ ![x, y]) 0) ((A *ᵥ ![x, y]) 1) := by
  simp only [eval₂, actSource, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]
  ring

/-- Target evaluation formula for the first form. -/
theorem eval₁_actTarget (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (Q.actTarget B).eval₁ x y = B 0 0 * Q.eval₁ x y + B 0 1 * Q.eval₂ x y := by
  simp only [eval₁, eval₂, actTarget]
  ring

/-- Target evaluation formula for the second form. -/
theorem eval₂_actTarget (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (Q.actTarget B).eval₂ x y = B 1 0 * Q.eval₁ x y + B 1 1 * Q.eval₂ x y := by
  simp only [eval₁, eval₂, actTarget]
  ring

/-- Under target action `B`, the asymptotic form scales by `B.det`. -/
theorem asymptoticForm_actTarget (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (Q.actTarget B).asymptoticForm x y = B.det * Q.asymptoticForm x y := by
  simp only [asymptoticForm, actTarget, Matrix.det_fin_two]
  ring

/-- Under source action `A`, the asymptotic form transforms by `A.det` times pullback along `A`. -/
theorem asymptoticForm_actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (Q.actSource A).asymptoticForm x y =
      A.det * Q.asymptoticForm ((A *ᵥ ![x, y]) 0) ((A *ᵥ ![x, y]) 1) := by
  simp only [asymptoticForm, actSource, Matrix.det_fin_two, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]
  ring

/-- Under target action `B`, the parabolic discriminant scales by `B.det ^ 2`. -/
theorem discriminant_actTarget (Q : QuadraticPair) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actTarget B).discriminant = B.det ^ 2 * Q.discriminant := by
  simp only [discriminant, actTarget, Matrix.det_fin_two]
  ring

/-- Under source action `A`, the parabolic discriminant scales by `A.det ^ 4`. -/
theorem discriminant_actSource (Q : QuadraticPair) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.actSource A).discriminant = A.det ^ 4 * Q.discriminant := by
  simp only [discriminant, actSource, Matrix.det_fin_two, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two,
    mat₁_zero_zero, mat₁_zero_one, mat₁_one_zero, mat₁_one_one,
    mat₂_zero_zero, mat₂_zero_one, mat₂_one_zero, mat₂_one_one]
  ring

/-- **Fundamental relative-invariant theorem.** Under the `GL(2, ℝ) × GL(2, ℝ)` action, the
parabolic discriminant transforms as
`(Q.act A B).discriminant = A.det ^ 4 * B.det ^ 2 * Q.discriminant`. -/
theorem discriminant_act (Q : QuadraticPair) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q.act A B).discriminant = A.det ^ 4 * B.det ^ 2 * Q.discriminant := by
  rw [act, discriminant_actTarget, discriminant_actSource]
  ring

/-- Linear independence is preserved by invertible target transformations. -/
theorem isLinearlyIndependent_actTarget_iff {Q : QuadraticPair} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.det ≠ 0) :
    (Q.actTarget B).IsLinearlyIndependent ↔ Q.IsLinearlyIndependent := by
  have h1 : (Q.actTarget B).a * (Q.actTarget B).m - (Q.actTarget B).b * (Q.actTarget B).l =
      B.det * (Q.a * Q.m - Q.b * Q.l) := by
    simp only [actTarget, Matrix.det_fin_two]; ring
  have h2 : (Q.actTarget B).a * (Q.actTarget B).n - (Q.actTarget B).c * (Q.actTarget B).l =
      B.det * (Q.a * Q.n - Q.c * Q.l) := by
    simp only [actTarget, Matrix.det_fin_two]; ring
  have h3 : (Q.actTarget B).b * (Q.actTarget B).n - (Q.actTarget B).c * (Q.actTarget B).m =
      B.det * (Q.b * Q.n - Q.c * Q.m) := by
    simp only [actTarget, Matrix.det_fin_two]; ring
  simp only [IsLinearlyIndependent, h1, h2, h3, mul_ne_zero_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl ⟨hB, h⟩
    · exact Or.inr (Or.inl ⟨hB, h⟩)
    · exact Or.inr (Or.inr ⟨hB, h⟩)

/-- A quadratic pair is an inflection point if and only if its asymptotic form vanishes
identically. -/
theorem isInflection_iff_asymptoticForm_eq_zero (Q : QuadraticPair) :
    Q.IsInflection ↔ ∀ x y : ℝ, Q.asymptoticForm x y = 0 := by
  rw [isInflection_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ x y
    simp [asymptoticForm, h1, h2, h3]
  · intro h
    have h10 := h 1 0
    have h01 := h 0 1
    have h11 := h 1 1
    simp only [asymptoticForm, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      add_zero, zero_add] at h10 h01 h11
    refine ⟨h10, ?_, h01⟩
    linarith

/-- Linear independence is preserved by invertible source changes of coordinates. -/
theorem isLinearlyIndependent_actSource_iff {Q : QuadraticPair} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) :
    (Q.actSource A).IsLinearlyIndependent ↔ Q.IsLinearlyIndependent := by
  suffices h : (Q.actSource A).IsInflection ↔ Q.IsInflection by
    simp only [IsInflection] at h
    exact not_iff_not.mp h
  rw [isInflection_iff_asymptoticForm_eq_zero, isInflection_iff_asymptoticForm_eq_zero]
  constructor
  · intro h x y
    let v := A⁻¹ *ᵥ ![x, y]
    have hv : A *ᵥ ![v 0, v 1] = ![x, y] := by
      have hv_eq : ![v 0, v 1] = v := by
        ext i
        fin_cases i <;> rfl
      rw [hv_eq]
      change A *ᵥ (A⁻¹ *ᵥ ![x, y]) = ![x, y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.isUnit, Matrix.one_mulVec]
    have hzero := h (v 0) (v 1)
    rw [asymptoticForm_actSource, hv] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hA
  · intro h x y
    rw [asymptoticForm_actSource, h, mul_zero]

/-- Linear independence is invariant under `GL(2, ℝ) × GL(2, ℝ)`. -/
theorem isLinearlyIndependent_act_iff {Q : QuadraticPair} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Q.act A B).IsLinearlyIndependent ↔ Q.IsLinearlyIndependent := by
  rw [act, isLinearlyIndependent_actTarget_iff hB, isLinearlyIndependent_actSource_iff hA]

/-- Hyperbolicity is strictly `GL(2, ℝ) × GL(2, ℝ)`-invariant. -/
theorem isHyperbolic_act_iff {Q : QuadraticPair} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Q.act A B).IsHyperbolic ↔ Q.IsHyperbolic := by
  have hpos : 0 < A.det ^ 4 * B.det ^ 2 := by
    have hA2 : 0 < A.det ^ 2 := sq_pos_of_ne_zero hA
    have hA4 : 0 < A.det ^ 4 := by
      have : A.det ^ 4 = (A.det ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_pos hA2
    exact mul_pos hA4 (sq_pos_of_ne_zero hB)
  simp only [IsHyperbolic, discriminant_act]
  exact mul_pos_iff_of_pos_left hpos

/-- Ellipticity is strictly `GL(2, ℝ) × GL(2, ℝ)`-invariant. -/
theorem isElliptic_act_iff {Q : QuadraticPair} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Q.act A B).IsElliptic ↔ Q.IsElliptic := by
  have hpos : 0 < A.det ^ 4 * B.det ^ 2 := by
    have hA4 : 0 < A.det ^ 4 := by
      have : A.det ^ 4 = (A.det ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_pos (sq_pos_of_ne_zero hA)
    exact mul_pos hA4 (sq_pos_of_ne_zero hB)
  simp only [IsElliptic, discriminant_act]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ A.det ^ 4 * B.det ^ 2 * Q.discriminant := mul_nonneg (le_of_lt hpos) hge
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hpos h

/-- Parabolicity is strictly `GL(2, ℝ) × GL(2, ℝ)`-invariant. -/
theorem isParabolic_act_iff {Q : QuadraticPair} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Q.act A B).IsParabolic ↔ Q.IsParabolic := by
  have hne : A.det ^ 4 * B.det ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hA) (pow_ne_zero 2 hB)
  simp only [IsParabolic, discriminant_act, mul_eq_zero, hne, false_or,
    isLinearlyIndependent_act_iff hA hB]

/-- The inflection stratum is strictly `GL(2, ℝ) × GL(2, ℝ)`-invariant. -/
theorem isInflection_act_iff {Q : QuadraticPair} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Q.act A B).IsInflection ↔ Q.IsInflection := by
  simp only [IsInflection, isLinearlyIndependent_act_iff hA hB]

/-! ### Asymptotic direction characterization -/

/-- **Asymptotic direction theorem.** A tangent vector `v = (x, y)` lies in the kernel
of a nontrivial linear combination `u • Q.mat₁ + w • Q.mat₂` if and only if
`Q.asymptoticForm x y = 0`. -/
theorem exists_nontrivial_kernel_iff_asymptoticForm_eq_zero (Q : QuadraticPair) (x y : ℝ) :
    (∃ u w : ℝ, (u ≠ 0 ∨ w ≠ 0) ∧ (u • Q.mat₁ + w • Q.mat₂) *ᵥ ![x, y] = 0) ↔
      Q.asymptoticForm x y = 0 := by
  set p₁ : ℝ := (Q.mat₁ *ᵥ ![x, y]) 0
  set q₁ : ℝ := (Q.mat₁ *ᵥ ![x, y]) 1
  set p₂ : ℝ := (Q.mat₂ *ᵥ ![x, y]) 0
  set q₂ : ℝ := (Q.mat₂ *ᵥ ![x, y]) 1
  have hlin : ∀ u w : ℝ,
      (u • Q.mat₁ + w • Q.mat₂) *ᵥ ![x, y] = 0 ↔
        u * p₁ + w * p₂ = 0 ∧ u * q₁ + w * q₂ = 0 := by
    intro u w
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, p₁, q₁, p₂, q₂] using
        And.intro h0 h1
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · simpa only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          p₁, p₂] using h0
      · simpa only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          q₁, q₂] using h1
  rw [asymptoticForm_eq_det_mulVec]
  change (∃ u w : ℝ, (u ≠ 0 ∨ w ≠ 0) ∧ (u • Q.mat₁ + w • Q.mat₂) *ᵥ ![x, y] = 0) ↔
    p₁ * q₂ - q₁ * p₂ = 0
  constructor
  · rintro ⟨u, w, huw, hker⟩
    rcases (hlin u w).mp hker with ⟨h0, h1⟩
    rcases huw with hu | hw
    · have hcomb : u * (p₁ * q₂ - q₁ * p₂) = q₂ * (u * p₁ + w * p₂) - p₂ * (u * q₁ + w * q₂) := by
        ring
      rw [h0, h1, mul_zero, mul_zero, sub_self] at hcomb
      exact (mul_eq_zero.mp hcomb).resolve_left hu
    · have hcomb : w * (p₁ * q₂ - q₁ * p₂) = p₁ * (u * q₁ + w * q₂) - q₁ * (u * p₁ + w * p₂) := by
        ring
      rw [h0, h1, mul_zero, mul_zero, sub_self] at hcomb
      exact (mul_eq_zero.mp hcomb).resolve_left hw
  · intro hdet
    by_cases hp1 : p₁ ≠ 0
    · refine ⟨-p₂, p₁, Or.inr hp1, (hlin (-p₂) p₁).mpr ⟨by ring, by linarith⟩⟩
    · push Not at hp1
      by_cases hq1 : q₁ ≠ 0
      · refine ⟨-q₂, q₁, Or.inr hq1, (hlin (-q₂) q₁).mpr ⟨by linarith, by ring⟩⟩
      · push Not at hq1
        exact ⟨1, 0, Or.inl one_ne_zero, (hlin 1 0).mpr ⟨by simp [hp1], by simp [hq1]⟩⟩

/-- **Elliptic points have no real asymptotic directions.** If `Q.IsElliptic`, then
`Q.asymptoticForm x y ≠ 0` for every nonzero `(x, y)`. -/
theorem no_asymptotic_direction_of_isElliptic {Q : QuadraticPair} (hE : Q.IsElliptic)
    {x y : ℝ} (hv : x ≠ 0 ∨ y ≠ 0) : Q.asymptoticForm x y ≠ 0 := by
  intro hzero
  set A := Q.minor₁
  set B := Q.minor₂
  set C := Q.minor₃
  have hdisc : B ^ 2 - 4 * A * C < 0 := hE
  have hform : A * x ^ 2 + B * x * y + C * y ^ 2 = 0 := hzero
  have hA : A ≠ 0 := by
    intro hA0
    rw [hA0] at hdisc
    nlinarith [sq_nonneg B]
  have hcomp : (2 * A * x + B * y) ^ 2 + (4 * A * C - B ^ 2) * y ^ 2 =
      4 * A * (A * x ^ 2 + B * x * y + C * y ^ 2) := by ring
  rw [hform, mul_zero] at hcomp
  have hy0 : y = 0 := by
    by_contra hy
    have hpos : 0 < (4 * A * C - B ^ 2) * y ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hy)
    nlinarith [sq_nonneg (2 * A * x + B * y)]
  rw [hy0] at hform
  have hx0 : x = 0 := by
    have : A * x ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with hA0 | hx2
    · exact absurd hA0 hA
    · exact sq_eq_zero_iff.mp hx2
  rcases hv with hx | hy
  · exact hx hx0
  · exact hy hy0

/-- **Parabolic points have a unique projective asymptotic direction.** If `Q.IsParabolic`, there
exists a nonzero vector `(x₀, y₀)` with `Q.asymptoticForm x₀ y₀ = 0`, and every vector `(x, y)`
satisfying `Q.asymptoticForm x y = 0` is a scalar multiple of `(x₀, y₀)`. -/
theorem unique_projective_asymptotic_of_isParabolic {Q : QuadraticPair} (hP : Q.IsParabolic) :
    ∃ x₀ y₀ : ℝ, (x₀ ≠ 0 ∨ y₀ ≠ 0) ∧ Q.asymptoticForm x₀ y₀ = 0 ∧
      ∀ x y : ℝ, Q.asymptoticForm x y = 0 → ∃ t : ℝ, x = t * x₀ ∧ y = t * y₀ := by
  set A := Q.minor₁
  set B := Q.minor₂
  set C := Q.minor₃
  have hdisc : B ^ 2 - 4 * A * C = 0 := hP.1
  have hli : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := hP.2
  by_cases hA : A ≠ 0
  · refine ⟨-B, 2 * A, Or.inr (mul_ne_zero two_ne_zero hA), ?_, ?_⟩
    · change A * (-B) ^ 2 + B * (-B) * (2 * A) + C * (2 * A) ^ 2 = 0
      calc
        A * (-B) ^ 2 + B * (-B) * (2 * A) + C * (2 * A) ^ 2 = -A * (B ^ 2 - 4 * A * C) := by ring
        _ = 0 := by rw [hdisc, mul_zero]
    · intro x y hxy
      have hsq : (2 * A * x + B * y) ^ 2 = 0 := by
        have hcomp : (2 * A * x + B * y) ^ 2 =
            4 * A * (A * x ^ 2 + B * x * y + C * y ^ 2) + (B ^ 2 - 4 * A * C) * y ^ 2 := by ring
        have hf : A * x ^ 2 + B * x * y + C * y ^ 2 = 0 := hxy
        rw [hf, hdisc] at hcomp
        linarith
      have hlin : 2 * A * x + B * y = 0 := sq_eq_zero_iff.mp hsq
      refine ⟨y / (2 * A), ?_, ?_⟩
      · have h2A : (2 * A : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
        field_simp [h2A]
        linarith
      · have h2A : (2 * A : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
        field_simp [h2A]
  · push Not at hA
    have hB : B = 0 := by
      rw [hA] at hdisc
      have : B ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have hC : C ≠ 0 := by
      rcases hli with hA' | hB' | hC'
      · exact absurd hA hA'
      · exact absurd hB hB'
      · exact hC'
    refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
    · change A * 1 ^ 2 + B * 1 * 0 + C * 0 ^ 2 = 0
      simp [hA, hB]
    · intro x y hxy
      have hf : A * x ^ 2 + B * x * y + C * y ^ 2 = 0 := hxy
      rw [hA, hB] at hf
      have hy0 : y = 0 := by
        have : C * y ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hC)
      exact ⟨x, by ring, by simp [hy0]⟩

/-- **Hyperbolic points have two linearly independent asymptotic directions.** If
`Q.IsHyperbolic`, there exist `(x₁, y₁)` and `(x₂, y₂)` with `x₁ y₂ - y₁ x₂ ≠ 0` both satisfying
`Q.asymptoticForm = 0`. -/
theorem two_indep_asymptotic_of_isHyperbolic {Q : QuadraticPair} (hH : Q.IsHyperbolic) :
    ∃ x₁ y₁ x₂ y₂ : ℝ, x₁ * y₂ - y₁ * x₂ ≠ 0 ∧
      Q.asymptoticForm x₁ y₁ = 0 ∧ Q.asymptoticForm x₂ y₂ = 0 := by
  set A := Q.minor₁
  set B := Q.minor₂
  set C := Q.minor₃
  have hdisc : 0 < B ^ 2 - 4 * A * C := hH
  set s := Real.sqrt (B ^ 2 - 4 * A * C)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt (le_of_lt hdisc)
  by_cases hA : A ≠ 0
  · refine ⟨-B + s, 2 * A, -B - s, 2 * A, ?_, ?_, ?_⟩
    · have hdet : (-B + s) * (2 * A) - (2 * A) * (-B - s) = 4 * A * s := by ring
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hA) (ne_of_gt hs_pos)
    · change A * (-B + s) ^ 2 + B * (-B + s) * (2 * A) + C * (2 * A) ^ 2 = 0
      calc
        A * (-B + s) ^ 2 + B * (-B + s) * (2 * A) + C * (2 * A) ^ 2 =
            A * (s ^ 2 - (B ^ 2 - 4 * A * C)) := by ring
        _ = 0 := by rw [hs_sq, sub_self, mul_zero]
    · change A * (-B - s) ^ 2 + B * (-B - s) * (2 * A) + C * (2 * A) ^ 2 = 0
      calc
        A * (-B - s) ^ 2 + B * (-B - s) * (2 * A) + C * (2 * A) ^ 2 =
            A * (s ^ 2 - (B ^ 2 - 4 * A * C)) := by ring
        _ = 0 := by rw [hs_sq, sub_self, mul_zero]
  · push Not at hA
    have hB : B ≠ 0 := by
      intro hB0
      rw [hA, hB0] at hdisc
      linarith
    refine ⟨1, 0, -C, B, ?_, ?_, ?_⟩
    · simp [hB]
    · change A * 1 ^ 2 + B * 1 * 0 + C * 0 ^ 2 = 0
      simp [hA]
    · change A * (-C) ^ 2 + B * (-C) * B + C * B ^ 2 = 0
      rw [hA]
      ring

end QuadraticPair

/-! ### Monge-form surfaces in `ℝ⁴`, height functions, and orthogonal projections -/

/-- A surface in `ℝ⁴` presented in Monge form `(x, y) ↦ (x, y, f₁(x, y), f₂(x, y))`. -/
@[ext]
structure MongeSurface4 where
  /-- First normal coordinate graph function `f₁ : ℝ × ℝ → ℝ`. -/
  f₁ : ℝ × ℝ → ℝ
  /-- Second normal coordinate graph function `f₂ : ℝ × ℝ → ℝ`. -/
  f₂ : ℝ × ℝ → ℝ

namespace MongeSurface4

/-- The Monge embedding `ℝ × ℝ → EuclideanSpace ℝ (Fin 4)` sending `(x, y)` to
`(x, y, f₁(x, y), f₂(x, y))`. -/
noncomputable def embed (S : MongeSurface4) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p.1, p.2, S.f₁ p, S.f₂ p]

/-- Defining formula for `MongeSurface4.embed`. -/
theorem embed_def (S : MongeSurface4) (p : ℝ × ℝ) :
    S.embed p = WithLp.toLp 2 ![p.1, p.2, S.f₁ p, S.f₂ p] := rfl

@[simp] theorem embed_apply_zero (S : MongeSurface4) (p : ℝ × ℝ) : S.embed p 0 = p.1 := rfl

@[simp] theorem embed_apply_one (S : MongeSurface4) (p : ℝ × ℝ) : S.embed p 1 = p.2 := rfl

@[simp] theorem embed_apply_two (S : MongeSurface4) (p : ℝ × ℝ) : S.embed p 2 = S.f₁ p := rfl

@[simp] theorem embed_apply_three (S : MongeSurface4) (p : ℝ × ℝ) : S.embed p 3 = S.f₂ p := rfl

/-- The height function family `H_u(p) = ⟪S.embed p, u⟫` along a direction
`u : EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def heightFamily (S : MongeSurface4) (u : EuclideanSpace ℝ (Fin 4))
    (p : ℝ × ℝ) : ℝ :=
  inner ℝ (S.embed p) u

/-- Defining formula for `MongeSurface4.heightFamily`. -/
theorem heightFamily_def (S : MongeSurface4) (u : EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) :
    S.heightFamily u p = inner ℝ (S.embed p) u := rfl

/-- Coordinate expansion of the height function `S.heightFamily u (x, y)`. -/
theorem heightFamily_eq_sum (S : MongeSurface4) (u : EuclideanSpace ℝ (Fin 4)) (x y : ℝ) :
    S.heightFamily u (x, y) =
      u 0 * x + u 1 * y + u 2 * S.f₁ (x, y) + u 3 * S.f₂ (x, y) := by
  simp only [heightFamily, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_four, embed_apply_zero, embed_apply_one, embed_apply_two, embed_apply_three]

/-- The orthogonal projection family of `S` onto the hyperplane orthogonal to a vector
`u : EuclideanSpace ℝ (Fin 4)`, given by `P_u(p) = S.embed p - ⟪S.embed p, u⟫ • u`
(which is the exact orthogonal projection onto `uᗮ` whenever `‖u‖ = 1`). -/
noncomputable def orthProjFamily (S : MongeSurface4) (u : EuclideanSpace ℝ (Fin 4))
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  S.embed p - S.heightFamily u p • u

/-- Defining formula for `MongeSurface4.orthProjFamily`. -/
theorem orthProjFamily_def (S : MongeSurface4) (u : EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) :
    S.orthProjFamily u p = S.embed p - S.heightFamily u p • u := rfl

/-- When `u` is a unit vector (`‖u‖ = 1`), the orthogonal projection `S.orthProjFamily u p` is
orthogonal to `u`. -/
theorem inner_orthProjFamily_eq_zero (S : MongeSurface4) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ = 1) (p : ℝ × ℝ) :
    inner ℝ (S.orthProjFamily u p) u = 0 := by
  rw [orthProjFamily, inner_sub_left, inner_smul_left, heightFamily, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, conj_trivial, sub_self]

/-- The quadratic Monge surface attached to a `QuadraticPair`, given by
`(x, y) ↦ (x, y, Q.eval₁ x y / 2, Q.eval₂ x y / 2)`. -/
noncomputable def ofQuadraticPair (Q : QuadraticPair) : MongeSurface4 where
  f₁ p := Q.eval₁ p.1 p.2 / 2
  f₂ p := Q.eval₂ p.1 p.2 / 2

@[simp]
theorem ofQuadraticPair_f₁ (Q : QuadraticPair) (p : ℝ × ℝ) :
    (ofQuadraticPair Q).f₁ p = Q.eval₁ p.1 p.2 / 2 := rfl

@[simp]
theorem ofQuadraticPair_f₂ (Q : QuadraticPair) (p : ℝ × ℝ) :
    (ofQuadraticPair Q).f₂ p = Q.eval₂ p.1 p.2 / 2 := rfl

/-- Along a purely normal unit vector `u = (0, 0, cos θ, sin θ)`, the height function of
`ofQuadraticPair Q` is the half-pencil `(cos θ * Q₁ + sin θ * Q₂) / 2`. -/
theorem heightFamily_ofQuadraticPair_normal (Q : QuadraticPair) (u : EuclideanSpace ℝ (Fin 4))
    (h0 : u 0 = 0) (h1 : u 1 = 0) (x y : ℝ) :
    (ofQuadraticPair Q).heightFamily u (x, y) =
      (u 2 * Q.eval₁ x y + u 3 * Q.eval₂ x y) / 2 := by
  rw [heightFamily_eq_sum, h0, h1, ofQuadraticPair_f₁, ofQuadraticPair_f₂]
  ring

end MongeSurface4

end SurfaceFourSpace
