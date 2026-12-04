module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Integral

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant

/-!
# Relative Integral Point Sets and Integrality of Point Multiples

For a Weierstrass curve `W` over a commutative ring `R` and a field `K` equipped with an
`R`-algebra structure, this module introduces the relative affine integral point set
`integralPointSet W K : Set (W.baseChange K).toAffine.Point` consisting of nonsingular `K`-points
whose affine coordinates both belong to the image of `algebraMap R K` (`IsLocalization.IsInteger`).
When `R = ℤ` and `K = ℚ` on an elliptic model, `integralPointSet W ℚ` agrees with `TauCeti`'s
`W.integralPoints`, while remaining defined over arbitrary commutative base rings and without any
ellipticity assumption.

On top of this carrier, we establish symmetries under group negation and `R`-admissible changes of
variables, the `x`-coordinate integrality criterion when `R` is integrally closed in `K`,
unconditional descent (division-closure) of integrality from scalar multiples `n • P` back to `P`
and intermediate divisors `m • P` (`m ∣ n`), Ayad's division-polynomial divisibility criterion
characterizing when `n • P` is integral, and the resulting doubling discriminant divisibility
`ψ₂(x₀, y₀)² ∣ 4 * W.Δ` (specializing to `y₀ ^ 2 ∣ W.Δ` in characteristic-`≠ 2` normal form over
`ℤ`).

## Main declarations

* `PaperLib.WeierstrassCurve.integralPointSet`: set of nonsingular `K`-points of `W.baseChange K`
  with both affine coordinates integral over `R` (`IsLocalization.IsInteger R`).
* `PaperLib.WeierstrassCurve.neg_mem_integralPointSet_iff`: invariance of `integralPointSet W K`
  under group negation.
* `PaperLib.WeierstrassCurve.pointEquivVariableChange_mem_integralPointSet_iff`,
  `PaperLib.WeierstrassCurve.bijOn_pointEquivVariableChange_integralPointSet`: invariance and
  bijectivity under admissible variable changes `C : VariableChange R`.
* `PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff_isInteger_x`: over `R` integrally closed
  in `K`, integrality of the `x`-coordinate suffices for membership in `integralPointSet W K`.
* `PaperLib.WeierstrassCurve.integralPointSet_rat_eq_integralPoints`: agreement
  `integralPointSet W ℚ = W.integralPoints` for `W : WeierstrassCurve ℤ` with
  `(W.baseChange ℚ).IsElliptic`.
* `PaperLib.WeierstrassCurve.exists_mem_integralPointSet_and_exists_notMem_integralPointSet`:
  concrete separation witness on $y^2 = x^3 + x + 1$ over `ℤ`/`ℚ`.
* `PaperLib.WeierstrassCurve.mem_integralPointSet_of_zsmul_mem`,
  `PaperLib.WeierstrassCurve.mem_integralPointSet_of_nsmul_mem`,
  `PaperLib.WeierstrassCurve.zsmul_mem_integralPointSet_of_dvd`,
  `PaperLib.WeierstrassCurve.nsmul_mem_integralPointSet_of_dvd`,
  `PaperLib.WeierstrassCurve.zsmul_notMem_integralPointSet_of_notMem`: unconditional
  division-closure and non-integrality propagation along scalar multiples.
* `PaperLib.WeierstrassCurve.zsmul_mem_integralPointSet_iff_eval_ΨSq_dvd_eval_Φ`,
  `PaperLib.WeierstrassCurve.zsmul_mem_integralPointSet_iff_sq_evalEval_ψ_dvd_eval_Φ`: Ayad's
  univariate and bivariate division-polynomial criteria for `n • P ∈ integralPointSet W K`.
* `PaperLib.WeierstrassCurve.two_nsmul_mem_integralPointSet_iff_sq_evalEval_ψ₂_dvd_eval_Ψ₃`,
  `PaperLib.WeierstrassCurve.sq_evalEval_ψ₂_dvd_four_mul_Δ_of_two_nsmul_mem_integralPointSet`,
  `PaperLib.WeierstrassCurve.sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet_of_isCharNeTwoNF`,
  `PaperLib.WeierstrassCurve.sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet`,
  `PaperLib.WeierstrassCurve.sq_y_dvd_Δ_of_two_nsmul_mem_integralPoints`,
  `PaperLib.WeierstrassCurve.exists_singular_two_nsmul_mem_integralPointSet`,
  `PaperLib.WeierstrassCurve.exists_two_nsmul_pointOfIntegralSolution_mem_integralPoints`: doubling
  criterion, discriminant divisibility without any torsion or ellipticity assumption, and active
  integral-double witnesses on singular $y^2 = x^3$ and elliptic $y^2 = x^3 + 1$.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Relative Integral Point Set -/

section Defs

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (K : Type*) [Field K] [Algebra R K]

/-- The set of nonsingular affine `K`-points of `W.baseChange K` whose affine coordinates both lie
in the image of `algebraMap R K` (`IsLocalization.IsInteger R`). The point at infinity `0` is
excluded. -/
@[expose]
def integralPointSet : Set (W.baseChange K).toAffine.Point :=
  {P | ∃ (x y : K) (hns : (W.baseChange K).toAffine.Nonsingular x y),
    P = .some x y hns ∧ IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y}

/-- Explicit set-builder characterization of `PaperLib.WeierstrassCurve.integralPointSet`. -/
theorem integralPointSet_def :
    integralPointSet W K =
      {P | ∃ (x y : K) (hns : (W.baseChange K).toAffine.Nonsingular x y),
        P = .some x y hns ∧ IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y} :=
  rfl

variable {K} in
/-- A point of `W.baseChange K` belongs to `integralPointSet W K` if and only if it is a
nonsingular affine point whose two coordinates satisfy `IsLocalization.IsInteger R`. -/
@[grind =]
theorem mem_integralPointSet_iff {P : (W.baseChange K).toAffine.Point} :
    P ∈ integralPointSet W K ↔
      ∃ (x y : K) (hns : (W.baseChange K).toAffine.Nonsingular x y),
        P = .some x y hns ∧ IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y :=
  Iff.rfl

/-- The point at infinity `0` does not belong to `integralPointSet W K`. -/
@[simp]
theorem zero_notMem_integralPointSet :
    (0 : (W.baseChange K).toAffine.Point) ∉ integralPointSet W K := by
  rintro ⟨x, y, hns, hP, -, -⟩
  exact Affine.Point.some_ne_zero hns hP.symm

variable {K} in
/-- Every point in `integralPointSet W K` is distinct from the point at infinity `0`. -/
theorem ne_zero_of_mem_integralPointSet {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ integralPointSet W K) : P ≠ 0 := by
  rintro rfl
  exact zero_notMem_integralPointSet W K hP

variable {K} in
/-- A nonsingular affine `K`-point `.some x y hns` belongs to `integralPointSet W K` if and only if
both `x` and `y` satisfy `IsLocalization.IsInteger R`. -/
@[simp, grind =]
theorem some_mem_integralPointSet_iff {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y) :
    (.some x y hns : (W.baseChange K).toAffine.Point) ∈ integralPointSet W K ↔
      IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y := by
  rw [mem_integralPointSet_iff]
  constructor
  · rintro ⟨x', y', _, hEq, hx', hy'⟩
    rw [Affine.Point.some.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨hx', hy'⟩
  · exact fun ⟨hx, hy⟩ ↦ ⟨x, y, hns, rfl, hx, hy⟩

variable {K} in
/-- Any nonsingular affine point with coordinates mapped directly from `R` belongs to
`integralPointSet W K`. -/
theorem algebraMap_some_mem_integralPointSet (x₀ y₀ : R)
    (hns : (W.baseChange K).toAffine.Nonsingular (algebraMap R K x₀) (algebraMap R K y₀)) :
    (.some _ _ hns : (W.baseChange K).toAffine.Point) ∈ integralPointSet W K :=
  (some_mem_integralPointSet_iff W hns).mpr ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩

end Defs

/-! ### 2. Symmetries, Variable Changes, and Rational Agreement -/

section Symmetries

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

section Neg

variable {K : Type*} [Field K] [Algebra R K]

/-- The relative integral point set `integralPointSet W K` is closed under group negation, since
`-(x, y) = (x, -y - a₁x - a₃)` preserves `R`-integrality of both coordinates. -/
theorem neg_mem_integralPointSet {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ integralPointSet W K) : -P ∈ integralPointSet W K := by
  obtain ⟨x, y, hns, rfl, ⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ := (mem_integralPointSet_iff W).mp hP
  rw [Affine.Point.neg_some, some_mem_integralPointSet_iff W]
  refine ⟨⟨x₀, rfl⟩, ⟨-y₀ - W.a₁ * x₀ - W.a₃, ?_⟩⟩
  simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃, map_sub, map_neg, map_mul]

/-- Group negation preserves and reflects membership in `integralPointSet W K`. -/
@[simp]
theorem neg_mem_integralPointSet_iff {P : (W.baseChange K).toAffine.Point} :
    -P ∈ integralPointSet W K ↔ P ∈ integralPointSet W K :=
  ⟨fun h ↦ neg_neg P ▸ neg_mem_integralPointSet W h, neg_mem_integralPointSet W⟩

end Neg

section VariableChange

variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K]

/-- An admissible change of variables `C : VariableChange R` over `R` preserves and reflects
membership in `integralPointSet` under `pointEquivVariableChange`. -/
@[simp]
theorem pointEquivVariableChange_mem_integralPointSet_iff (C : VariableChange R)
    (P : ((C • W).baseChange K).toAffine.Point) :
    W.pointEquivVariableChange K C P ∈ integralPointSet W K ↔ P ∈ integralPointSet (C • W) K := by
  constructor
  · intro hQ
    obtain ⟨x, y, hns, hEq, ⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ := (mem_integralPointSet_iff W).mp hQ
    rw [← (W.pointEquivVariableChange K C).symm_apply_apply P, hEq,
      W.pointEquivVariableChange_symm_some, some_mem_integralPointSet_iff (C • W)]
    refine ⟨⟨((C⁻¹).u : R) ^ 2 * x₀ + (C⁻¹).r, ?_⟩,
      ⟨((C⁻¹).u : R) ^ 3 * y₀ + ((C⁻¹).u : R) ^ 2 * (C⁻¹).s * x₀ + (C⁻¹).t, ?_⟩⟩ <;>
      simp [VariableChange.baseChange, ← VariableChange.map_inv]
  · intro hP
    obtain ⟨x, y, hns, rfl, ⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ := (mem_integralPointSet_iff (C • W)).mp hP
    rw [W.pointEquivVariableChange_some, some_mem_integralPointSet_iff W]
    refine ⟨⟨(C.u : R) ^ 2 * x₀ + C.r, ?_⟩,
      ⟨(C.u : R) ^ 3 * y₀ + (C.u : R) ^ 2 * C.s * x₀ + C.t, ?_⟩⟩ <;>
      simp [VariableChange.baseChange]

/-- An admissible change of variables `C : VariableChange R` restricts via
`W.pointEquivVariableChange K C` to a bijection from `integralPointSet (C • W) K` onto
`integralPointSet W K`. -/
theorem bijOn_pointEquivVariableChange_integralPointSet (C : VariableChange R) :
    Set.BijOn (W.pointEquivVariableChange K C) (integralPointSet (C • W) K)
      (integralPointSet W K) :=
  (W.pointEquivVariableChange K C).toEquiv.bijOn
    (pointEquivVariableChange_mem_integralPointSet_iff W C)

end VariableChange

section IntegrallyClosedIn

variable {K : Type*} [Field K] [Algebra R K] [IsIntegrallyClosedIn R K]

/-- When `R` is integrally closed in `K`, a nonsingular affine `K`-point of `W.baseChange K`
belongs to `integralPointSet W K` if and only if its `x`-coordinate is `R`-integral. -/
theorem some_mem_integralPointSet_iff_isInteger_x {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y) :
    (.some x y hns : (W.baseChange K).toAffine.Point) ∈ integralPointSet W K ↔
      IsLocalization.IsInteger R x := by
  rw [some_mem_integralPointSet_iff W]
  exact ⟨And.left, fun hx ↦ ⟨hx, W.isInteger_y_of_equation_of_isInteger_x hns.1 hx⟩⟩

end IntegrallyClosedIn

end Symmetries

section RationalAgreement

/-- For an integral Weierstrass model `W : WeierstrassCurve ℤ` whose rational base change is
elliptic, `integralPointSet W ℚ` coincides with `W.integralPoints`. -/
@[simp]
theorem integralPointSet_rat_eq_integralPoints (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] :
    integralPointSet W ℚ = W.integralPoints := by
  ext (_ | ⟨x, y, hns⟩)
  · simp [← Affine.Point.zero_def]
  · rw [some_mem_integralPointSet_iff W, W.some_mem_integralPoints_iff]
    constructor
    · rintro ⟨⟨x₀, hx⟩, ⟨y₀, hy⟩⟩
      exact ⟨x₀, y₀, by simpa using hx.symm, by simpa using hy.symm⟩
    · rintro ⟨x₀, y₀, rfl, rfl⟩
      exact ⟨⟨x₀, by simp⟩, ⟨y₀, by simp⟩⟩

private def witnessEllipticCurve : WeierstrassCurve ℤ := ⟨0, 0, 0, 1, 1⟩

private instance instIsEllipticBaseChangeWitness :
    (witnessEllipticCurve.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [witnessEllipticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Nontrivial separation witness for `PaperLib.WeierstrassCurve.integralPointSet`: on the elliptic
curve $y^2 = x^3 + x + 1$ over `ℤ`, the affine rational point $(0, 1)$ lies in
`integralPointSet W ℚ` whereas the affine rational point $(1/4, 9/8)$ is nonzero yet does not lie
in `integralPointSet W ℚ`. -/
theorem exists_mem_integralPointSet_and_exists_notMem_integralPointSet :
    ∃ (W : WeierstrassCurve ℤ) (_ : (W.baseChange ℚ).IsElliptic)
      (P Q : (W.baseChange ℚ).toAffine.Point),
      P ∈ integralPointSet W ℚ ∧ Q ≠ 0 ∧ Q ∉ integralPointSet W ℚ := by
  have hEqP : (witnessEllipticCurve.baseChange ℚ).toAffine.Equation 0 1 := by
    rw [Affine.equation_iff]
    norm_num [witnessEllipticCurve, WeierstrassCurve.baseChange]
  have hEqQ : (witnessEllipticCurve.baseChange ℚ).toAffine.Equation (1 / 4) (9 / 8) := by
    rw [Affine.equation_iff]
    norm_num [witnessEllipticCurve, WeierstrassCurve.baseChange]
  have hnsP := Affine.equation_iff_nonsingular.mp hEqP
  have hnsQ := Affine.equation_iff_nonsingular.mp hEqQ
  refine ⟨witnessEllipticCurve, inferInstance, .some 0 1 hnsP, .some (1 / 4) (9 / 8) hnsQ,
    ?_, Affine.Point.some_ne_zero hnsQ, ?_⟩
  · rw [some_mem_integralPointSet_iff witnessEllipticCurve]
    exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · rw [some_mem_integralPointSet_iff witnessEllipticCurve]
    rintro ⟨⟨x₀, hx₀⟩, -⟩
    have h4 : (4 : ℤ) * x₀ = 1 := by
      have hq : (4 : ℚ) * (x₀ : ℚ) = 1 := by
        have hx' : (x₀ : ℚ) = 1 / 4 := by simpa using hx₀
        linarith
      exact_mod_cast hq
    omega

end RationalAgreement

/-! ### 3. Division-Closure and Descent of Integral Points -/

section Descent

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [DecidableEq K] [Algebra R K]
  [IsIntegrallyClosedIn R K] (W : WeierstrassCurve R)

/-- Unconditional integrality descent along `ℤ`-scalar multiplication: if `n • P` belongs to
`integralPointSet W K` over a base `R` integrally closed in `K`, then `P` itself belongs to
`integralPointSet W K`. -/
theorem mem_integralPointSet_of_zsmul_mem {n : ℤ} {P : (W.baseChange K).toAffine.Point}
    (h : n • P ∈ integralPointSet W K) : P ∈ integralPointSet W K := by
  rcases P with _ | ⟨x, y, hns⟩
  · rw [← Affine.Point.zero_def, smul_zero] at h
    exact (zero_notMem_integralPointSet W K h).elim
  · obtain ⟨x', y', hns', hnP, hx', -⟩ := (mem_integralPointSet_iff W).mp h
    exact (some_mem_integralPointSet_iff W hns).mpr
      (W.isInteger_of_zsmul_isInteger hns hns' hnP hx')

/-- Unconditional integrality descent along `ℕ`-scalar multiplication: if `n • P` belongs to
`integralPointSet W K`, then `P` belongs to `integralPointSet W K`. -/
theorem mem_integralPointSet_of_nsmul_mem {n : ℕ} {P : (W.baseChange K).toAffine.Point}
    (h : n • P ∈ integralPointSet W K) : P ∈ integralPointSet W K :=
  mem_integralPointSet_of_zsmul_mem W (n := (n : ℤ)) (by simpa only [natCast_zsmul] using h)

/-- Divisibility monotonicity of `integralPointSet W K` for `ℤ`-multiples: if `m ∣ n` and
`n • P ∈ integralPointSet W K`, then `m • P ∈ integralPointSet W K`. -/
theorem zsmul_mem_integralPointSet_of_dvd {m n : ℤ} (hmn : m ∣ n)
    {P : (W.baseChange K).toAffine.Point} (h : n • P ∈ integralPointSet W K) :
    m • P ∈ integralPointSet W K := by
  obtain ⟨k, rfl⟩ := hmn
  rw [mul_comm, mul_smul] at h
  exact mem_integralPointSet_of_zsmul_mem W h

/-- Divisibility monotonicity of `integralPointSet W K` for `ℕ`-multiples: if `m ∣ n` and
`n • P ∈ integralPointSet W K`, then `m • P ∈ integralPointSet W K`. -/
theorem nsmul_mem_integralPointSet_of_dvd {m n : ℕ} (hmn : m ∣ n)
    {P : (W.baseChange K).toAffine.Point} (h : n • P ∈ integralPointSet W K) :
    m • P ∈ integralPointSet W K := by
  obtain ⟨k, rfl⟩ := hmn
  rw [mul_comm, mul_smul] at h
  exact mem_integralPointSet_of_nsmul_mem W h

/-- Contrapositive propagation of non-integrality: if `P ∉ integralPointSet W K`, then no integer
multiple `n • P` can belong to `integralPointSet W K` (including `n • P = 0`, since
`0 ∉ integralPointSet W K`). -/
theorem zsmul_notMem_integralPointSet_of_notMem {P : (W.baseChange K).toAffine.Point}
    (hP : P ∉ integralPointSet W K) (n : ℤ) :
    n • P ∉ integralPointSet W K :=
  fun h ↦ hP (mem_integralPointSet_of_zsmul_mem W h)

/-- Natural-multiple companion of `zsmul_notMem_integralPointSet_of_notMem`. -/
theorem nsmul_notMem_integralPointSet_of_notMem {P : (W.baseChange K).toAffine.Point}
    (hP : P ∉ integralPointSet W K) (n : ℕ) :
    n • P ∉ integralPointSet W K :=
  fun h ↦ hP (mem_integralPointSet_of_nsmul_mem W h)

end Descent

section DescentRat

variable (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]

/-- Specialization of `mem_integralPointSet_of_zsmul_mem` to `W.integralPoints` over `ℤ`/`ℚ`. -/
theorem mem_integralPoints_of_zsmul_mem {n : ℤ} {P : (W.baseChange ℚ).toAffine.Point}
    (h : n • P ∈ W.integralPoints) : P ∈ W.integralPoints := by
  rw [← integralPointSet_rat_eq_integralPoints W] at h ⊢
  exact mem_integralPointSet_of_zsmul_mem W h

/-- Specialization of `mem_integralPointSet_of_nsmul_mem` to `W.integralPoints` over `ℤ`/`ℚ`. -/
theorem mem_integralPoints_of_nsmul_mem {n : ℕ} {P : (W.baseChange ℚ).toAffine.Point}
    (h : n • P ∈ W.integralPoints) : P ∈ W.integralPoints := by
  rw [← integralPointSet_rat_eq_integralPoints W] at h ⊢
  exact mem_integralPointSet_of_nsmul_mem W h

/-- Specialization of `zsmul_mem_integralPointSet_of_dvd` to `W.integralPoints` over `ℤ`/`ℚ`. -/
theorem zsmul_mem_integralPoints_of_dvd {m n : ℤ} (hmn : m ∣ n)
    {P : (W.baseChange ℚ).toAffine.Point} (h : n • P ∈ W.integralPoints) :
    m • P ∈ W.integralPoints := by
  rw [← integralPointSet_rat_eq_integralPoints W] at h ⊢
  exact zsmul_mem_integralPointSet_of_dvd W hmn h

/-- Specialization of `nsmul_mem_integralPointSet_of_dvd` to `W.integralPoints` over `ℤ`/`ℚ`. -/
theorem nsmul_mem_integralPoints_of_dvd {m n : ℕ} (hmn : m ∣ n)
    {P : (W.baseChange ℚ).toAffine.Point} (h : n • P ∈ W.integralPoints) :
    m • P ∈ W.integralPoints := by
  rw [← integralPointSet_rat_eq_integralPoints W] at h ⊢
  exact nsmul_mem_integralPointSet_of_dvd W hmn h

end DescentRat

/-! ### 4. Ayad's Division-Polynomial Criterion & Doubling Discriminant Divisibility -/

section Ayad

private lemma equation_of_algebraMap_nonsingular {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve R) {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y) {x₀ y₀ : R}
    (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y) :
    W.toAffine.Equation x₀ y₀ := by
  have hEq : (W.map (algebraMap R K)).toAffine.Equation
      (algebraMap R K x₀) (algebraMap R K y₀) := by
    simpa only [WeierstrassCurve.baseChange, hx, hy] using hns.1
  exact (W.toAffine.map_equation (IsFractionRing.injective R K) x₀ y₀).mp hEq

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve R)

/-- **Ayad's univariate division-polynomial integrality criterion**: for an integrally closed
commutative ring `R` with fraction field `K` and a nonsingular `K`-point `P = (x, y)` of `W` whose
`x`-coordinate is `algebraMap R K x₀`, the multiple `n • P` belongs to `integralPointSet W K`
if and only if `n • P ≠ 0` and `(W.ΨSq n).eval x₀ ∣ (W.Φ n).eval x₀` in `R`. -/
theorem zsmul_mem_integralPointSet_iff_eval_ΨSq_dvd_eval_Φ
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {x₀ : R} (hx : algebraMap R K x₀ = x) (n : ℤ) :
    n • (Affine.Point.some x y hns) ∈ integralPointSet W K ↔
      n • (Affine.Point.some x y hns) ≠ 0 ∧ (W.ΨSq n).eval x₀ ∣ (W.Φ n).eval x₀ := by
  constructor
  · intro hmem
    refine ⟨ne_zero_of_mem_integralPointSet W hmem, ?_⟩
    obtain ⟨x', y', hns', hnP, ⟨c, rfl⟩, -⟩ := (mem_integralPointSet_iff W).mp hmem
    have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (W.baseChange K) hns hns' hnP
    rw [← hx, WeierstrassCurve.baseChange, map_ΨSq, eval_map_apply, map_Φ, eval_map_apply,
      ← map_mul] at hid
    exact ⟨c, (IsFractionRing.injective R K hid).symm.trans (mul_comm _ _)⟩
  · rintro ⟨hne, c, hc⟩
    rcases hP : n • (Affine.Point.some x y hns) with _ | ⟨x', y', hns'⟩
    · exact (hne hP).elim
    · rw [some_mem_integralPointSet_iff_isInteger_x W hns']
      have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (W.baseChange K) hns hns' hP
      have hneΨ : ((W.baseChange K).ΨSq n).eval x ≠ 0 :=
        eval_ΨSq_ne_zero_of_zsmul_ne_zero (W.baseChange K) hns hne
      have hcK := congrArg (algebraMap R K) hc
      rw [map_mul, ← eval_map_apply, ← map_Φ, ← eval_map_apply, ← map_ΨSq,
        ← WeierstrassCurve.baseChange, hx] at hcK
      refine ⟨c, mul_right_cancel₀ hneΨ ?_⟩
      rw [hid, hcK, mul_comm]

/-- **Ayad's bivariate division-polynomial integrality criterion**: for an integrally closed
commutative ring `R` with fraction field `K` and a nonsingular `K`-point `P = (x, y)` of `W` with
`algebraMap R K x₀ = x` and `algebraMap R K y₀ = y`, the multiple `n • P` belongs to
`integralPointSet W K` if and only if `n • P ≠ 0` and
`(W.ψ n).evalEval x₀ y₀ ^ 2 ∣ (W.Φ n).eval x₀` in `R`. -/
theorem zsmul_mem_integralPointSet_iff_sq_evalEval_ψ_dvd_eval_Φ
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y) (n : ℤ) :
    n • (Affine.Point.some x y hns) ∈ integralPointSet W K ↔
      n • (Affine.Point.some x y hns) ≠ 0 ∧
        (W.ψ n).evalEval x₀ y₀ ^ 2 ∣ (W.Φ n).eval x₀ := by
  have hEq₀ := equation_of_algebraMap_nonsingular W hns hx hy
  rw [zsmul_mem_integralPointSet_iff_eval_ΨSq_dvd_eval_Φ W hns hx n,
    ← W.evalEval_Ψ_sq_eq_eval_ΨSq hEq₀ n, ← W.evalEval_ψ_eq_evalEval_Ψ hEq₀ n]

/-- **Doubling integrality criterion (`n = 2`)**: for an integrally closed commutative ring `R` with
fraction field `K` and a nonsingular `K`-point `P = (x, y)` with coordinates `x₀, y₀ : R`, the
double `(2 : ℕ) • P` belongs to `integralPointSet W K` if and only if `W.ψ₂.evalEval x₀ y₀ ≠ 0`
and `W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ W.Ψ₃.eval x₀` in `R`. -/
theorem two_nsmul_mem_integralPointSet_iff_sq_evalEval_ψ₂_dvd_eval_Ψ₃
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y) :
    (2 : ℕ) • (Affine.Point.some x y hns) ∈ integralPointSet W K ↔
      W.ψ₂.evalEval x₀ y₀ ≠ 0 ∧ W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ W.Ψ₃.eval x₀ := by
  have hEq₀ := equation_of_algebraMap_nonsingular W hns hx hy
  rw [← natCast_zsmul, Nat.cast_ofNat,
    zsmul_mem_integralPointSet_iff_sq_evalEval_ψ_dvd_eval_Φ W hns hx hy 2, ψ_two]
  have hne_iff : (2 : ℤ) • (Affine.Point.some x y hns) ≠ 0 ↔ W.ψ₂.evalEval x₀ y₀ ≠ 0 := by
    refine not_congr ?_
    rw [two_zsmul, Affine.Point.some_add_self_eq_zero_iff hns, ← WeierstrassCurve.ψ₂, ← hx, ← hy,
      WeierstrassCurve.baseChange, map_ψ₂, map_mapRingHom_evalEval,
      IsFractionRing.to_map_eq_zero_iff]
  have hdvd_iff : W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ (W.Φ 2).eval x₀ ↔
      W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ W.Ψ₃.eval x₀ := by
    rw [W.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, eval_sub, eval_mul, eval_X, ← W.evalEval_ψ₂_sq hEq₀]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨x₀ - k, by linear_combination -hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨x₀ - k, by linear_combination -hk⟩⟩
  exact and_congr hne_iff hdvd_iff

/-- **Doubling discriminant divisibility**: if `P = (x, y)` has `R`-integral coordinates `(x₀, y₀)`
over an integrally closed commutative ring `R` with fraction field `K` and `(2 : ℕ) • P` also
belongs to `integralPointSet W K`, then `W.ψ₂.evalEval x₀ y₀ ≠ 0` and
`W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * W.Δ` in `R` (with no torsion hypothesis on `P`). -/
theorem sq_evalEval_ψ₂_dvd_four_mul_Δ_of_two_nsmul_mem_integralPointSet
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y)
    (h2 : (2 : ℕ) • (Affine.Point.some x y hns) ∈ integralPointSet W K) :
    W.ψ₂.evalEval x₀ y₀ ≠ 0 ∧ W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * W.Δ := by
  have hEq₀ := equation_of_algebraMap_nonsingular W hns hx hy
  obtain ⟨hψ₂, hΨ₃⟩ :=
    (two_nsmul_mem_integralPointSet_iff_sq_evalEval_ψ₂_dvd_eval_Ψ₃ W hns hx hy).mp h2
  exact ⟨hψ₂, W.dvd_four_mul_Δ_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃
    (W.evalEval_ψ₂_sq hEq₀).dvd (dvd_mul_of_dvd_right hΨ₃ 4)⟩

end Ayad

section ShortDoubling

/-- **Characteristic-`≠ 2` normal-form doubling divisibility over an integrally closed domain**:
if `W : WeierstrassCurve R` satisfies `[W.IsCharNeTwoNF]` over an integrally closed domain `R` with
`(2 : R) ≠ 0` and fraction field `K`, and a nonsingular `K`-point `P = (x, y)` with `R`-integral
coordinates `(x₀, y₀)` satisfies `(2 : ℕ) • P ∈ integralPointSet W K`, then `y₀ ≠ 0` and
`y₀ ^ 2 ∣ W.Δ` in `R` (with no torsion or ellipticity hypothesis). -/
theorem sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet_of_isCharNeTwoNF
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) [W.IsCharNeTwoNF] (h2R : (2 : R) ≠ 0)
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y)
    (h2 : (2 : ℕ) • Affine.Point.some x y hns ∈ integralPointSet W K) :
    y₀ ≠ 0 ∧ y₀ ^ 2 ∣ W.Δ := by
  obtain ⟨hψ₂, k, hk⟩ :=
    sq_evalEval_ψ₂_dvd_four_mul_Δ_of_two_nsmul_mem_integralPointSet W hns hx hy h2
  rw [W.evalEval_ψ₂_of_isCharNeTwoNF] at hψ₂ hk
  have h4 : (4 : R) ≠ 0 := by
    rw [show (4 : R) = 2 * 2 by ring]
    exact mul_ne_zero h2R h2R
  refine ⟨right_ne_zero_of_mul hψ₂, k, mul_left_cancel₀ h4 ?_⟩
  linear_combination hk

/-- **Characteristic-`≠ 2` normal-form doubling divisibility over `ℤ`**: if `W : WeierstrassCurve ℤ`
is in characteristic-`≠ 2` normal form (`a₁ = a₃ = 0`), and a nonsingular rational point
`P = (x, y)` with integer coordinates `(x₀, y₀)` has `(2 : ℕ) • P ∈ integralPointSet W ℚ`, then
`y₀ ≠ 0` and `y₀ ^ 2 ∣ W.Δ` in `ℤ` (with no torsion or ellipticity hypothesis). -/
theorem sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet
    (W : WeierstrassCurve ℤ) [W.IsCharNeTwoNF]
    {x y : ℚ} (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    {x₀ y₀ : ℤ} (hx : (x₀ : ℚ) = x) (hy : (y₀ : ℚ) = y)
    (h2 : (2 : ℕ) • Affine.Point.some x y hns ∈ integralPointSet W ℚ) :
    y₀ ≠ 0 ∧ y₀ ^ 2 ∣ W.Δ :=
  sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet_of_isCharNeTwoNF W (by norm_num) hns hx hy h2

/-- Elliptic-model specialization of `sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet` to
`W.integralPoints` over `ℤ`/`ℚ`: if `W : WeierstrassCurve ℤ` satisfies `[W.IsCharNeTwoNF]` and
`[(W.baseChange ℚ).IsElliptic]`, and `(2 : ℕ) • P ∈ W.integralPoints` for `P = (x₀, y₀)`, then
`y₀ ≠ 0` and `y₀ ^ 2 ∣ W.Δ`. -/
theorem sq_y_dvd_Δ_of_two_nsmul_mem_integralPoints
    (W : WeierstrassCurve ℤ) [W.IsCharNeTwoNF] [(W.baseChange ℚ).IsElliptic]
    {x₀ y₀ : ℤ} (hEq : W.toAffine.Equation x₀ y₀)
    (h2 : (2 : ℕ) • W.pointOfIntegralSolution x₀ y₀ hEq ∈ W.integralPoints) :
    y₀ ≠ 0 ∧ y₀ ^ 2 ∣ W.Δ := by
  rw [W.pointOfIntegralSolution_eq_some x₀ y₀ hEq,
    ← integralPointSet_rat_eq_integralPoints W] at h2
  exact sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet W
    (Affine.equation_iff_nonsingular.mp (W.equation_baseChange_iff_intCast.mpr hEq)) rfl rfl h2

private def witnessCuspidalCurve : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, 0⟩

private instance instIsCharNeTwoNFWitnessCuspidal : witnessCuspidalCurve.IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- Non-elliptic witness for
`PaperLib.WeierstrassCurve.sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet`: on the singular cuspidal
curve $y^2 = x^3$ over `ℤ` (`W.Δ = 0`), the nonsingular affine point $P = (4, 8)$ lies in
`integralPointSet W ℚ` with `(2 : ℕ) • P = (1, 1) ∈ integralPointSet W ℚ`, witnessing `8 ≠ 0` and
$8^2 \mid 0 = W.\Delta$ even when `W` is not elliptic. -/
theorem exists_singular_two_nsmul_mem_integralPointSet :
    ∃ (W : WeierstrassCurve ℤ) (_ : W.IsCharNeTwoNF)
      (x y : ℚ) (hns : (W.baseChange ℚ).toAffine.Nonsingular x y) (x₀ y₀ : ℤ),
      W.Δ = 0 ∧ (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y ∧
        Affine.Point.some x y hns ∈ integralPointSet W ℚ ∧
        (2 : ℕ) • Affine.Point.some x y hns ∈ integralPointSet W ℚ ∧
        y₀ ≠ 0 ∧ y₀ ^ 2 ∣ W.Δ := by
  have hns48 : (witnessCuspidalCurve.baseChange ℚ).toAffine.Nonsingular 4 8 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num [witnessCuspidalCurve, WeierstrassCurve.baseChange]
  have hns11 : (witnessCuspidalCurve.baseChange ℚ).toAffine.Nonsingular 1 1 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num [witnessCuspidalCurve, WeierstrassCurve.baseChange]
  have h2eq : (2 : ℕ) • Affine.Point.some 4 8 hns48 = Affine.Point.some 1 1 hns11 := by
    rw [two_nsmul]
    have hY48 : (8 : ℚ) ≠ (witnessCuspidalCurve.baseChange ℚ).toAffine.negY 4 8 := by
      norm_num [Affine.negY, witnessCuspidalCurve, WeierstrassCurve.baseChange]
    rw [Affine.Point.add_self_of_Y_ne hY48, Affine.Point.some.injEq]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
      Affine.slope_of_Y_ne rfl hY48]
    norm_num [witnessCuspidalCurve, WeierstrassCurve.baseChange]
  have hmem48 : Affine.Point.some 4 8 hns48 ∈ integralPointSet witnessCuspidalCurve ℚ :=
    (some_mem_integralPointSet_iff witnessCuspidalCurve hns48).mpr
      ⟨⟨4, by norm_num⟩, ⟨8, by norm_num⟩⟩
  have h2mem :
      (2 : ℕ) • Affine.Point.some 4 8 hns48 ∈ integralPointSet witnessCuspidalCurve ℚ := by
    rw [h2eq, some_mem_integralPointSet_iff witnessCuspidalCurve]
    exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  have hΔ : witnessCuspidalCurve.Δ = 0 := by
    norm_num [witnessCuspidalCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact ⟨witnessCuspidalCurve, inferInstance, 4, 8, hns48, 4, 8, hΔ, by norm_num, by norm_num,
    hmem48, h2mem,
    sq_y_dvd_Δ_of_two_nsmul_mem_integralPointSet witnessCuspidalCurve (x₀ := 4) (y₀ := 8) hns48
      (by norm_num) (by norm_num) h2mem⟩

private def witnessDoublingCurve : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, 1⟩

private instance instIsCharNeTwoNFWitnessDoubling : witnessDoublingCurve.IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

private instance instIsEllipticBaseChangeWitnessDoubling :
    (witnessDoublingCurve.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [witnessDoublingCurve, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Active witness for `PaperLib.WeierstrassCurve.sq_y_dvd_Δ_of_two_nsmul_mem_integralPoints`:
on the short Weierstrass curve $y^2 = x^3 + 1$ over `ℤ` (`Δ = -432`), the integral point
$P = (2, 3)$ (which is torsion of exact order `6`) satisfies `(2 : ℕ) • P = (0, 1) ∈
W.integralPoints`, with `3 ≠ 0` and $3^2 = 9 \mid -432 = W.\Delta$. -/
theorem exists_two_nsmul_pointOfIntegralSolution_mem_integralPoints :
    ∃ (W : WeierstrassCurve ℤ) (_ : W.IsCharNeTwoNF) (_ : (W.baseChange ℚ).IsElliptic)
      (x₀ y₀ : ℤ) (hEq : W.toAffine.Equation x₀ y₀),
      (2 : ℕ) • W.pointOfIntegralSolution x₀ y₀ hEq ∈ W.integralPoints ∧
        addOrderOf (W.pointOfIntegralSolution x₀ y₀ hEq) = 6 ∧
        y₀ ≠ 0 ∧ y₀ ^ 2 ∣ W.Δ := by
  have hEq23 : witnessDoublingCurve.toAffine.Equation 2 3 := by
    rw [Affine.equation_iff]
    norm_num [witnessDoublingCurve]
  have hEq01 : witnessDoublingCurve.toAffine.Equation 0 1 := by
    rw [Affine.equation_iff]
    norm_num [witnessDoublingCurve]
  have hEqm10 : witnessDoublingCurve.toAffine.Equation (-1) 0 := by
    rw [Affine.equation_iff]
    norm_num [witnessDoublingCurve]
  have h2eq :
      (2 : ℕ) • witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23 =
        witnessDoublingCurve.pointOfIntegralSolution 0 1 hEq01 := by
    rw [witnessDoublingCurve.pointOfIntegralSolution_eq_some 2 3 hEq23,
      witnessDoublingCurve.pointOfIntegralSolution_eq_some 0 1 hEq01, two_nsmul]
    have hY23 : ((3 : ℤ) : ℚ) ≠
        (witnessDoublingCurve.baseChange ℚ).toAffine.negY ((2 : ℤ) : ℚ) ((3 : ℤ) : ℚ) := by
      norm_num [Affine.negY, witnessDoublingCurve, WeierstrassCurve.baseChange]
    rw [Affine.Point.add_self_of_Y_ne hY23, Affine.Point.some.injEq]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
      Affine.slope_of_Y_ne rfl hY23]
    norm_num [witnessDoublingCurve, WeierstrassCurve.baseChange]
  have h2mem :
      (2 : ℕ) • witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23 ∈
        witnessDoublingCurve.integralPoints := by
    rw [h2eq]
    exact witnessDoublingCurve.pointOfIntegralSolution_mem 0 1 hEq01
  have h3eq :
      (3 : ℕ) • witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23 =
        witnessDoublingCurve.pointOfIntegralSolution (-1) 0 hEqm10 := by
    calc (3 : ℕ) • witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23
        = (2 : ℕ) • witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23 +
            witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
      _ = witnessDoublingCurve.pointOfIntegralSolution (-1) 0 hEqm10 := by
          rw [h2eq, witnessDoublingCurve.pointOfIntegralSolution_eq_some 0 1 hEq01,
            witnessDoublingCurve.pointOfIntegralSolution_eq_some 2 3 hEq23,
            witnessDoublingCurve.pointOfIntegralSolution_eq_some (-1) 0 hEqm10]
          have hX : ((0 : ℤ) : ℚ) ≠ ((2 : ℤ) : ℚ) := by norm_num
          rw [Affine.Point.add_of_X_ne hX, Affine.Point.some.injEq]
          simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
            Affine.slope_of_X_ne hX]
          norm_num [witnessDoublingCurve, WeierstrassCurve.baseChange]
  have hord : addOrderOf (witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23) = 6 := by
    set P := witnessDoublingCurve.pointOfIntegralSolution 2 3 hEq23
    have h6 : (6 : ℕ) • P = 0 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_nsmul', h3eq, two_nsmul,
        witnessDoublingCurve.pointOfIntegralSolution_eq_some (-1) 0 hEqm10]
      refine Affine.Point.add_self_of_Y_eq ?_
      norm_num [Affine.negY, witnessDoublingCurve, WeierstrassCurve.baseChange]
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul h6 fun p hp hdvd ↦ ?_
    have hp23 : p = 2 ∨ p = 3 := by
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have h2 := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
      · omega
      · exact absurd hp (by decide)
    rcases hp23 with rfl | rfl
    · rw [show 6 / 2 = 3 from rfl, h3eq,
        witnessDoublingCurve.pointOfIntegralSolution_eq_some (-1) 0 hEqm10]
      exact Affine.Point.some_ne_zero _
    · rw [show 6 / 3 = 2 from rfl, h2eq,
        witnessDoublingCurve.pointOfIntegralSolution_eq_some 0 1 hEq01]
      exact Affine.Point.some_ne_zero _
  exact ⟨witnessDoublingCurve, inferInstance, inferInstance, 2, 3, hEq23, h2mem, hord,
    sq_y_dvd_Δ_of_two_nsmul_mem_integralPoints witnessDoublingCurve hEq23 h2mem⟩

end ShortDoubling

end PaperLib.WeierstrassCurve

end
