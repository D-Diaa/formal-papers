module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Quadratically and Cubically Closed Fields and Quadratic Root Classifications

This module defines quadratically closed (`IsQuadClosedField`), cubically closed
(`IsCubicClosedField`), and quadratically-and-cubically closed (`IsQuadCubicClosedField`) fields,
establishes their degree-at-most-$3$ polynomial characterization, algebraic-closure instances,
infinitude, and non-vacuity/non-tautology witnesses, introduces evaluation maps, polynomial
constructors, discriminants, and root sets for degree-at-most-$2$, paired quadratic, and
degree-at-most-$3$ polynomials (`Polynomial.evalQuad`, `Polynomial.quadPoly`,
`Polynomial.quadRootSet`, `Polynomial.quadPairRootSet`, `Polynomial.evalCubic`,
`Polynomial.cubicPoly`, `Polynomial.cubicDisc`, `Polynomial.cubicRootSet`), proves the depressed
cubic syzygy, critical-point product identity, and root-set finiteness bounds, and classifies
quadratic root-set cardinalities across all characteristics.

## Main declarations

- `IsQuadClosedField`, `IsCubicClosedField`, `IsQuadCubicClosedField`,
  `isQuadCubicClosedField_iff_forall_natDegree_le_three`, `IsAlgClosed.isQuadCubicClosedField`,
  `IsQuadClosedField.infinite`
- `Polynomial.evalQuad`, `Polynomial.quadPoly`, `Polynomial.quadRootSet`,
  `Polynomial.quadPairRootSet`, `Polynomial.evalCubic`, `Polynomial.cubicPoly`,
  `Polynomial.cubicDisc`, `Polynomial.cubicRootSet`
- `Polynomial.depressed_cubic_syzygy`, `Polynomial.mul_evalCubic_critical_points`
- `Polynomial.quadRootSet_eq_empty_iff`, `Polynomial.encard_quadRootSet_eq_zero_iff`,
  `Polynomial.quadRootSet_infinite_iff_of_quadClosed`,
  `Polynomial.encard_quadRootSet_eq_top_iff_of_quadClosed`,
  `Polynomial.encard_quadRootSet_eq_one_iff_of_two_ne_zero`,
  `Polynomial.encard_quadRootSet_eq_two_iff_of_two_ne_zero`,
  `Polynomial.encard_quadRootSet_eq_one_iff_of_two_eq_zero`,
  `Polynomial.encard_quadRootSet_eq_two_iff_of_two_eq_zero`
-/

@[expose] public section

section QuadCubicClosedFields

/-- A field $F$ is quadratically closed if every quadratic polynomial $a y^2 + b y + c$ over $F$
with leading coefficient $a \neq 0$ admits a root in $F$. -/
def IsQuadClosedField (F : Type*) [Field F] : Prop :=
  ∀ a b c : F, a ≠ 0 → ∃ y : F, a * y ^ 2 + b * y + c = 0

/-- Definitional unfolding of `IsQuadClosedField`. -/
lemma isQuadClosedField_def (F : Type*) [Field F] :
    IsQuadClosedField F = ∀ a b c : F, a ≠ 0 → ∃ y : F, a * y ^ 2 + b * y + c = 0 := rfl

/-- Characterization of `IsQuadClosedField`: every degree-$2$ polynomial over $F$ has a root in
$F$. -/
@[simp, grind =] lemma isQuadClosedField_iff (F : Type*) [Field F] :
    IsQuadClosedField F ↔ ∀ a b c : F, a ≠ 0 → ∃ y : F, a * y ^ 2 + b * y + c = 0 := Iff.rfl

/-- A field $F$ is cubically closed if every cubic polynomial $a y^3 + b y^2 + c y + d$ over $F$
with leading coefficient $a \neq 0$ admits a root in $F$. -/
def IsCubicClosedField (F : Type*) [Field F] : Prop :=
  ∀ a b c d : F, a ≠ 0 → ∃ y : F, a * y ^ 3 + b * y ^ 2 + c * y + d = 0

/-- Definitional unfolding of `IsCubicClosedField`. -/
lemma isCubicClosedField_def (F : Type*) [Field F] :
    IsCubicClosedField F =
      ∀ a b c d : F, a ≠ 0 → ∃ y : F, a * y ^ 3 + b * y ^ 2 + c * y + d = 0 := rfl

/-- Characterization of `IsCubicClosedField`: every degree-$3$ polynomial over $F$ has a root in
$F$. -/
@[simp, grind =] lemma isCubicClosedField_iff (F : Type*) [Field F] :
    IsCubicClosedField F ↔
      ∀ a b c d : F, a ≠ 0 → ∃ y : F, a * y ^ 3 + b * y ^ 2 + c * y + d = 0 := Iff.rfl

/-- A field $F$ is quadratically and cubically closed if it satisfies both `IsQuadClosedField` and
`IsCubicClosedField`. -/
def IsQuadCubicClosedField (F : Type*) [Field F] : Prop :=
  IsQuadClosedField F ∧ IsCubicClosedField F

/-- Definitional unfolding of `IsQuadCubicClosedField`. -/
lemma isQuadCubicClosedField_def (F : Type*) [Field F] :
    IsQuadCubicClosedField F = (IsQuadClosedField F ∧ IsCubicClosedField F) := rfl

/-- Characterization of `IsQuadCubicClosedField` as the conjunction of `IsQuadClosedField` and
`IsCubicClosedField`. -/
@[simp, grind =] lemma isQuadCubicClosedField_iff (F : Type*) [Field F] :
    IsQuadCubicClosedField F ↔ IsQuadClosedField F ∧ IsCubicClosedField F := Iff.rfl

/-- Every `IsQuadCubicClosedField` satisfies `IsQuadClosedField`. -/
lemma IsQuadCubicClosedField.isQuadClosedField {F : Type*} [Field F]
    (h : IsQuadCubicClosedField F) : IsQuadClosedField F := h.1

/-- Every `IsQuadCubicClosedField` satisfies `IsCubicClosedField`. -/
lemma IsQuadCubicClosedField.isCubicClosedField {F : Type*} [Field F]
    (h : IsQuadCubicClosedField F) : IsCubicClosedField F := h.2

/-- Every element $d$ of a quadratically closed field $F$ admits a square root $s^2 = d$ in $F$. -/
lemma IsQuadClosedField.exists_sq_eq {F : Type*} [Field F] (h : IsQuadClosedField F) (d : F) :
    ∃ s : F, s ^ 2 = d := by
  obtain ⟨s, hs⟩ := h 1 0 (-d) one_ne_zero; exact ⟨s, by linear_combination hs⟩

/-- Every Artin--Schreier equation $s^2 + s = d$ over a quadratically closed field $F$ admits a
solution in $F$. -/
lemma IsQuadClosedField.exists_sq_add_self_eq {F : Type*} [Field F]
    (h : IsQuadClosedField F) (d : F) : ∃ s : F, s ^ 2 + s = d := by
  obtain ⟨s, hs⟩ := h 1 1 (-d) one_ne_zero; exact ⟨s, by linear_combination hs⟩

/-- Every element $d$ of a cubically closed field $F$ admits a cube root $r^3 = d$ in $F$. -/
lemma IsCubicClosedField.exists_cube_eq {F : Type*} [Field F] (h : IsCubicClosedField F) (d : F) :
    ∃ r : F, r ^ 3 = d := by
  obtain ⟨r, hr⟩ := h 1 0 0 (-d) one_ne_zero; exact ⟨r, by linear_combination hr⟩

/-- Every algebraically closed field $F$ satisfies `IsQuadClosedField`. -/
theorem IsAlgClosed.isQuadClosedField (F : Type*) [Field F] [IsAlgClosed F] :
    IsQuadClosedField F := fun a b c ha ↦ by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (by rw [Polynomial.degree_quadratic ha]; decide)
  exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩

/-- Every algebraically closed field $F$ satisfies `IsCubicClosedField`. -/
theorem IsAlgClosed.isCubicClosedField (F : Type*) [Field F] [IsAlgClosed F] :
    IsCubicClosedField F := fun a b c d ha ↦ by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d)
    (by rw [Polynomial.degree_cubic ha]; decide)
  exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩

/-- Every algebraically closed field $F$ satisfies `IsQuadCubicClosedField`. -/
theorem IsAlgClosed.isQuadCubicClosedField (F : Type*) [Field F] [IsAlgClosed F] :
    IsQuadCubicClosedField F := ⟨IsAlgClosed.isQuadClosedField F, IsAlgClosed.isCubicClosedField F⟩

/-- Every quadratically closed field $F$ is infinite. -/
theorem IsQuadClosedField.infinite {F : Type*} [Field F] (h : IsQuadClosedField F) :
    Infinite F := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  by_cases h2 : (2 : F) = 0
  · have hinj : Function.Injective (fun x : F ↦ x ^ 2 + x) :=
      Finite.injective_iff_surjective.mpr h.exists_sq_add_self_eq
    exact zero_ne_one (hinj (by dsimp only; linear_combination -h2))
  · have hinj : Function.Injective (fun x : F ↦ x ^ 2) :=
      Finite.injective_iff_surjective.mpr h.exists_sq_eq
    have heq : (1 : F) = -1 := hinj (by simp)
    exact h2 (by linear_combination heq)

/-- Every quadratically and cubically closed field $F$ is infinite. -/
theorem IsQuadCubicClosedField.infinite {F : Type*} [Field F] (h : IsQuadCubicClosedField F) :
    Infinite F := h.isQuadClosedField.infinite

/-- Transport of `IsQuadClosedField` along a ring isomorphism of fields. -/
lemma IsQuadClosedField.of_ringEquiv {F K : Type*} [Field F] [Field K] (e : F ≃+* K)
    (h : IsQuadClosedField F) : IsQuadClosedField K := fun a b c ha ↦ by
  obtain ⟨y, hy⟩ := h (e.symm a) (e.symm b) (e.symm c)
    (fun h0 ↦ ha (by simpa using congrArg e h0))
  exact ⟨e y, by simpa [map_add, map_mul, map_pow] using congrArg e hy⟩

/-- Invariance of `IsQuadClosedField` under ring isomorphisms of fields. -/
lemma isQuadClosedField_congr {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    IsQuadClosedField F ↔ IsQuadClosedField K :=
  ⟨IsQuadClosedField.of_ringEquiv e, IsQuadClosedField.of_ringEquiv e.symm⟩

/-- Transport of `IsCubicClosedField` along a ring isomorphism of fields. -/
lemma IsCubicClosedField.of_ringEquiv {F K : Type*} [Field F] [Field K] (e : F ≃+* K)
    (h : IsCubicClosedField F) : IsCubicClosedField K := fun a b c d ha ↦ by
  obtain ⟨y, hy⟩ := h (e.symm a) (e.symm b) (e.symm c) (e.symm d)
    (fun h0 ↦ ha (by simpa using congrArg e h0))
  exact ⟨e y, by simpa [map_add, map_mul, map_pow] using congrArg e hy⟩

/-- Invariance of `IsCubicClosedField` under ring isomorphisms of fields. -/
lemma isCubicClosedField_congr {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    IsCubicClosedField F ↔ IsCubicClosedField K :=
  ⟨IsCubicClosedField.of_ringEquiv e, IsCubicClosedField.of_ringEquiv e.symm⟩

/-- Invariance of `IsQuadCubicClosedField` under ring isomorphisms of fields. -/
lemma isQuadCubicClosedField_congr {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    IsQuadCubicClosedField F ↔ IsQuadCubicClosedField K := by
  rw [isQuadCubicClosedField_iff, isQuadCubicClosedField_iff,
    isQuadClosedField_congr e, isCubicClosedField_congr e]

/-- The algebraic closure of $\mathbb{Q}$ satisfies `IsQuadCubicClosedField`. -/
theorem isQuadCubicClosedField_algebraicClosure_rat :
    IsQuadCubicClosedField (AlgebraicClosure ℚ) :=
  IsAlgClosed.isQuadCubicClosedField (AlgebraicClosure ℚ)

/-- Non-vacuity witness: there exists a field satisfying `IsQuadClosedField`. -/
theorem exists_isQuadClosedField : ∃ (F : Type) (_ : Field F), IsQuadClosedField F :=
  ⟨AlgebraicClosure ℚ, inferInstance, IsAlgClosed.isQuadClosedField (AlgebraicClosure ℚ)⟩

/-- Non-vacuity witness: there exists a field satisfying `IsCubicClosedField`. -/
theorem exists_isCubicClosedField : ∃ (F : Type) (_ : Field F), IsCubicClosedField F :=
  ⟨AlgebraicClosure ℚ, inferInstance, IsAlgClosed.isCubicClosedField (AlgebraicClosure ℚ)⟩

/-- Non-vacuity witness: there exists a field satisfying `IsQuadCubicClosedField`. -/
theorem exists_isQuadCubicClosedField : ∃ (F : Type) (_ : Field F), IsQuadCubicClosedField F :=
  ⟨AlgebraicClosure ℚ, inferInstance, isQuadCubicClosedField_algebraicClosure_rat⟩

/-- The finite field $\mathbb{F}_2$ does not satisfy `IsQuadClosedField`. -/
theorem not_isQuadClosedField_zmod_two : ¬ IsQuadClosedField (ZMod 2) :=
  fun h ↦ @not_finite (ZMod 2) h.infinite inferInstance

/-- The field $\mathbb{Q}$ does not satisfy `IsQuadClosedField`. -/
theorem not_isQuadClosedField_rat : ¬ IsQuadClosedField ℚ := by
  intro h; obtain ⟨y, hy⟩ := h 1 0 1 one_ne_zero; linarith [sq_nonneg y]

/-- The finite field $\mathbb{F}_2$ does not satisfy `IsCubicClosedField`. -/
theorem not_isCubicClosedField_zmod_two : ¬ IsCubicClosedField (ZMod 2) := by
  intro h
  have hno : ∀ y : ZMod 2, (1 : ZMod 2) * y ^ 3 + 0 * y ^ 2 + 1 * y + 1 ≠ 0 := by decide
  obtain ⟨y, hy⟩ := h 1 0 1 1 one_ne_zero; exact hno y hy

/-- The finite field $\mathbb{F}_2$ does not satisfy `IsQuadCubicClosedField`. -/
theorem not_isQuadCubicClosedField_zmod_two : ¬ IsQuadCubicClosedField (ZMod 2) :=
  fun h ↦ not_isQuadClosedField_zmod_two h.isQuadClosedField

/-- The field $\mathbb{Q}$ does not satisfy `IsQuadCubicClosedField`. -/
theorem not_isQuadCubicClosedField_rat : ¬ IsQuadCubicClosedField ℚ :=
  fun h ↦ not_isQuadClosedField_rat h.isQuadClosedField

/-- Non-tautology witness: there exists a field failing `IsQuadClosedField`. -/
theorem exists_not_isQuadClosedField : ∃ (F : Type) (_ : Field F), ¬ IsQuadClosedField F :=
  ⟨ℚ, inferInstance, not_isQuadClosedField_rat⟩

/-- Non-tautology witness: there exists a field failing `IsCubicClosedField`. -/
theorem exists_not_isCubicClosedField : ∃ (F : Type) (_ : Field F), ¬ IsCubicClosedField F :=
  ⟨ZMod 2, inferInstance, not_isCubicClosedField_zmod_two⟩

/-- Non-tautology witness: there exists a field failing `IsQuadCubicClosedField`. -/
theorem exists_not_isQuadCubicClosedField :
    ∃ (F : Type) (_ : Field F), ¬ IsQuadCubicClosedField F :=
  ⟨ℚ, inferInstance, not_isQuadCubicClosedField_rat⟩

end QuadCubicClosedFields

namespace Polynomial

section LowDegreePolynomialsAndRootSets

variable {R : Type*} [CommRing R]

/-- Pointwise evaluation $a y^2 + b y + c$ of a degree-at-most-$2$ polynomial over $R$. -/
def evalQuad (a b c y : R) : R := a * y ^ 2 + b * y + c

/-- Definitional unfolding of `Polynomial.evalQuad` as `a * y ^ 2 + b * y + c`. -/
@[simp, grind =]
lemma evalQuad_apply (a b c y : R) : evalQuad a b c y = a * y ^ 2 + b * y + c := rfl

/-- The degree-at-most-$2$ polynomial $a X^2 + b X + c \in R[X]$ over a commutative ring $R$. -/
noncomputable def quadPoly (a b c : R) : R[X] := C a * X ^ 2 + C b * X + C c

/-- Definitional unfolding of `Polynomial.quadPoly` as `C a * X ^ 2 + C b * X + C c`. -/
lemma quadPoly_def (a b c : R) : quadPoly a b c = C a * X ^ 2 + C b * X + C c := rfl

/-- Evaluation of `Polynomial.quadPoly` agrees with `Polynomial.evalQuad`. -/
@[simp, grind =]
lemma eval_quadPoly (a b c y : R) : (quadPoly a b c).eval y = evalQuad a b c y := by simp [quadPoly]

/-- Degree-$2$ coefficient of `Polynomial.quadPoly`. -/
@[simp, grind =]
lemma coeff_quadPoly_two (a b c : R) : (quadPoly a b c).coeff 2 = a := by simp [quadPoly]

/-- Degree-$1$ coefficient of `Polynomial.quadPoly`. -/
@[simp, grind =]
lemma coeff_quadPoly_one (a b c : R) : (quadPoly a b c).coeff 1 = b := by simp [quadPoly]

/-- Constant coefficient of `Polynomial.quadPoly`. -/
@[simp, grind =]
lemma coeff_quadPoly_zero (a b c : R) : (quadPoly a b c).coeff 0 = c := by simp [quadPoly]

/-- Coefficients of `Polynomial.quadPoly` vanish above degree $2$. -/
lemma coeff_quadPoly_of_gt (a b c : R) {n : ℕ} (hn : 2 < n) : (quadPoly a b c).coeff n = 0 := by
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; grind

/-- Equality of `Polynomial.quadPoly` expressions via coefficients. -/
lemma quadPoly_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    quadPoly a₁ b₁ c₁ = quadPoly a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (·.coeff 2) h, by simpa using congrArg (·.coeff 1) h,
    by simpa using congrArg (·.coeff 0) h⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- `Polynomial.quadPoly` vanishes iff all three coefficients vanish. -/
@[simp] lemma quadPoly_eq_zero_iff (a b c : R) :
    quadPoly a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  simpa [show quadPoly (0 : R) 0 0 = 0 by simp [quadPoly]] using quadPoly_eq_iff a b c 0 0 0

/-- Natural degree bound $\deg Q_{a,b,c} \le 2$ for `Polynomial.quadPoly`. -/
lemma natDegree_quadPoly_le (a b c : R) : (quadPoly a b c).natDegree ≤ 2 := natDegree_quadratic_le

/-- Exact natural degree $2$ of `Polynomial.quadPoly` when $a \neq 0$. -/
lemma natDegree_quadPoly_of_ne_zero {a : R} (ha : a ≠ 0) (b c : R) :
    (quadPoly a b c).natDegree = 2 := natDegree_quadratic ha

/-- Formal derivative of `Polynomial.quadPoly`. -/
@[simp, grind =] lemma derivative_quadPoly (a b c : R) :
    derivative (quadPoly a b c) = C (2 * a) * X + C b := by
  rw [quadPoly_def]; simp [map_ofNat]; ring

/-- Coefficientwise ring-homomorphism pushforward of `Polynomial.quadPoly`. -/
@[simp, grind =] lemma map_quadPoly {S : Type*} [CommRing S] (f : R →+* S) (a b c : R) :
    (quadPoly a b c).map f = quadPoly (f a) (f b) (f c) := by simp [quadPoly]

/-- The root set $\{y \in R \mid a y^2 + b y + c = 0\}$ of a degree-at-most-$2$ polynomial. -/
def quadRootSet (a b c : R) : Set R := {y : R | evalQuad a b c y = 0}

/-- Definitional unfolding of `Polynomial.quadRootSet`. -/
lemma quadRootSet_def (a b c : R) : quadRootSet a b c = {y : R | evalQuad a b c y = 0} := rfl

/-- Membership characterization for `Polynomial.quadRootSet`:
`y ∈ quadRootSet a b c ↔ a * y ^ 2 + b * y + c = 0`. -/
@[simp, grind =] lemma mem_quadRootSet_iff {a b c y : R} :
    y ∈ quadRootSet a b c ↔ a * y ^ 2 + b * y + c = 0 := Iff.rfl

/-- Root set of the zero quadratic $(0, 0, 0)$ is `Set.univ`. -/
lemma quadRootSet_zero : quadRootSet (0 : R) 0 0 = Set.univ := by ext y; simp

/-- The common root set $\{y \in R \mid a_1 y^2 + b_1 y + c_1 = 0 \text{ and } a_2 y^2 + b_2 y + c_2
= 0\}$ of a pair of degree-at-most-$2$ polynomials over $R$. -/
def quadPairRootSet (a₁ b₁ c₁ a₂ b₂ c₂ : R) : Set R :=
  {y : R | evalQuad a₁ b₁ c₁ y = 0 ∧ evalQuad a₂ b₂ c₂ y = 0}

/-- Definitional unfolding of `Polynomial.quadPairRootSet`. -/
lemma quadPairRootSet_def (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ =
      {y : R | evalQuad a₁ b₁ c₁ y = 0 ∧ evalQuad a₂ b₂ c₂ y = 0} := rfl

/-- Membership characterization for `Polynomial.quadPairRootSet`:
`y ∈ quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂` iff `y` is a common root of both quadratics. -/
@[simp, grind =] lemma mem_quadPairRootSet_iff {a₁ b₁ c₁ a₂ b₂ c₂ y : R} :
    y ∈ quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ ↔
      a₁ * y ^ 2 + b₁ * y + c₁ = 0 ∧ a₂ * y ^ 2 + b₂ * y + c₂ = 0 := Iff.rfl

/-- `Polynomial.quadPairRootSet` equals the intersection of the two `Polynomial.quadRootSet`s. -/
lemma quadPairRootSet_eq_inter (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ = quadRootSet a₁ b₁ c₁ ∩ quadRootSet a₂ b₂ c₂ := rfl

/-- Symmetry of `Polynomial.quadPairRootSet` under swapping the two quadratics. -/
lemma quadPairRootSet_comm (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ = quadPairRootSet a₂ b₂ c₂ a₁ b₁ c₁ := by
  ext y; simp [and_comm]

/-- Pointwise evaluation $a y^3 + b y^2 + c y + d$ of a degree-at-most-$3$ polynomial over $R$. -/
def evalCubic (a b c d y : R) : R := a * y ^ 3 + b * y ^ 2 + c * y + d

/-- Definitional unfolding of `Polynomial.evalCubic` as `a * y ^ 3 + b * y ^ 2 + c * y + d`. -/
@[simp, grind =] lemma evalCubic_apply (a b c d y : R) :
    evalCubic a b c d y = a * y ^ 3 + b * y ^ 2 + c * y + d := rfl

/-- The degree-at-most-$3$ polynomial $a X^3 + b X^2 + c X + d \in R[X]$ over $R$. -/
noncomputable def cubicPoly (a b c d : R) : R[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d

/-- Definitional unfolding of `Polynomial.cubicPoly` as
`C a * X ^ 3 + C b * X ^ 2 + C c * X + C d`. -/
lemma cubicPoly_def (a b c d : R) :
    cubicPoly a b c d = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d := rfl

/-- Agreement between `Polynomial.cubicPoly` and `Cubic.toPoly`. -/
lemma cubicPoly_eq_toPoly (a b c d : R) : cubicPoly a b c d = (Cubic.mk a b c d).toPoly := rfl

/-- Evaluation of `Polynomial.cubicPoly` agrees with `Polynomial.evalCubic`. -/
@[simp, grind =]
lemma eval_cubicPoly (a b c d y : R) : (cubicPoly a b c d).eval y = evalCubic a b c d y := by
  simp [cubicPoly]

/-- Degree-$3$ coefficient of `Polynomial.cubicPoly`. -/
@[simp, grind =] lemma coeff_cubicPoly_three (a b c d : R) : (cubicPoly a b c d).coeff 3 = a :=
  Cubic.coeff_eq_a (P := ⟨a, b, c, d⟩)

/-- Degree-$2$ coefficient of `Polynomial.cubicPoly`. -/
@[simp, grind =] lemma coeff_cubicPoly_two (a b c d : R) : (cubicPoly a b c d).coeff 2 = b :=
  Cubic.coeff_eq_b (P := ⟨a, b, c, d⟩)

/-- Degree-$1$ coefficient of `Polynomial.cubicPoly`. -/
@[simp, grind =] lemma coeff_cubicPoly_one (a b c d : R) : (cubicPoly a b c d).coeff 1 = c :=
  Cubic.coeff_eq_c (P := ⟨a, b, c, d⟩)

/-- Constant coefficient of `Polynomial.cubicPoly`. -/
@[simp, grind =] lemma coeff_cubicPoly_zero (a b c d : R) : (cubicPoly a b c d).coeff 0 = d :=
  Cubic.coeff_eq_d (P := ⟨a, b, c, d⟩)

/-- Coefficients of `Polynomial.cubicPoly` vanish above degree $3$. -/
lemma coeff_cubicPoly_of_gt (a b c d : R) {n : ℕ} (hn : 3 < n) :
    (cubicPoly a b c d).coeff n = 0 := Cubic.coeff_eq_zero (P := ⟨a, b, c, d⟩) hn

/-- `Polynomial.cubicPoly` vanishes iff all four coefficients vanish. -/
@[simp] lemma cubicPoly_eq_zero_iff (a b c d : R) :
    cubicPoly a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [cubicPoly_eq_toPoly, Cubic.toPoly_eq_zero_iff]
  exact ⟨fun h ↦ ⟨congrArg Cubic.a h, congrArg Cubic.b h, congrArg Cubic.c h, congrArg Cubic.d h⟩,
    fun ⟨ha, hb, hc, hd⟩ ↦ Cubic.ext ha hb hc hd⟩

/-- Natural degree bound $\deg P_{a,b,c,d} \le 3$ for `Polynomial.cubicPoly`. -/
lemma natDegree_cubicPoly_le (a b c d : R) : (cubicPoly a b c d).natDegree ≤ 3 := natDegree_cubic_le

/-- Exact natural degree $3$ of `Polynomial.cubicPoly` when $a \neq 0$. -/
lemma natDegree_cubicPoly_of_ne_zero {a : R} (ha : a ≠ 0) (b c d : R) :
    (cubicPoly a b c d).natDegree = 3 := natDegree_cubic ha

/-- Equality of `Polynomial.cubicPoly` expressions via coefficients. -/
lemma cubicPoly_eq_iff (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    cubicPoly a₁ b₁ c₁ d₁ = cubicPoly a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (·.coeff 3) h, by simpa using congrArg (·.coeff 2) h,
    by simpa using congrArg (·.coeff 1) h, by simpa using congrArg (·.coeff 0) h⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

/-- Formal derivative of `Polynomial.cubicPoly` as `Polynomial.quadPoly`. -/
@[simp, grind =] lemma derivative_cubicPoly (a b c d : R) :
    derivative (cubicPoly a b c d) = quadPoly (3 * a) (2 * b) c := by
  rw [cubicPoly_def, quadPoly_def]; simp [map_ofNat]; ring

/-- Coefficientwise ring-homomorphism pushforward of `Polynomial.cubicPoly`. -/
@[simp, grind =] lemma map_cubicPoly {S : Type*} [CommRing S] (f : R →+* S) (a b c d : R) :
    (cubicPoly a b c d).map f = cubicPoly (f a) (f b) (f c) (f d) := by simp [cubicPoly]

/-- The classical homogeneous degree-$4$ discriminant $\Delta_3(a, b, c, d) = b^2 c^2 - 4 a c^3 - 4
b^3 d - 27 a^2 d^2 + 18 a b c d$ of $a y^3 + b y^2 + c y + d$ over $R$. -/
def cubicDisc (a b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- Definitional unfolding of `Polynomial.cubicDisc`. -/
lemma cubicDisc_def (a b c d : R) :
    cubicDisc a b c d =
      b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d := rfl

/-- Agreement between `Polynomial.cubicDisc` and `Cubic.discr`. -/
lemma cubicDisc_eq_discr (a b c d : R) : cubicDisc a b c d = (Cubic.mk a b c d).discr := rfl

/-- Functoriality of `Polynomial.cubicDisc` under ring homomorphisms. -/
@[simp, grind =] lemma map_cubicDisc {S : Type*} [CommRing S] (f : R →+* S) (a b c d : R) :
    f (cubicDisc a b c d) = cubicDisc (f a) (f b) (f c) (f d) := by
  rw [cubicDisc_def, cubicDisc_def]; simp [map_ofNat]

/-- Vandermonde root-difference formula for `Polynomial.cubicDisc` on a split degree-at-most-$3$
polynomial $a (X - r_1)(X - r_2)(X - r_3)$. -/
lemma cubicDisc_C_mul_prod_X_sub_C (a r₁ r₂ r₃ : R) :
    cubicDisc a (-a * (r₁ + r₂ + r₃)) (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃))
        (-a * (r₁ * r₂ * r₃)) =
      (a ^ 2 * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by rw [cubicDisc_def]; ring

/-- The root set $\{y \in R \mid a y^3 + b y^2 + c y + d = 0\}$ of a degree-at-most-$3$ polynomial
over $R$. -/
def cubicRootSet (a b c d : R) : Set R := {y : R | evalCubic a b c d y = 0}

/-- Definitional unfolding of `Polynomial.cubicRootSet`. -/
lemma cubicRootSet_def (a b c d : R) :
    cubicRootSet a b c d = {y : R | evalCubic a b c d y = 0} := rfl

/-- Membership characterization for `Polynomial.cubicRootSet`:
`y ∈ cubicRootSet a b c d ↔ a * y ^ 3 + b * y ^ 2 + c * y + d = 0`. -/
@[simp, grind =] lemma mem_cubicRootSet_iff {a b c d y : R} :
    y ∈ cubicRootSet a b c d ↔ a * y ^ 3 + b * y ^ 2 + c * y + d = 0 := Iff.rfl

/-- Reduction of `Polynomial.cubicRootSet` at $a = 0$ to `Polynomial.quadRootSet`. -/
lemma cubicRootSet_zero_left (b c d : R) : cubicRootSet 0 b c d = quadRootSet b c d := by
  ext y; simp

/-- Root set of the zero cubic $(0, 0, 0, 0)$ is `Set.univ`. -/
lemma cubicRootSet_zero : cubicRootSet (0 : R) 0 0 0 = Set.univ := by ext y; simp

end LowDegreePolynomialsAndRootSets

end Polynomial

/-- `IsQuadCubicClosedField` holds on a field $F$ if and only if every nonconstant polynomial $p \in
F[X]$ of natural degree at most $3$ ($1 \le \deg p \le 3$) admits a root in $F$. -/
theorem isQuadCubicClosedField_iff_forall_natDegree_le_three (F : Type*) [Field F] :
    IsQuadCubicClosedField F ↔
      ∀ p : Polynomial F, 1 ≤ p.natDegree → p.natDegree ≤ 3 → ∃ y : F, p.IsRoot y := by
  refine ⟨fun h p h1 h3 ↦ ?_, fun hp ↦ ⟨fun a b c ha ↦ ?_, fun a b c d ha ↦ ?_⟩⟩
  · have hp_eq : p = Polynomial.cubicPoly (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
      ext (_ | _ | _ | _ | n) <;> try simp
      rw [Polynomial.coeff_cubicPoly_of_gt _ _ _ _ (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have heval (y : F) : p.IsRoot y ↔
        Polynomial.evalCubic (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) y = 0 := by
      rw [Polynomial.IsRoot.def, congrArg (fun q ↦ q.eval y) hp_eq, Polynomial.eval_cubicPoly]
    have hp0 : p ≠ 0 := by rintro rfl; simp at h1
    have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    simp_rw [heval, Polynomial.evalCubic_apply]
    interval_cases hdeg : p.natDegree
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 3),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2)]
      exact ⟨-p.coeff 0 / p.coeff 1, by field_simp [hlead]; ring⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 3)]
      obtain ⟨y, hy⟩ := h.isQuadClosedField (p.coeff 2) (p.coeff 1) (p.coeff 0) hlead
      exact ⟨y, by linear_combination hy⟩
    · exact h.isCubicClosedField (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) hlead
  · have hdeg := Polynomial.natDegree_quadPoly_of_ne_zero ha b c
    obtain ⟨y, hy⟩ := hp (Polynomial.quadPoly a b c) (by omega) (by omega)
    exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩
  · have hdeg := Polynomial.natDegree_cubicPoly_of_ne_zero ha b c d
    obtain ⟨y, hy⟩ := hp (Polynomial.cubicPoly a b c d) (by omega) (by omega)
    exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩

namespace Polynomial

section DepressedCubicSyzygiesAndFiniteness

private lemma mul_scaled_evalCubic_critical_points {R : Type*} [CommRing R]
    {a b c d s : R} (hs : s ^ 2 = b ^ 2 - 3 * a * c) :
    (a * (-b + s) ^ 3 + 3 * a * b * (-b + s) ^ 2 + 9 * a ^ 2 * c * (-b + s) + 27 * a ^ 3 * d) *
      (a * (-b - s) ^ 3 + 3 * a * b * (-b - s) ^ 2 + 9 * a ^ 2 * c * (-b - s) + 27 * a ^ 3 * d) =
      -27 * a ^ 4 * cubicDisc a b c d := by
  have h1 :
      (a * (-b + s) ^ 3 + 3 * a * b * (-b + s) ^ 2 + 9 * a ^ 2 * c * (-b + s) + 27 * a ^ 3 * d) *
        (a * (-b - s) ^ 3 + 3 * a * b * (-b - s) ^ 2 + 9 * a ^ 2 * c * (-b - s) +
          27 * a ^ 3 * d) =
      (2 * a * b ^ 3 - 9 * a ^ 2 * b * c + 27 * a ^ 3 * d +
        a * s * (s ^ 2 - 3 * b ^ 2 + 9 * a * c)) *
      (2 * a * b ^ 3 - 9 * a ^ 2 * b * c + 27 * a ^ 3 * d -
        a * s * (s ^ 2 - 3 * b ^ 2 + 9 * a * c)) := by ring
  have h2 : s ^ 2 - 3 * b ^ 2 + 9 * a * c = -2 * (b ^ 2 - 3 * a * c) := by linear_combination hs
  rw [h1, h2, show (2 * a * b ^ 3 - 9 * a ^ 2 * b * c + 27 * a ^ 3 * d +
        a * s * (-2 * (b ^ 2 - 3 * a * c))) *
      (2 * a * b ^ 3 - 9 * a ^ 2 * b * c + 27 * a ^ 3 * d -
        a * s * (-2 * (b ^ 2 - 3 * a * c))) =
      (2 * a * b ^ 3 - 9 * a ^ 2 * b * c + 27 * a ^ 3 * d) ^ 2 -
        4 * a ^ 2 * s ^ 2 * (b ^ 2 - 3 * a * c) ^ 2 by ring, hs, cubicDisc_def]
  ring

/-- Over any field $F$ with $3 \neq 0$, the depressed cubic expression $-27 \bigl(a^2 d - \frac{a b
c}{3} + \frac{2 b^3}{27}\bigr)^2 - 4 \bigl(a c - \frac{b^2}{3}\bigr)^3$ equals $a^2 \Delta_3(a, b,
c, d)$. -/
theorem depressed_cubic_syzygy {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (a b c d : F) :
    -27 * (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27) ^ 2 -
        4 * (a * c - b ^ 2 / 3) ^ 3 =
      a ^ 2 * cubicDisc a b c d := by
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  rw [cubicDisc_def]; field_simp [h3, h27]; ring

/-- Over any field $F$ with $3 \neq 0$ and $a \neq 0$, if $s \in F$ satisfies $s^2 = b^2 - 3 a c$,
then $27 a^2 p((-b + s)/(3 a)) p((-b - s)/(3 a)) = -\Delta_3(a, b, c, d)$. -/
theorem mul_evalCubic_critical_points {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {a b c d s : F} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 3 * a * c) :
    27 * a ^ 2 *
        (evalCubic a b c d ((-b + s) / (3 * a)) * evalCubic a b c d ((-b - s) / (3 * a))) =
      -cubicDisc a b c d := by
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  have hscale (t : F) : 27 * a ^ 3 * evalCubic a b c d (t / (3 * a)) =
      a * t ^ 3 + 3 * a * b * t ^ 2 + 9 * a ^ 2 * c * t + 27 * a ^ 3 * d := by
    rw [evalCubic_apply]; field_simp [h3a]; ring
  have hprod := mul_scaled_evalCubic_critical_points (d := d) hs
  rw [← hscale (-b + s), ← hscale (-b - s)] at hprod
  have hcanc : (27 : F) * a ^ 4 ≠ 0 := by
    rw [show (27 : F) = 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h3) (pow_ne_zero 4 ha)
  apply mul_left_cancel₀ hcanc
  linear_combination hprod

private lemma finite_and_ncard_eq_iff_encard_eq {α : Type*} (s : Set α) (k : ℕ) :
    s.Finite ∧ s.ncard = k ↔ s.encard = k := by
  refine ⟨fun ⟨hfin, hk⟩ ↦ by rw [← hfin.cast_ncard_eq, hk], fun h ↦ ?_⟩
  have hfin : s.Finite := Set.finite_of_encard_eq_coe h
  exact ⟨hfin, by rw [← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, h]⟩

/-- Equivalence between finiteness with `Set.ncard = k` and `Set.encard = k` for
`Polynomial.cubicRootSet`. -/
lemma finite_and_ncard_cubicRootSet_eq_iff {R : Type*} [CommRing R] (a b c d : R) (k : ℕ) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = k ↔
      (cubicRootSet a b c d).encard = k :=
  finite_and_ncard_eq_iff_encard_eq (cubicRootSet a b c d) k

/-- Equivalence between finiteness with `Set.ncard = k` and `Set.encard = k` for
`Polynomial.quadPairRootSet`. -/
lemma finite_and_ncard_quadPairRootSet_eq_iff {R : Type*} [CommRing R]
    (a₁ b₁ c₁ a₂ b₂ c₂ : R) (k : ℕ) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = k ↔
      (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = k :=
  finite_and_ncard_eq_iff_encard_eq (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂) k

private lemma encard_setOf_eval_eq_zero_le {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    {y : F | p.eval y = 0}.encard ≤ p.natDegree := by
  classical
  rw [show {y : F | p.eval y = 0} = (p.roots.toFinset : Set F) by
      ext y; simp [mem_roots hp, IsRoot], Set.encard_coe_eq_coe_finsetCard]
  exact mod_cast (Multiset.toFinset_card_le _).trans (card_roots' p)

/-- Extended cardinality bound $\le 2$ on `Polynomial.quadRootSet` when $(a, b, c) \neq 0$. -/
lemma encard_quadRootSet_le_two_of_not_all_zero {F : Type*} [Field F] {a b c : F}
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : (quadRootSet a b c).encard ≤ 2 := by
  have hp : quadPoly a b c ≠ 0 := by rwa [ne_eq, quadPoly_eq_zero_iff]
  simp only [quadRootSet_def, ← eval_quadPoly]
  exact (encard_setOf_eval_eq_zero_le hp).trans (Nat.cast_le.mpr (natDegree_quadPoly_le a b c))

/-- Finiteness of `Polynomial.quadRootSet` when $(a, b, c) \neq 0$. -/
lemma quadRootSet_finite_of_not_all_zero {F : Type*} [Field F] {a b c : F}
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : (quadRootSet a b c).Finite :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (encard_quadRootSet_le_two_of_not_all_zero h)).1

/-- Finite cardinality bound $\le 2$ on `Polynomial.quadRootSet` when $(a, b, c) \neq 0$. -/
lemma ncard_quadRootSet_le_two_of_not_all_zero {F : Type*} [Field F] {a b c : F}
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : (quadRootSet a b c).ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (encard_quadRootSet_le_two_of_not_all_zero h)).2

/-- Characterization of finiteness of `Polynomial.quadRootSet` over an infinite field. -/
lemma quadRootSet_finite_iff {F : Type*} [Field F] [Infinite F] (a b c : F) :
    (quadRootSet a b c).Finite ↔ ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
  refine ⟨fun hfin h0 ↦ ?_, quadRootSet_finite_of_not_all_zero⟩
  rcases h0 with ⟨rfl, rfl, rfl⟩; rw [quadRootSet_zero] at hfin; exact Set.infinite_univ hfin

/-- Characterization of infinitude of `Polynomial.quadRootSet` over an infinite field. -/
lemma quadRootSet_infinite_iff {F : Type*} [Field F] [Infinite F] (a b c : F) :
    (quadRootSet a b c).Infinite ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Set.Infinite, quadRootSet_finite_iff, not_not]

/-- Characterization of $\mathrm{encard} = \top$ for `Polynomial.quadRootSet` over an infinite
field. -/
lemma encard_quadRootSet_eq_top_iff {F : Type*} [Field F] [Infinite F] (a b c : F) :
    (quadRootSet a b c).encard = ⊤ ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Set.encard_eq_top_iff, quadRootSet_infinite_iff]

/-- Extended cardinality bound $\le 3$ on `Polynomial.cubicRootSet` when $(a, b, c, d) \neq 0$. -/
lemma encard_cubicRootSet_le_three_of_not_all_zero {F : Type*} [Field F] {a b c d : F}
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : (cubicRootSet a b c d).encard ≤ 3 := by
  have hp : cubicPoly a b c d ≠ 0 := by rwa [ne_eq, cubicPoly_eq_zero_iff]
  simp only [cubicRootSet_def, ← eval_cubicPoly]
  exact (encard_setOf_eval_eq_zero_le hp).trans (Nat.cast_le.mpr (natDegree_cubicPoly_le a b c d))

/-- Finiteness of `Polynomial.cubicRootSet` when $(a, b, c, d) \neq 0$. -/
lemma cubicRootSet_finite_of_not_all_zero {F : Type*} [Field F] {a b c d : F}
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : (cubicRootSet a b c d).Finite :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (encard_cubicRootSet_le_three_of_not_all_zero h)).1

/-- Finite cardinality bound $\le 3$ on `Polynomial.cubicRootSet` when $(a, b, c, d) \neq 0$. -/
lemma ncard_cubicRootSet_le_three_of_not_all_zero {F : Type*} [Field F] {a b c d : F}
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : (cubicRootSet a b c d).ncard ≤ 3 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (encard_cubicRootSet_le_three_of_not_all_zero h)).2

/-- Characterization of finiteness of `Polynomial.cubicRootSet` over an infinite field. -/
lemma cubicRootSet_finite_iff {F : Type*} [Field F] [Infinite F] (a b c d : F) :
    (cubicRootSet a b c d).Finite ↔ ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  refine ⟨fun hfin h0 ↦ ?_, cubicRootSet_finite_of_not_all_zero⟩
  rcases h0 with ⟨rfl, rfl, rfl, rfl⟩; rw [cubicRootSet_zero] at hfin; exact Set.infinite_univ hfin

/-- Characterization of infinitude of `Polynomial.cubicRootSet` over an infinite field. -/
lemma cubicRootSet_infinite_iff {F : Type*} [Field F] [Infinite F] (a b c d : F) :
    (cubicRootSet a b c d).Infinite ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [Set.Infinite, cubicRootSet_finite_iff, not_not]

/-- Characterization of $\mathrm{encard} = \top$ for `Polynomial.cubicRootSet` over an infinite
field. -/
lemma encard_cubicRootSet_eq_top_iff {F : Type*} [Field F] [Infinite F] (a b c d : F) :
    (cubicRootSet a b c d).encard = ⊤ ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [Set.encard_eq_top_iff, cubicRootSet_infinite_iff]

/-- Extended cardinality bound $\le 2$ on `Polynomial.quadPairRootSet` when not all coefficients
vanish. -/
lemma encard_quadPairRootSet_le_two_of_not_all_zero {F : Type*} [Field F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F}
    (h : ¬ (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0)) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard ≤ 2 := by
  rw [quadPairRootSet_eq_inter]
  by_cases h1 : a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0
  · exact (Set.encard_le_encard Set.inter_subset_right).trans
      (encard_quadRootSet_le_two_of_not_all_zero fun h2 ↦
        h ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩)
  · exact (Set.encard_le_encard Set.inter_subset_left).trans
      (encard_quadRootSet_le_two_of_not_all_zero h1)

/-- Finiteness of `Polynomial.quadPairRootSet` when not all coefficients vanish. -/
lemma quadPairRootSet_finite_of_not_all_zero {F : Type*} [Field F] {a₁ b₁ c₁ a₂ b₂ c₂ : F}
    (h : ¬ (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0)) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (encard_quadPairRootSet_le_two_of_not_all_zero h)).1

/-- Finite cardinality bound $\le 2$ on `Polynomial.quadPairRootSet` when not all coefficients
vanish. -/
lemma ncard_quadPairRootSet_le_two_of_not_all_zero {F : Type*} [Field F] {a₁ b₁ c₁ a₂ b₂ c₂ : F}
    (h : ¬ (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0)) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp (encard_quadPairRootSet_le_two_of_not_all_zero h)).2

/-- Characterization of infinitude of `Polynomial.quadPairRootSet` over an infinite field. -/
lemma quadPairRootSet_infinite_iff {F : Type*} [Field F] [Infinite F]
    (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Infinite ↔
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  refine ⟨fun hinf ↦ by by_contra hnot; exact hinf (quadPairRootSet_finite_of_not_all_zero hnot),
    ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [quadPairRootSet_eq_inter, quadRootSet_zero, Set.univ_inter]; exact Set.infinite_univ

/-- Characterization of finiteness of `Polynomial.quadPairRootSet` over an infinite field. -/
lemma quadPairRootSet_finite_iff {F : Type*} [Field F] [Infinite F]
    (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ↔
      ¬ (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0) := by
  rw [← Set.not_infinite, quadPairRootSet_infinite_iff]

/-- Characterization of $\mathrm{encard} = \top$ for `Polynomial.quadPairRootSet` over an infinite
field. -/
lemma encard_quadPairRootSet_eq_top_iff {F : Type*} [Field F] [Infinite F]
    (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = ⊤ ↔
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  rw [Set.encard_eq_top_iff, quadPairRootSet_infinite_iff]

end DepressedCubicSyzygiesAndFiniteness

section QuadRootClassification

/-- Empty `Polynomial.quadRootSet` for a nonzero constant $c \neq 0$. -/
lemma quadRootSet_zero_zero_of_ne_zero {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    quadRootSet 0 0 c = ∅ := by ext y; simp [hc]

/-- Singleton `Polynomial.quadRootSet` $\{-c / b\}$ for a linear polynomial with $b \neq 0$. -/
lemma quadRootSet_zero_of_ne_zero {F : Type*} [Field F] {b : F} (hb : b ≠ 0) (c : F) :
    quadRootSet 0 b c = {-c / b} := by
  ext y; rw [mem_quadRootSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ mul_left_cancel₀ hb (by rw [mul_div_cancel₀ _ hb]; linear_combination h),
    fun h ↦ by rw [h]; field_simp [hb]; ring⟩

/-- Singleton `Polynomial.quadRootSet` $\{-b / (2 a)\}$ when $2, a \neq 0$ and $b^2 - 4 a c = 0$. -/
lemma quadRootSet_eq_singleton_of_disc_eq_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c = 0) :
    quadRootSet a b c = {-b / (2 * a)} := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  ext y; rw [mem_quadRootSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hsq : (2 * a * y + b) ^ 2 = 0 := by linear_combination 4 * a * hy + hdisc
    apply mul_left_cancel₀ h2a
    rw [mul_div_cancel₀ _ h2a]; linear_combination (pow_eq_zero_iff (n := 2) (by decide)).mp hsq
  · rw [hy]; exact mul_left_cancel₀ (mul_ne_zero h2 h2a)
      (by field_simp [h2a]; linear_combination -hdisc)

/-- Explicit two-root `Polynomial.quadRootSet` $\{(-b \pm s)/(2 a)\}$ when $s^2 = b^2 - 4 a c$. -/
lemma quadRootSet_eq_pair_of_sq_eq_disc {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b c s : F} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 4 * a * c) :
    quadRootSet a b c = {(-b + s) / (2 * a), (-b - s) / (2 * a)} := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  ext y; rw [mem_quadRootSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hprod : ((2 * a * y + b) - s) * ((2 * a * y + b) + s) = 0 := by
      linear_combination 4 * a * hy - hs
    rcases mul_eq_zero.mp hprod with h1 | h1
    · exact Or.inl (mul_left_cancel₀ h2a (by rw [mul_div_cancel₀ _ h2a]; linear_combination h1))
    · exact Or.inr (mul_left_cancel₀ h2a (by rw [mul_div_cancel₀ _ h2a]; linear_combination h1))
  · rcases hy with rfl | rfl <;>
      exact mul_left_cancel₀ (mul_ne_zero h2 h2a) (by field_simp [h2a]; linear_combination hs)

/-- Singleton `Polynomial.quadRootSet` $\{s\}$ in characteristic $2$ when $b = 0$ and $s^2 = c /
a$. -/
lemma quadRootSet_eq_singleton_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {a c s : F} (ha : a ≠ 0) (hs : s ^ 2 = c / a) :
    quadRootSet a 0 c = {s} := by
  ext y; rw [mem_quadRootSet_iff, Set.mem_singleton_iff]
  have hc : c = a * s ^ 2 := by rw [hs, mul_div_cancel₀ _ ha]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hdiff : a * (y - s) ^ 2 = 0 := by
      calc a * (y - s) ^ 2 = (a * y ^ 2 + 0 * y + c) + (a * s ^ 2 - c) - 2 * (a * y * s) := by ring
        _ = 0 + 0 - 0 * (a * y * s) := by rw [hy, hc, sub_self, h2]
        _ = 0 := by ring
    exact sub_eq_zero.mp
      ((pow_eq_zero_iff (n := 2) (by decide)).mp ((mul_eq_zero.mp hdiff).resolve_left ha))
  · rw [hy, hc]
    calc a * s ^ 2 + 0 * s + a * s ^ 2 = 2 * (a * s ^ 2) := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- Explicit `Polynomial.quadRootSet` $\{r, r + b / a\}$ in characteristic $2$ from a root $r$. -/
lemma quadRootSet_eq_pair_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {a b c r : F} (ha : a ≠ 0) (hr : a * r ^ 2 + b * r + c = 0) :
    quadRootSet a b c = {r, r + b / a} := by
  ext y; rw [mem_quadRootSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfac (z : F) : a * z ^ 2 + b * z + c = a * (z - r) * (z - (r + b / a)) := by
    apply mul_left_cancel₀ ha
    have hba : a * (b / a) = b := mul_div_cancel₀ b ha
    calc a * (a * z ^ 2 + b * z + c)
        = a * (a * z ^ 2 + b * z + c) - a * (a * r ^ 2 + b * r + c) := by
          rw [hr, mul_zero, sub_zero]
      _ = (a * z - a * r) * (a * z - (a * r + b)) + 2 * a * (a * r + b) * (z - r) := by ring
      _ = (a * z - a * r) * (a * z - (a * r + a * (b / a))) +
          0 * a * (a * r + b) * (z - r) := by rw [hba, h2]
      _ = a * (a * (z - r) * (z - (r + b / a))) := by ring
  rw [hfac y]
  exact ⟨fun hy ↦ (mul_eq_zero.mp hy).elim
    (fun h1 ↦ Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha)))
    (fun h2' ↦ Or.inr (sub_eq_zero.mp h2')), by rintro (rfl | rfl) <;> simp⟩

private lemma encard_quadRootSet_zero_cases {F : Type*} [Field F] [Infinite F] (b c : F) :
    (b = 0 ∧ c = 0 ∧ (quadRootSet 0 b c).encard = ⊤) ∨
    (b = 0 ∧ c ≠ 0 ∧ (quadRootSet 0 b c).encard = 0) ∨
    (b ≠ 0 ∧ (quadRootSet 0 b c).encard = 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl ⟨rfl, rfl, by simp [quadRootSet_zero, Set.Infinite.encard_eq Set.infinite_univ]⟩
    · exact Or.inr (Or.inl ⟨rfl, hc, by simp [quadRootSet_zero_zero_of_ne_zero hc]⟩)
  · exact Or.inr (Or.inr ⟨hb, by simp [quadRootSet_zero_of_ne_zero hb c]⟩)

private lemma encard_quadRootSet_zero_eq_one_iff {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (b c : F) :
    (quadRootSet 0 b c).encard = 1 ↔ b ≠ 0 := by
  have : Infinite F := hq.infinite
  rcases encard_quadRootSet_zero_cases b c with ⟨hb, hc, he⟩ | ⟨hb, hc, he⟩ | ⟨hb, he⟩ <;> simp_all

private lemma encard_quadRootSet_zero_ne_two {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (b c : F) :
    (quadRootSet 0 b c).encard ≠ 2 := by
  have : Infinite F := hq.infinite
  rcases encard_quadRootSet_zero_cases b c with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> simp [he]

private lemma encard_quadRootSet_of_disc_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0)
    (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    (quadRootSet a b c).encard = 2 := by
  obtain ⟨s, hs⟩ := hq.exists_sq_eq (b ^ 2 - 4 * a * c)
  have hs0 : s ≠ 0 := fun h0 ↦ hdisc (by rw [← hs, h0, zero_pow two_ne_zero])
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hne : (-b + s) / (2 * a) ≠ (-b - s) / (2 * a) := fun heq ↦ hs0 <| mul_left_cancel₀ h2 <| by
    have hmul := congrArg (2 * a * ·) heq
    rw [mul_div_cancel₀ _ h2a, mul_div_cancel₀ _ h2a] at hmul; linear_combination hmul
  rw [quadRootSet_eq_pair_of_sq_eq_disc h2 ha hs, Set.encard_pair hne]

private lemma encard_quadRootSet_of_two_eq_zero_of_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (quadRootSet a b c).encard = 2 := by
  obtain ⟨r, hr⟩ := hq a b c ha
  have hne : r ≠ r + b / a := fun heq ↦ hb ((div_eq_zero_iff.mp
    (by linear_combination -heq)).resolve_right ha)
  rw [quadRootSet_eq_pair_of_two_eq_zero h2 ha hr, Set.encard_pair hne]

/-- Over a quadratically closed field $F$, `Polynomial.quadRootSet` has extended cardinality $0$ if
and only if $a = 0$, $b = 0$, and $c \neq 0$. -/
theorem encard_quadRootSet_eq_zero_iff {F : Type*} [Field F] (hq : IsQuadClosedField F)
    (a b c : F) : (quadRootSet a b c).encard = 0 ↔ a = 0 ∧ b = 0 ∧ c ≠ 0 := by
  have : Infinite F := hq.infinite
  rcases eq_or_ne a 0 with rfl | ha
  · rcases encard_quadRootSet_zero_cases b c with ⟨hb, hc, he⟩ | ⟨hb, hc, he⟩ | ⟨hb, he⟩ <;>
      simp_all
  · obtain ⟨y, hy⟩ := hq a b c ha
    exact iff_of_false (Set.encard_ne_zero.mpr ⟨y, hy⟩) (fun h ↦ ha h.1)

/-- Over a quadratically closed field $F$, `Polynomial.quadRootSet` is empty if and only if $a = 0$,
$b = 0$, and $c \neq 0$. -/
theorem quadRootSet_eq_empty_iff {F : Type*} [Field F] (hq : IsQuadClosedField F) (a b c : F) :
    quadRootSet a b c = ∅ ↔ a = 0 ∧ b = 0 ∧ c ≠ 0 := by
  rw [← Set.encard_eq_zero, encard_quadRootSet_eq_zero_iff hq]

/-- Over a quadratically closed field $F$, `Polynomial.quadRootSet` is infinite if and only if $a =
b = c = 0$. -/
theorem quadRootSet_infinite_iff_of_quadClosed {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (a b c : F) :
    (quadRootSet a b c).Infinite ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  have : Infinite F := hq.infinite; exact quadRootSet_infinite_iff a b c

/-- Over a quadratically closed field $F$, `Polynomial.quadRootSet` has extended cardinality $\top$
if and only if $a = b = c = 0$. -/
theorem encard_quadRootSet_eq_top_iff_of_quadClosed {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (a b c : F) :
    (quadRootSet a b c).encard = ⊤ ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Set.encard_eq_top_iff, quadRootSet_infinite_iff_of_quadClosed hq]

private lemma encard_quadRootSet_of_a_ne_zero_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) (b c : F) :
    (b ^ 2 - 4 * a * c = 0 ∧ (quadRootSet a b c).encard = 1) ∨
    (b ^ 2 - 4 * a * c ≠ 0 ∧ (quadRootSet a b c).encard = 2) := by
  by_cases hdisc : b ^ 2 - 4 * a * c = 0
  · exact Or.inl ⟨hdisc, by simp [quadRootSet_eq_singleton_of_disc_eq_zero h2 ha hdisc]⟩
  · exact Or.inr ⟨hdisc, encard_quadRootSet_of_disc_ne_zero hq h2 ha hdisc⟩

private lemma encard_quadRootSet_of_a_ne_zero_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) {a : F} (ha : a ≠ 0) (b c : F) :
    (b = 0 ∧ (quadRootSet a b c).encard = 1) ∨
    (b ≠ 0 ∧ (quadRootSet a b c).encard = 2) := by
  rcases eq_or_ne b 0 with rfl | hb
  · obtain ⟨s, hs⟩ := hq.exists_sq_eq (c / a)
    exact Or.inl ⟨rfl, by simp [quadRootSet_eq_singleton_of_two_eq_zero h2 ha hs]⟩
  · exact Or.inr ⟨hb, encard_quadRootSet_of_two_eq_zero_of_ne_zero hq h2 ha hb⟩

/-- Over a quadratically closed field $F$ with $2 \neq 0$, `Polynomial.quadRootSet` has extended
cardinality $1$ if and only if $(a = 0 \land b \neq 0)$ or $(a \neq 0 \land b^2 - 4 a c = 0)$. -/
theorem encard_quadRootSet_eq_one_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a b c : F) :
    (quadRootSet a b c).encard = 1 ↔ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [encard_quadRootSet_zero_eq_one_iff hq]
  · rcases encard_quadRootSet_of_a_ne_zero_of_two_ne_zero hq h2 ha b c with ⟨hd, he⟩ | ⟨hd, he⟩ <;>
      simp_all

/-- Over a quadratically closed field $F$ with $2 \neq 0$, `Polynomial.quadRootSet` has extended
cardinality $2$ if and only if $a \neq 0$ and $b^2 - 4 a c \neq 0$. -/
theorem encard_quadRootSet_eq_two_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a b c : F) :
    (quadRootSet a b c).encard = 2 ↔ a ≠ 0 ∧ b ^ 2 - 4 * a * c ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [encard_quadRootSet_zero_ne_two hq]
  · rcases encard_quadRootSet_of_a_ne_zero_of_two_ne_zero hq h2 ha b c with ⟨hd, he⟩ | ⟨hd, he⟩ <;>
      simp_all

/-- Over a quadratically closed field $F$ with $2 = 0$, `Polynomial.quadRootSet` has extended
cardinality $1$ if and only if $(a = 0 \land b \neq 0)$ or $(a \neq 0 \land b = 0)$. -/
theorem encard_quadRootSet_eq_one_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a b c : F) :
    (quadRootSet a b c).encard = 1 ↔ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [encard_quadRootSet_zero_eq_one_iff hq]
  · rcases encard_quadRootSet_of_a_ne_zero_of_two_eq_zero hq h2 ha b c with ⟨hb, he⟩ | ⟨hb, he⟩ <;>
      simp_all

/-- Over a quadratically closed field $F$ with $2 = 0$, `Polynomial.quadRootSet` has extended
cardinality $2$ if and only if $a \neq 0$ and $b \neq 0$. -/
theorem encard_quadRootSet_eq_two_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a b c : F) :
    (quadRootSet a b c).encard = 2 ↔ a ≠ 0 ∧ b ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [encard_quadRootSet_zero_ne_two hq]
  · rcases encard_quadRootSet_of_a_ne_zero_of_two_eq_zero hq h2 ha b c with ⟨hb, he⟩ | ⟨hb, he⟩ <;>
      simp_all

end QuadRootClassification

end Polynomial
