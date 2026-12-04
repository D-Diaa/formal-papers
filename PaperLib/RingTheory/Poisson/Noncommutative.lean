module

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Matrix.Basic

/-!
# Non-Commutative Poisson Algebras

Coordinate-free theory of non-commutative Poisson algebras over an arbitrary commutative ring `R`,
using diamond-free bilinear brackets `B : P →ₗ[R] P →ₗ[R] P` on a (not necessarily commutative or
unital) associative `R`-algebra `P` (`[NonUnitalRing P] [Module R P] [SMulCommClass R P P]
[IsScalarTower R P P]`).

This avoids `Bracket` typeclass diamonds with `Ring.instBracket` and supports arbitrary associative
products (including non-unital and non-commutative ones, in arbitrary characteristic).

## Main declarations

- `PaperLib.IsNoncommPoissonBracket`: predicate for a Lie bracket satisfying the right Leibniz
  rule `B x (y * z) = B x y * z + y * B x z` on a non-unital associative `R`-algebra `P`.
- `PaperLib.IsNoncommPoissonBracket.skew`, `PaperLib.IsNoncommPoissonBracket.leibniz_left`,
  `PaperLib.IsNoncommPoissonBracket.leibniz_bracket`: skew-symmetry, left Leibniz rule, and
  adjoint derivation form of Jacobi.
- `PaperLib.noncommCommutatorBracket`, `PaperLib.isNoncommPoissonBracket_commutatorBracket`:
  canonical commutator non-commutative Poisson structure on any non-unital associative `R`-algebra.
- `PaperLib.IsNoncommPoissonSubalgebra`, `PaperLib.IsNoncommPoissonIdeal`,
  `PaperLib.noncommPoissonCenter`, `PaperLib.IsNoncommPoissonSimple`: subalgebras, two-sided
  Poisson ideals, center/annihilator submodule, and simplicity.
- `PaperLib.NoncommPoisson.matrixTwoWitness`: nontrivial separation witness on `Matrix (Fin 2)
  (Fin 2) R` showing non-commutativity, nonzero commutator bracket, and failure of associative
  multiplication to be a Poisson bracket.
-/

public section

namespace PaperLib

/-! ### 1. Non-Commutative Poisson Brackets -/

section Basic

variable {R P : Type*} [CommRing R] [NonUnitalRing P] [Module R P]

/-- An `R`-bilinear map `B : P →ₗ[R] P →ₗ[R] P` on a (not necessarily commutative or unital)
associative `R`-algebra `P` is a *non-commutative Poisson bracket* if it is a Lie bracket
(alternating and Jacobi) satisfying the right Leibniz rule `B x (y * z) = B x y * z + y * B x z`. -/
def IsNoncommPoissonBracket (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  B.IsLieBracket ∧ ∀ x y z : P, B x (y * z) = B x y * z + y * B x z

/-- Definitional unfolding of `PaperLib.IsNoncommPoissonBracket`. -/
theorem isNoncommPoissonBracket_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsNoncommPoissonBracket B =
      (B.IsLieBracket ∧ ∀ x y z : P, B x (y * z) = B x y * z + y * B x z) := by rfl

/-- Characterization of `PaperLib.IsNoncommPoissonBracket`. -/
@[grind =]
theorem isNoncommPoissonBracket_iff {B : P →ₗ[R] P →ₗ[R] P} :
    IsNoncommPoissonBracket B ↔
      B.IsLieBracket ∧ ∀ x y z : P, B x (y * z) = B x y * z + y * B x z := by
  exact Iff.rfl

/-- Underlying Lie bracket property of a non-commutative Poisson bracket. -/
theorem IsNoncommPoissonBracket.isLieBracket {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) : B.IsLieBracket := hB.1

/-- Alternating property `B x x = 0` of a non-commutative Poisson bracket. -/
theorem IsNoncommPoissonBracket.apply_self {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x : P) : B x x = 0 := hB.1.1 x

/-- Skew-symmetry `B y x = -B x y` of a non-commutative Poisson bracket in arbitrary
characteristic. -/
theorem IsNoncommPoissonBracket.skew {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x y : P) : B y x = -B x y := hB.1.skew x y

/-- Cyclic Jacobi identity `B x (B y z) + B y (B z x) + B z (B x y) = 0`. -/
theorem IsNoncommPoissonBracket.jacobi {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x y z : P) :
    B x (B y z) + B y (B z x) + B z (B x y) = 0 := hB.1.2 x y z

/-- Right Leibniz rule `B x (y * z) = B x y * z + y * B x z`. -/
theorem IsNoncommPoissonBracket.leibniz_right {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x y z : P) :
    B x (y * z) = B x y * z + y * B x z := hB.2 x y z

/-- Left Leibniz rule `B (x * y) z = B x z * y + x * B y z`. -/
theorem IsNoncommPoissonBracket.leibniz_left {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x y z : P) :
    B (x * y) z = B x z * y + x * B y z := by
  have h1 : B (x * y) z = -B z (x * y) := hB.skew z (x * y)
  have h2 : B z (x * y) = B z x * y + x * B z y := hB.leibniz_right z x y
  have hx : B z x = -B x z := hB.skew x z
  have hy : B z y = -B y z := hB.skew y z
  rw [h1, h2, hx, hy, neg_mul, mul_neg, neg_add, neg_neg, neg_neg]

/-- Adjoint derivation form of the Jacobi identity: `B x (B y z) = B (B x y) z + B y (B x z)`. -/
theorem IsNoncommPoissonBracket.leibniz_bracket {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x y z : P) :
    B x (B y z) = B (B x y) z + B y (B x z) := by
  calc
    B x (B y z) = B x (B y z) + B y (B z x) + B z (B x y) - B y (B z x) - B z (B x y) := by abel
    _ = 0 - B y (-B x z) - -B (B x y) z := by
      rw [hB.jacobi x y z, hB.skew x z, hB.skew (B x y) z]
    _ = B (B x y) z + B y (B x z) := by simp only [map_neg]; abel

/-- Right adjoint derivation form: `B (B x y) z = B x (B y z) - B y (B x z)`. -/
theorem IsNoncommPoissonBracket.bracket_leibniz_left {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) (x y z : P) :
    B (B x y) z = B x (B y z) - B y (B x z) := by
  rw [hB.leibniz_bracket x y z]; abel

/-- The zero `R`-bilinear map is a non-commutative Poisson bracket. -/
theorem isNoncommPoissonBracket_zero :
    IsNoncommPoissonBracket (0 : P →ₗ[R] P →ₗ[R] P) :=
  ⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, fun _ _ _ ↦ by simp⟩

/-- The negation `-B` of a non-commutative Poisson bracket is a non-commutative Poisson bracket. -/
theorem IsNoncommPoissonBracket.neg {B : P →ₗ[R] P →ₗ[R] P} (hB : IsNoncommPoissonBracket B) :
    IsNoncommPoissonBracket (-B) := by
  rw [isNoncommPoissonBracket_iff, LinearMap.isLieBracket_iff]
  refine ⟨⟨fun x ↦ by simp [hB.apply_self], fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simpa only [LinearMap.neg_apply, map_neg, neg_neg] using hB.jacobi x y z
  · simp only [LinearMap.neg_apply, hB.leibniz_right, neg_mul, mul_neg, neg_add]

/-- A scalar multiple `r • B` of a non-commutative Poisson bracket is a non-commutative Poisson
bracket (assuming `[IsScalarTower R P P]` and `[SMulCommClass R P P]`). -/
theorem IsNoncommPoissonBracket.smul [IsScalarTower R P P] [SMulCommClass R P P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : IsNoncommPoissonBracket B) (r : R) :
    IsNoncommPoissonBracket (r • B) := by
  rw [isNoncommPoissonBracket_iff, LinearMap.isLieBracket_iff]
  refine ⟨⟨fun x ↦ by simp [hB.apply_self], fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul]
    rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, hB.jacobi, smul_zero, smul_zero]
  · simp only [LinearMap.smul_apply, hB.leibniz_right, smul_add, smul_mul_assoc, mul_smul_comm]

end Basic

/-! ### 2. Canonical Commutator Non-Commutative Poisson Bracket -/

section Commutator

variable (R P : Type*) [CommRing R] [NonUnitalRing P] [Module R P]
  [IsScalarTower R P P] [SMulCommClass R P P]

/-- The commutator bracket `(x, y) ↦ x * y - y * x` as an `R`-bilinear map on a non-unital
associative `R`-algebra `P`. -/
def noncommCommutatorBracket : P →ₗ[R] P →ₗ[R] P :=
  LinearMap.mk₂ R (fun x y : P ↦ x * y - y * x)
    (fun x₁ x₂ y ↦ by rw [add_mul, mul_add]; abel)
    (fun r x y ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y₁ y₂ ↦ by rw [mul_add, add_mul]; abel)
    (fun r x y ↦ by rw [mul_smul_comm, smul_mul_assoc, smul_sub])

/-- Definitional unfolding of `PaperLib.noncommCommutatorBracket`. -/
theorem noncommCommutatorBracket_def (x y : P) :
    noncommCommutatorBracket R P x y = x * y - y * x := by rfl

/-- Pointwise evaluation of `PaperLib.noncommCommutatorBracket`. -/
@[simp, grind =]
theorem noncommCommutatorBracket_apply (x y : P) :
    noncommCommutatorBracket R P x y = x * y - y * x := by rfl

/-- Every non-unital associative `R`-algebra becomes a non-commutative Poisson algebra under the
commutator bracket `[x, y] = x * y - y * x`. -/
theorem isNoncommPoissonBracket_commutatorBracket :
    IsNoncommPoissonBracket (noncommCommutatorBracket R P) := by
  rw [isNoncommPoissonBracket_iff, LinearMap.isLieBracket_iff]
  refine ⟨⟨fun x ↦ sub_self (x * x), fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simp only [noncommCommutatorBracket_apply, mul_sub, sub_mul, mul_assoc]
    abel
  · simp only [noncommCommutatorBracket_apply, mul_sub, sub_mul, mul_assoc]
    abel

end Commutator

/-! ### 3. Subalgebras, Ideals, Center, and Simplicity -/

section Substructures

variable {R P : Type*} [CommRing R] [NonUnitalRing P] [Module R P]

/-- An `R`-submodule `A` of `P` is a *non-commutative Poisson subalgebra* with respect to `B` if it
is closed under both `B` and associative multiplication. -/
def IsNoncommPoissonSubalgebra (B : P →ₗ[R] P →ₗ[R] P) (A : Submodule R P) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, B x y ∈ A) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)

/-- Definitional unfolding of `PaperLib.IsNoncommPoissonSubalgebra`. -/
theorem isNoncommPoissonSubalgebra_def (B : P →ₗ[R] P →ₗ[R] P) (A : Submodule R P) :
    IsNoncommPoissonSubalgebra B A =
      ((∀ x ∈ A, ∀ y ∈ A, B x y ∈ A) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)) := by rfl

/-- Characterization of `PaperLib.IsNoncommPoissonSubalgebra`. -/
@[grind =]
theorem isNoncommPoissonSubalgebra_iff {B : P →ₗ[R] P →ₗ[R] P} {A : Submodule R P} :
    IsNoncommPoissonSubalgebra B A ↔
      (∀ x ∈ A, ∀ y ∈ A, B x y ∈ A) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) := by
  exact Iff.rfl

/-- An `R`-submodule `I` of `P` is a *non-commutative Poisson ideal* with respect to `B` if
`[I, P] + I * P + P * I ⊆ I`. -/
def IsNoncommPoissonIdeal (B : P →ₗ[R] P →ₗ[R] P) (I : Submodule R P) : Prop :=
  (∀ x ∈ I, ∀ y : P, B x y ∈ I) ∧ (∀ x ∈ I, ∀ y : P, x * y ∈ I) ∧ (∀ x ∈ I, ∀ y : P, y * x ∈ I)

/-- Definitional unfolding of `PaperLib.IsNoncommPoissonIdeal`. -/
theorem isNoncommPoissonIdeal_def (B : P →ₗ[R] P →ₗ[R] P) (I : Submodule R P) :
    IsNoncommPoissonIdeal B I =
      ((∀ x ∈ I, ∀ y : P, B x y ∈ I) ∧ (∀ x ∈ I, ∀ y : P, x * y ∈ I) ∧
        (∀ x ∈ I, ∀ y : P, y * x ∈ I)) := by rfl

/-- Characterization of `PaperLib.IsNoncommPoissonIdeal`. -/
@[grind =]
theorem isNoncommPoissonIdeal_iff {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} :
    IsNoncommPoissonIdeal B I ↔
      (∀ x ∈ I, ∀ y : P, B x y ∈ I) ∧ (∀ x ∈ I, ∀ y : P, x * y ∈ I) ∧
        (∀ x ∈ I, ∀ y : P, y * x ∈ I) := by
  exact Iff.rfl

/-- For a skew-symmetric bracket, a non-commutative Poisson ideal is also closed under `[P, I]`. -/
theorem IsNoncommPoissonIdeal.bracket_mem_right {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) {I : Submodule R P} (hI : IsNoncommPoissonIdeal B I)
    {x : P} (hx : x ∈ I) (y : P) : B y x ∈ I := by
  rw [hB.skew x y]
  exact I.neg_mem (hI.1 x hx y)

/-- Every non-commutative Poisson ideal is a non-commutative Poisson subalgebra. -/
theorem IsNoncommPoissonIdeal.isNoncommPoissonSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    {I : Submodule R P} (hI : IsNoncommPoissonIdeal B I) :
    IsNoncommPoissonSubalgebra B I :=
  ⟨fun x hx y _ ↦ hI.1 x hx y, fun x hx y _ ↦ hI.2.1 x hx y⟩

/-- The zero submodule `⊥` is a non-commutative Poisson ideal. -/
theorem isNoncommPoissonIdeal_bot (B : P →ₗ[R] P →ₗ[R] P) :
    IsNoncommPoissonIdeal B (⊥ : Submodule R P) := by
  refine ⟨fun x hx y ↦ ?_, fun x hx y ↦ ?_, fun x hx y ↦ ?_⟩ <;>
    simp only [Submodule.mem_bot] at hx ⊢ <;> simp [hx]

/-- The whole space `⊤` is a non-commutative Poisson ideal. -/
theorem isNoncommPoissonIdeal_top (B : P →ₗ[R] P →ₗ[R] P) :
    IsNoncommPoissonIdeal B (⊤ : Submodule R P) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- Intersection of two non-commutative Poisson ideals is a non-commutative Poisson ideal. -/
theorem IsNoncommPoissonIdeal.inf {B : P →ₗ[R] P →ₗ[R] P} {I J : Submodule R P}
    (hI : IsNoncommPoissonIdeal B I) (hJ : IsNoncommPoissonIdeal B J) :
    IsNoncommPoissonIdeal B (I ⊓ J) :=
  ⟨fun x hx y ↦ ⟨hI.1 x hx.1 y, hJ.1 x hx.2 y⟩,
    fun x hx y ↦ ⟨hI.2.1 x hx.1 y, hJ.2.1 x hx.2 y⟩,
    fun x hx y ↦ ⟨hI.2.2 x hx.1 y, hJ.2.2 x hx.2 y⟩⟩

/-- Sum of two non-commutative Poisson ideals is a non-commutative Poisson ideal. -/
theorem IsNoncommPoissonIdeal.sup {B : P →ₗ[R] P →ₗ[R] P} {I J : Submodule R P}
    (hI : IsNoncommPoissonIdeal B I) (hJ : IsNoncommPoissonIdeal B J) :
    IsNoncommPoissonIdeal B (I ⊔ J) := by
  refine ⟨fun x hx y ↦ ?_, fun x hx y ↦ ?_, fun x hx y ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (hI.1 a ha y) (hJ.1 b hb y)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    exact Submodule.add_mem_sup (hI.2.1 a ha y) (hJ.2.1 b hb y)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add]
    exact Submodule.add_mem_sup (hI.2.2 a ha y) (hJ.2.2 b hb y)

/-- The center (annihilator) `Z(P) = {x ∈ P | ∀ y, [x, y] = 0 ∧ x * y = 0 ∧ y * x = 0}` of a
non-commutative Poisson algebra `(P, ·, B)`. -/
def noncommPoissonCenter [IsScalarTower R P P] [SMulCommClass R P P]
    (B : P →ₗ[R] P →ₗ[R] P) : Submodule R P where
  carrier := {x : P | ∀ y : P, B x y = 0 ∧ x * y = 0 ∧ y * x = 0}
  add_mem' {a b} ha hb y := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_add, LinearMap.add_apply, (ha y).1, (hb y).1, add_zero]
    · rw [add_mul, (ha y).2.1, (hb y).2.1, add_zero]
    · rw [mul_add, (ha y).2.2, (hb y).2.2, add_zero]
  zero_mem' y := by simp
  smul_mem' r x hx y := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_smul, LinearMap.smul_apply, (hx y).1, smul_zero]
    · rw [smul_mul_assoc, (hx y).2.1, smul_zero]
    · rw [mul_smul_comm, (hx y).2.2, smul_zero]

/-- Definitional carrier equality for `PaperLib.noncommPoissonCenter`. -/
theorem noncommPoissonCenter_def [IsScalarTower R P P] [SMulCommClass R P P]
    (B : P →ₗ[R] P →ₗ[R] P) :
    (noncommPoissonCenter B : Set P) =
      {x : P | ∀ y : P, B x y = 0 ∧ x * y = 0 ∧ y * x = 0} := by rfl

/-- Membership characterization for `PaperLib.noncommPoissonCenter`. -/
@[grind =]
theorem mem_noncommPoissonCenter_iff [IsScalarTower R P P] [SMulCommClass R P P]
    {B : P →ₗ[R] P →ₗ[R] P} {x : P} :
    x ∈ noncommPoissonCenter B ↔ ∀ y : P, B x y = 0 ∧ x * y = 0 ∧ y * x = 0 := by
  exact Iff.rfl

/-- The center `Z(P)` of a non-commutative Poisson algebra is a non-commutative Poisson ideal. -/
theorem isNoncommPoissonIdeal_noncommPoissonCenter [IsScalarTower R P P] [SMulCommClass R P P]
    (B : P →ₗ[R] P →ₗ[R] P) : IsNoncommPoissonIdeal B (noncommPoissonCenter B) :=
  ⟨fun x hx y ↦ by rw [(hx y).1]; exact (noncommPoissonCenter B).zero_mem,
    fun x hx y ↦ by rw [(hx y).2.1]; exact (noncommPoissonCenter B).zero_mem,
    fun x hx y ↦ by rw [(hx y).2.2]; exact (noncommPoissonCenter B).zero_mem⟩

/-- A non-commutative Poisson algebra `(P, ·, B)` is *simple* if `[P, P] ≠ 0`, `P * P ≠ 0`, and its
only non-commutative Poisson ideals are `⊥` and `⊤`. -/
def IsNoncommPoissonSimple (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∃ x y : P, B x y ≠ 0) ∧ (∃ x y : P, x * y ≠ 0) ∧
    ∀ I : Submodule R P, IsNoncommPoissonIdeal B I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `PaperLib.IsNoncommPoissonSimple`. -/
theorem isNoncommPoissonSimple_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsNoncommPoissonSimple B =
      ((∃ x y : P, B x y ≠ 0) ∧ (∃ x y : P, x * y ≠ 0) ∧
        ∀ I : Submodule R P, IsNoncommPoissonIdeal B I → I = ⊥ ∨ I = ⊤) := by rfl

/-- Characterization of `PaperLib.IsNoncommPoissonSimple`. -/
@[grind =]
theorem isNoncommPoissonSimple_iff {B : P →ₗ[R] P →ₗ[R] P} :
    IsNoncommPoissonSimple B ↔
      (∃ x y : P, B x y ≠ 0) ∧ (∃ x y : P, x * y ≠ 0) ∧
        ∀ I : Submodule R P, IsNoncommPoissonIdeal B I → I = ⊥ ∨ I = ⊤ := by
  exact Iff.rfl

/-- Any simple non-commutative Poisson algebra is centerless (`Z(P) = ⊥`). -/
theorem IsNoncommPoissonSimple.noncommPoissonCenter_eq_bot [IsScalarTower R P P]
    [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P} (hS : IsNoncommPoissonSimple B) :
    noncommPoissonCenter B = ⊥ := by
  rcases hS.2.2 (noncommPoissonCenter B) (isNoncommPoissonIdeal_noncommPoissonCenter B) with h | h
  · exact h
  · exfalso
    obtain ⟨x, y, hxy⟩ := hS.1
    have hx : x ∈ noncommPoissonCenter B := h.symm ▸ Submodule.mem_top
    exact hxy (hx y).1

end Substructures

/-! ### 4. Restricted Non-Commutative Poisson Structure on Subalgebras -/

section Restriction

variable {R P : Type*} [CommRing R] [NonUnitalRing P] [Module R P]

/-- Non-unital ring instance on a submodule closed under associative multiplication, keeping the
canonical `AddCommGroup A` structure from `Submodule.addCommGroup`. -/
@[expose, instance_reducible]
def nonUnitalRingOfMulClosed {A : Submodule R P} (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) :
    NonUnitalRing A :=
  { (inferInstance : AddCommGroup A) with
    mul := fun x y ↦ ⟨x.1 * y.1, hmul x.1 x.2 y.1 y.2⟩
    left_distrib := fun x y z ↦ Subtype.ext (mul_add x.1 y.1 z.1)
    right_distrib := fun x y z ↦ Subtype.ext (add_mul x.1 y.1 z.1)
    zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
    mul_zero := fun x ↦ Subtype.ext (mul_zero x.1)
    mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1) }

/-- Restricted `R`-bilinear bracket on a non-commutative Poisson subalgebra `A`. -/
def restrictNoncommPoissonBracket {B : P →ₗ[R] P →ₗ[R] P} {A : Submodule R P}
    (hA : IsNoncommPoissonSubalgebra B A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y : A ↦ ⟨B x.1 y.1, hA.1 x.1 x.2 y.1 y.2⟩)
    (fun x₁ x₂ y ↦ Subtype.ext (by simp))
    (fun r x y ↦ Subtype.ext (by simp))
    (fun x y₁ y₂ ↦ Subtype.ext (by simp))
    (fun r x y ↦ Subtype.ext (by simp))

/-- Definitional evaluation of `PaperLib.restrictNoncommPoissonBracket`. -/
theorem restrictNoncommPoissonBracket_def {B : P →ₗ[R] P →ₗ[R] P} {A : Submodule R P}
    (hA : IsNoncommPoissonSubalgebra B A) (x y : A) :
    (restrictNoncommPoissonBracket hA x y).1 = B x.1 y.1 := by rfl

/-- Evaluation lemma for `PaperLib.restrictNoncommPoissonBracket`. -/
@[simp, grind =]
theorem restrictNoncommPoissonBracket_apply {B : P →ₗ[R] P →ₗ[R] P} {A : Submodule R P}
    (hA : IsNoncommPoissonSubalgebra B A) (x y : A) :
    (restrictNoncommPoissonBracket hA x y).1 = B x.1 y.1 := by rfl

/-- The restricted bracket on a non-commutative Poisson subalgebra `A` is a non-commutative Poisson
bracket with respect to the restricted associative product on `A`. -/
theorem IsNoncommPoissonBracket.restrict {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsNoncommPoissonBracket B) {A : Submodule R P}
    (hA : IsNoncommPoissonSubalgebra B A) :
    let _ : NonUnitalRing A := nonUnitalRingOfMulClosed (isNoncommPoissonSubalgebra_iff.mp hA).2
    IsNoncommPoissonBracket (restrictNoncommPoissonBracket hA) := by
  let _ : NonUnitalRing A := nonUnitalRingOfMulClosed (isNoncommPoissonSubalgebra_iff.mp hA).2
  rw [isNoncommPoissonBracket_iff, LinearMap.isLieBracket_iff]
  refine ⟨⟨fun x ↦ Subtype.ext (hB.apply_self x.1), fun x y z ↦ Subtype.ext ?_⟩,
    fun x y z ↦ Subtype.ext ?_⟩
  · exact hB.jacobi x.1 y.1 z.1
  · exact hB.leibniz_right x.1 y.1 z.1

end Restriction

/-! ### 5. Nontrivial Separation Witnesses on `Matrix (Fin 2) (Fin 2) R` -/

namespace NoncommPoisson

/-- Over any nontrivial commutative ring `R`, `Matrix (Fin 2) (Fin 2) R` with its commutator bracket
is a genuine non-commutative Poisson algebra whose associative product is non-commutative, whose
bracket is nonzero, and whose associative multiplication itself is not a Poisson bracket. -/
theorem matrixTwoWitness (R : Type*) [CommRing R] [Nontrivial R] :
    IsNoncommPoissonBracket (noncommCommutatorBracket R (Matrix (Fin 2) (Fin 2) R)) ∧
      (∃ X Y : Matrix (Fin 2) (Fin 2) R, X * Y ≠ Y * X) ∧
      (∃ X Y : Matrix (Fin 2) (Fin 2) R,
        noncommCommutatorBracket R (Matrix (Fin 2) (Fin 2) R) X Y ≠ 0) ∧
      ¬ IsNoncommPoissonBracket (LinearMap.mul R (Matrix (Fin 2) (Fin 2) R)) := by
  let e12 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e21 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨isNoncommPoissonBracket_commutatorBracket R (Matrix (Fin 2) (Fin 2) R), ?_, ?_, ?_⟩
  · refine ⟨e12, e21, ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [e12, e21, Matrix.mul_apply] at h00
  · refine ⟨e12, e21, ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [e12, e21, Matrix.mul_apply] at h00
  · intro h
    have h1 := h.apply_self (1 : Matrix (Fin 2) (Fin 2) R)
    simp only [LinearMap.mul_apply', mul_one] at h1
    exact one_ne_zero h1

end NoncommPoisson

end PaperLib
