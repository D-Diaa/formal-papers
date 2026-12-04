module

public import PaperLib.Algebra.Bialgebra.SkewPairing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Bialgebra.Primitive

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Braided Skew-Primitive Generator Pairs and Quantum $\mathfrak{sl}_2$ Power Pairings

This module develops positive and negative $q$-braided skew-primitive generator pairs in
bialgebras over a commutative semiring, paired quantum $\mathfrak{sl}_2$ skew-primitive generator
tuples under a skew bialgebra pairing, bialgebra morphism pushforwards and equivalence invariance,
the two-generator orthogonality criterion, Gaussian $q^2$-binomial power coproduct formulas, and
diagonal Gaussian $q^2$-factorial power pairings together with linear independence and
one-dimensional subspace spanning consequences.

## Main declarations

- `Bialgebra.IsPosBraidedSkewPrimitive`, `Bialgebra.isPosBraidedSkewPrimitive_iff`,
  `Bialgebra.isPosBraidedSkewPrimitive_iff_isSkewPrimitiveElem`,
  `Bialgebra.isPosBraidedSkewPrimitive_one_left_iff`: positive $q$-braided skew-primitive
  generator pairs $(\kappa, b_+)$ and bridges to `IsGroupLikeElem` and
  `Coalgebra.IsSkewPrimitiveElem`.
- `Bialgebra.IsNegBraidedSkewPrimitive`, `Bialgebra.isNegBraidedSkewPrimitive_iff`,
  `Bialgebra.isNegBraidedSkewPrimitive_iff_isSkewPrimitiveElem`,
  `Bialgebra.isNegBraidedSkewPrimitive_one_left_iff`: negative $q$-braided skew-primitive
  generator pairs $(\lambda, b_-)$ and bridges to `IsGroupLikeElem` and
  `Coalgebra.IsSkewPrimitiveElem`.
- `Bialgebra.IsPairedQuantumSl2SkewPrimitive`, `Bialgebra.isPairedQuantumSl2SkewPrimitive_iff`,
  `Bialgebra.isPairedQuantumSl2SkewPrimitive_comp_iff`,
  `Bialgebra.isPairedQuantumSl2SkewPrimitive_iff_two_orth`: paired quantum $\mathfrak{sl}_2$
  skew-primitive generator tuples, bialgebra equivalence invariance, and the two-generator
  orthogonality criterion $P(\kappa, b_-) = 0 \wedge P(b_+, \lambda) = 0$.
- `IsPosBraidedSkewPrimitive.pow_mul_pow`, `IsPosBraidedSkewPrimitive.comul_pow_right`,
  `IsPosBraidedSkewPrimitive.comul_pow_mul_pow`, `IsNegBraidedSkewPrimitive.pow_mul_pow`,
  `IsNegBraidedSkewPrimitive.comul_pow_right`, `IsNegBraidedSkewPrimitive.comul_pow_mul_pow`:
  $q^2$-commutation monomial rules and Gaussian $q^2$-binomial power coproduct formulas.
- `Bialgebra.IsPairedQuantumSl2SkewPrimitive.pair_bPos_pow_bNeg_pow`,
  `Bialgebra.IsPairedQuantumSl2SkewPrimitive.linearIndependent_bPos_pow`,
  `Bialgebra.IsPairedQuantumSl2SkewPrimitive.linearIndependent_bNeg_pow`,
  `Bialgebra.span_pow_left_eq_of_finrank_eq_one`, `Bialgebra.basisFinOneLeftOfPairNeZero`,
  `Bialgebra.span_pow_right_eq_of_finrank_eq_one`, `Bialgebra.basisFinOneRightOfPairNeZero`:
  quantum $\mathfrak{sl}_2$ power pairings, nonvanishing, linear independence, and $1$-dimensional
  subspace spanning and bases.
-/

@[expose] public section

open scoped TensorProduct

namespace Bialgebra

/-! ### 1. Positive and negative braided skew-primitive generator pairs -/

section PosBraidedSkewPrimitive

variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]

/-- A pair $(\kappa, b_+) \in A \times A$ in a $k$-bialgebra $A$ is a positive $q$-braided
skew-primitive generator pair if $\kappa b_+ = q^2 \cdot (b_+ \kappa)$, $\kappa$ is group-like,
and $b_+$ is $(\kappa, 1)$-skew-primitive. -/
def IsPosBraidedSkewPrimitive (q : k) (κ bPos : A) : Prop :=
  κ * bPos = q ^ 2 • (bPos * κ) ∧ Coalgebra.comul κ = κ ⊗ₜ[k] κ ∧
    Coalgebra.counit (R := k) κ = 1 ∧ Coalgebra.comul bPos = κ ⊗ₜ[k] bPos + bPos ⊗ₜ[k] 1 ∧
    Coalgebra.counit (R := k) bPos = 0

/-- Definitional unfolding of `Bialgebra.IsPosBraidedSkewPrimitive`. -/
theorem isPosBraidedSkewPrimitive_def (q : k) (κ bPos : A) :
    IsPosBraidedSkewPrimitive q κ bPos =
      (κ * bPos = q ^ 2 • (bPos * κ) ∧ Coalgebra.comul κ = κ ⊗ₜ[k] κ ∧
        Coalgebra.counit (R := k) κ = 1 ∧ Coalgebra.comul bPos = κ ⊗ₜ[k] bPos + bPos ⊗ₜ[k] 1 ∧
        Coalgebra.counit (R := k) bPos = 0) := rfl

/-- Characterization of `Bialgebra.IsPosBraidedSkewPrimitive` by its five defining equations. -/
@[simp, grind =] theorem isPosBraidedSkewPrimitive_iff (q : k) (κ bPos : A) :
    IsPosBraidedSkewPrimitive q κ bPos ↔
      κ * bPos = q ^ 2 • (bPos * κ) ∧ Coalgebra.comul κ = κ ⊗ₜ[k] κ ∧
        Coalgebra.counit (R := k) κ = 1 ∧ Coalgebra.comul bPos = κ ⊗ₜ[k] bPos + bPos ⊗ₜ[k] 1 ∧
        Coalgebra.counit (R := k) bPos = 0 := Iff.rfl

/-- Commutation relation $\kappa b_+ = q^2 \cdot (b_+ \kappa)$ of a positive $q$-braided pair. -/
theorem IsPosBraidedSkewPrimitive.comm {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) : κ * bPos = q ^ 2 • (bPos * κ) := h.1

/-- Group-like coproduct $\Delta(\kappa) = \kappa \otimes \kappa$ of a positive $q$-braided pair. -/
theorem IsPosBraidedSkewPrimitive.comul_left {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) : Coalgebra.comul (R := k) κ = κ ⊗ₜ[k] κ := h.2.1

/-- Group-like counit $\varepsilon(\kappa) = 1$ of a positive $q$-braided pair. -/
theorem IsPosBraidedSkewPrimitive.counit_left {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) : Coalgebra.counit (R := k) κ = 1 := h.2.2.1

/-- Skew-primitive coproduct $\Delta(b_+) = \kappa \otimes b_+ + b_+ \otimes 1$. -/
theorem IsPosBraidedSkewPrimitive.comul_right {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) :
    Coalgebra.comul (R := k) bPos = κ ⊗ₜ[k] bPos + bPos ⊗ₜ[k] 1 := h.2.2.2.1

/-- Counit $\varepsilon(b_+) = 0$ of the raising generator in a positive $q$-braided pair. -/
theorem IsPosBraidedSkewPrimitive.counit_right {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) : Coalgebra.counit (R := k) bPos = 0 := h.2.2.2.2

/-- The Cartan element $\kappa$ of a positive $q$-braided skew-primitive pair is group-like. -/
theorem IsPosBraidedSkewPrimitive.isGroupLikeElem {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) : IsGroupLikeElem k κ := ⟨h.counit_left, h.comul_left⟩

/-- The raising generator $b_+$ of a positive $q$-braided skew-primitive pair is
$(\kappa, 1)$-skew-primitive. -/
theorem IsPosBraidedSkewPrimitive.isSkewPrimitiveElem {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) : Coalgebra.IsSkewPrimitiveElem k κ 1 bPos :=
  ⟨h.counit_right, h.comul_right⟩

/-- Characterization of positive $q$-braided skew-primitive generator pairs via `IsGroupLikeElem`
and `Coalgebra.IsSkewPrimitiveElem`. -/
theorem isPosBraidedSkewPrimitive_iff_isSkewPrimitiveElem (q : k) (κ bPos : A) :
    IsPosBraidedSkewPrimitive q κ bPos ↔
      κ * bPos = q ^ 2 • (bPos * κ) ∧
        IsGroupLikeElem k κ ∧ Coalgebra.IsSkewPrimitiveElem k κ 1 bPos := by
  rw [isPosBraidedSkewPrimitive_iff, isGroupLikeElem_iff, Coalgebra.isSkewPrimitiveElem_iff]; tauto

/-- At $q = 1$ and $\kappa = 1$, `(1, bPos)` is positive $1$-braided skew-primitive iff `bPos` is
primitive (`Bialgebra.IsPrimitiveElem`). -/
theorem isPosBraidedSkewPrimitive_one_left_iff (bPos : A) :
    IsPosBraidedSkewPrimitive (1 : k) (1 : A) bPos ↔ IsPrimitiveElem k bPos := by
  rw [isPosBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by simp, IsGroupLikeElem.one, h⟩⟩

/-- In any $k$-bialgebra $A$, $(1, 0)$ is a positive $q$-braided skew-primitive pair. -/
theorem isPosBraidedSkewPrimitive_one_zero (q : k) :
    IsPosBraidedSkewPrimitive q (1 : A) (0 : A) := by
  rw [isPosBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
  exact ⟨by simp, IsGroupLikeElem.one, Coalgebra.IsSkewPrimitiveElem.zero⟩

/-- Over any nontrivial commutative semiring $k$, $(0, 0)$ is not positive $q$-braided
skew-primitive. -/
theorem not_isPosBraidedSkewPrimitive_zero [Nontrivial k] (q : k) :
    ¬ IsPosBraidedSkewPrimitive q (0 : A) (0 : A) := fun h ↦ h.isGroupLikeElem.ne_zero rfl

end PosBraidedSkewPrimitive

/-- Positive witness on $\mathbb{Q}$: $(1, 0)$ is positive $q$-braided skew-primitive. -/
theorem isPosBraidedSkewPrimitive_one_zero_rat (q : ℚ) :
    IsPosBraidedSkewPrimitive q (1 : ℚ) (0 : ℚ) := isPosBraidedSkewPrimitive_one_zero q

/-- Negative witness on $\mathbb{Q}$: $(0, 0)$ is not positive $q$-braided skew-primitive. -/
theorem not_isPosBraidedSkewPrimitive_zero_rat (q : ℚ) :
    ¬ IsPosBraidedSkewPrimitive q (0 : ℚ) (0 : ℚ) := not_isPosBraidedSkewPrimitive_zero q

section NegBraidedSkewPrimitive

variable {k B : Type*} [CommSemiring k] [Semiring B] [Bialgebra k B]

/-- A pair $(\lambda, b_-) \in B \times B$ in a $k$-bialgebra $B$ is a negative $q$-braided
skew-primitive generator pair if $b_- \lambda = q^2 \cdot (\lambda b_-)$, $\lambda$ is group-like,
and $b_-$ is $(1, \lambda)$-skew-primitive. -/
def IsNegBraidedSkewPrimitive (q : k) (lam bNeg : B) : Prop :=
  bNeg * lam = q ^ 2 • (lam * bNeg) ∧ Coalgebra.comul lam = lam ⊗ₜ[k] lam ∧
    Coalgebra.counit (R := k) lam = 1 ∧ Coalgebra.comul bNeg = 1 ⊗ₜ[k] bNeg + bNeg ⊗ₜ[k] lam ∧
    Coalgebra.counit (R := k) bNeg = 0

/-- Definitional unfolding of `Bialgebra.IsNegBraidedSkewPrimitive`. -/
theorem isNegBraidedSkewPrimitive_def (q : k) (lam bNeg : B) :
    IsNegBraidedSkewPrimitive q lam bNeg =
      (bNeg * lam = q ^ 2 • (lam * bNeg) ∧ Coalgebra.comul lam = lam ⊗ₜ[k] lam ∧
        Coalgebra.counit (R := k) lam = 1 ∧ Coalgebra.comul bNeg = 1 ⊗ₜ[k] bNeg + bNeg ⊗ₜ[k] lam ∧
        Coalgebra.counit (R := k) bNeg = 0) := rfl

/-- Characterization of `Bialgebra.IsNegBraidedSkewPrimitive` by its five defining equations. -/
@[simp, grind =] theorem isNegBraidedSkewPrimitive_iff (q : k) (lam bNeg : B) :
    IsNegBraidedSkewPrimitive q lam bNeg ↔
      bNeg * lam = q ^ 2 • (lam * bNeg) ∧ Coalgebra.comul lam = lam ⊗ₜ[k] lam ∧
        Coalgebra.counit (R := k) lam = 1 ∧ Coalgebra.comul bNeg = 1 ⊗ₜ[k] bNeg + bNeg ⊗ₜ[k] lam ∧
        Coalgebra.counit (R := k) bNeg = 0 := Iff.rfl

/-- Commutation relation $b_- \lambda = q^2 \cdot (\lambda b_-)$ of a negative $q$-braided pair. -/
theorem IsNegBraidedSkewPrimitive.comm {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) : bNeg * lam = q ^ 2 • (lam * bNeg) := h.1

/-- Group-like coproduct $\Delta(\lambda) = \lambda \otimes \lambda$ of a negative $q$-braided
pair. -/
theorem IsNegBraidedSkewPrimitive.comul_left {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) :
    Coalgebra.comul (R := k) lam = lam ⊗ₜ[k] lam := h.2.1

/-- Group-like counit $\varepsilon(\lambda) = 1$ of a negative $q$-braided pair. -/
theorem IsNegBraidedSkewPrimitive.counit_left {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) : Coalgebra.counit (R := k) lam = 1 := h.2.2.1

/-- Skew-primitive coproduct $\Delta(b_-) = 1 \otimes b_- + b_- \otimes \lambda$. -/
theorem IsNegBraidedSkewPrimitive.comul_right {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) :
    Coalgebra.comul (R := k) bNeg = 1 ⊗ₜ[k] bNeg + bNeg ⊗ₜ[k] lam := h.2.2.2.1

/-- Counit $\varepsilon(b_-) = 0$ of the lowering generator in a negative $q$-braided pair. -/
theorem IsNegBraidedSkewPrimitive.counit_right {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) : Coalgebra.counit (R := k) bNeg = 0 := h.2.2.2.2

/-- The Cartan element $\lambda$ of a negative $q$-braided skew-primitive pair is group-like. -/
theorem IsNegBraidedSkewPrimitive.isGroupLikeElem {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) : IsGroupLikeElem k lam :=
  ⟨h.counit_left, h.comul_left⟩

/-- The lowering generator $b_-$ of a negative $q$-braided skew-primitive pair is
$(1, \lambda)$-skew-primitive. -/
theorem IsNegBraidedSkewPrimitive.isSkewPrimitiveElem {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) : Coalgebra.IsSkewPrimitiveElem k 1 lam bNeg :=
  ⟨h.counit_right, h.comul_right⟩

/-- Characterization of negative $q$-braided skew-primitive generator pairs via `IsGroupLikeElem`
and `Coalgebra.IsSkewPrimitiveElem`. -/
theorem isNegBraidedSkewPrimitive_iff_isSkewPrimitiveElem (q : k) (lam bNeg : B) :
    IsNegBraidedSkewPrimitive q lam bNeg ↔
      bNeg * lam = q ^ 2 • (lam * bNeg) ∧
        IsGroupLikeElem k lam ∧ Coalgebra.IsSkewPrimitiveElem k 1 lam bNeg := by
  rw [isNegBraidedSkewPrimitive_iff, isGroupLikeElem_iff, Coalgebra.isSkewPrimitiveElem_iff]; tauto

/-- At $q = 1$ and $\lambda = 1$, `(1, bNeg)` is negative $1$-braided skew-primitive iff `bNeg` is
primitive (`Bialgebra.IsPrimitiveElem`). -/
theorem isNegBraidedSkewPrimitive_one_left_iff (bNeg : B) :
    IsNegBraidedSkewPrimitive (1 : k) (1 : B) bNeg ↔ IsPrimitiveElem k bNeg := by
  rw [isNegBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by simp, IsGroupLikeElem.one, h⟩⟩

/-- In any $k$-bialgebra $B$, $(1, 0)$ is a negative $q$-braided skew-primitive pair. -/
theorem isNegBraidedSkewPrimitive_one_zero (q : k) :
    IsNegBraidedSkewPrimitive q (1 : B) (0 : B) := by
  rw [isNegBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
  exact ⟨by simp, IsGroupLikeElem.one, Coalgebra.IsSkewPrimitiveElem.zero⟩

/-- Over any nontrivial commutative semiring $k$, $(0, 0)$ is not negative $q$-braided
skew-primitive. -/
theorem not_isNegBraidedSkewPrimitive_zero [Nontrivial k] (q : k) :
    ¬ IsNegBraidedSkewPrimitive q (0 : B) (0 : B) := fun h ↦ h.isGroupLikeElem.ne_zero rfl

end NegBraidedSkewPrimitive

/-- Positive witness on $\mathbb{Q}$: $(1, 0)$ is negative $q$-braided skew-primitive. -/
theorem isNegBraidedSkewPrimitive_one_zero_rat (q : ℚ) :
    IsNegBraidedSkewPrimitive q (1 : ℚ) (0 : ℚ) := isNegBraidedSkewPrimitive_one_zero q

/-- Negative witness on $\mathbb{Q}$: $(0, 0)$ is not negative $q$-braided skew-primitive. -/
theorem not_isNegBraidedSkewPrimitive_zero_rat (q : ℚ) :
    ¬ IsNegBraidedSkewPrimitive q (0 : ℚ) (0 : ℚ) := not_isNegBraidedSkewPrimitive_zero q

/-! ### 2. Paired quantum $\mathfrak{sl}_2$ skew-primitive generator tuples -/

section PairedQuantumSl2SkewPrimitive

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

/-- A tuple $(\kappa, b_+, \lambda, b_-) \in A \times A \times B \times B$ is a paired quantum
$\mathfrak{sl}_2$ skew-primitive generator tuple with parameter $q \in k$ under $P : A \to_k B \to_k
k$ if $P$ is a skew bialgebra pairing, $(\kappa, b_+)$ is positive $q$-braided skew-primitive,
$(\lambda, b_-)$ is negative $q$-braided skew-primitive, $P(\kappa^m, b_-) = 0$ for all $m$,
$P(b_+^j, \lambda) = 0$ for all $j \ge 1$, and $P(b_+^{j'}, b_-) = 0$ for all $j' \neq 1$. -/
def IsPairedQuantumSl2SkewPrimitive (P : A →ₗ[k] B →ₗ[k] k) (q : k)
    (κ bPos : A) (lam bNeg : B) : Prop :=
  IsSkewPairing P ∧ IsPosBraidedSkewPrimitive q κ bPos ∧ IsNegBraidedSkewPrimitive q lam bNeg ∧
    (∀ m : ℕ, P (κ ^ m) bNeg = 0) ∧ (∀ j : ℕ, 1 ≤ j → P (bPos ^ j) lam = 0) ∧
    (∀ j' : ℕ, j' ≠ 1 → P (bPos ^ j') bNeg = 0)

/-- Definitional unfolding of `Bialgebra.IsPairedQuantumSl2SkewPrimitive`. -/
theorem isPairedQuantumSl2SkewPrimitive_def (P : A →ₗ[k] B →ₗ[k] k) (q : k)
    (κ bPos : A) (lam bNeg : B) :
    IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg =
      (IsSkewPairing P ∧ IsPosBraidedSkewPrimitive q κ bPos ∧
        IsNegBraidedSkewPrimitive q lam bNeg ∧ (∀ m : ℕ, P (κ ^ m) bNeg = 0) ∧
        (∀ j : ℕ, 1 ≤ j → P (bPos ^ j) lam = 0) ∧
        (∀ j' : ℕ, j' ≠ 1 → P (bPos ^ j') bNeg = 0)) := rfl

/-- Characterization of `Bialgebra.IsPairedQuantumSl2SkewPrimitive` by its defining axioms. -/
@[grind =] theorem isPairedQuantumSl2SkewPrimitive_iff (P : A →ₗ[k] B →ₗ[k] k) (q : k)
    (κ bPos : A) (lam bNeg : B) :
    IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg ↔
      IsSkewPairing P ∧ IsPosBraidedSkewPrimitive q κ bPos ∧
        IsNegBraidedSkewPrimitive q lam bNeg ∧ (∀ m : ℕ, P (κ ^ m) bNeg = 0) ∧
        (∀ j : ℕ, 1 ≤ j → P (bPos ^ j) lam = 0) ∧
        (∀ j' : ℕ, j' ≠ 1 → P (bPos ^ j') bNeg = 0) := Iff.rfl

/-- Underlying skew bialgebra pairing property of a paired quantum $\mathfrak{sl}_2$ tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.isSkewPairing {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg) :
    IsSkewPairing P := h.1

/-- Positive $q$-braided skew-primitive pair $(\kappa, b_+)$ of a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.isPosBraidedSkewPrimitive {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg) :
    IsPosBraidedSkewPrimitive q κ bPos := h.2.1

/-- Negative $q$-braided skew-primitive pair $(\lambda, b_-)$ of a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.isNegBraidedSkewPrimitive {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg) :
    IsNegBraidedSkewPrimitive q lam bNeg := h.2.2.1

/-- Orthogonality $P(\kappa^m, b_-) = 0$ for all $m \in \mathbb{N}$ in a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_pow_bNeg {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (m : ℕ) : P (κ ^ m) bNeg = 0 := h.2.2.2.1 m

/-- Orthogonality $P(b_+^j, \lambda) = 0$ for $j \ge 1$ in a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_bPos_pow_lam {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    {j : ℕ} (hj : 1 ≤ j) : P (bPos ^ j) lam = 0 := h.2.2.2.2.1 j hj

/-- Off-unit orthogonality $P(b_+^{j'}, b_-) = 0$ for $j' \neq 1$ in a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_bPos_pow_bNeg {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    {j' : ℕ} (hj' : j' ≠ 1) : P (bPos ^ j') bNeg = 0 := h.2.2.2.2.2 j' hj'

/-- Generator orthogonality $P(\kappa, b_-) = 0$ in a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_kappa_bNeg {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg) :
    P κ bNeg = 0 := by simpa using h.pair_pow_bNeg 1

/-- Generator orthogonality $P(b_+, \lambda) = 0$ in a paired tuple. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_bPos_lam {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg) :
    P bPos lam = 0 := by simpa using h.pair_bPos_pow_lam (le_refl 1)

/-- Over any commutative semiring $k$, $(1, 0, 1, 0)$ is a paired quantum $\mathfrak{sl}_2$
skew-primitive generator tuple under `LinearMap.mul k k`. -/
theorem isPairedQuantumSl2SkewPrimitive_mul_one_zero (q : k) :
    IsPairedQuantumSl2SkewPrimitive (LinearMap.mul k k) q (1 : k) 0 (1 : k) 0 := by
  refine ⟨isSkewPairing_mul, isPosBraidedSkewPrimitive_one_zero q,
    isNegBraidedSkewPrimitive_one_zero q, fun _ ↦ by simp, fun j hj ↦ ?_, fun j' _ ↦ ?_⟩
  · simp [zero_pow (by omega : j ≠ 0)]
  · rcases eq_or_ne j' 0 with rfl | hj0
    · simp
    · simp [zero_pow hj0]

/-- Over any nontrivial commutative semiring $k$, no tuple is a paired quantum $\mathfrak{sl}_2$
skew-primitive generator tuple under $0 : A \to_k B \to_k k$. -/
theorem not_isPairedQuantumSl2SkewPrimitive_zero [Nontrivial k] (q : k)
    (κ bPos : A) (lam bNeg : B) :
    ¬ IsPairedQuantumSl2SkewPrimitive (0 : A →ₗ[k] B →ₗ[k] k) q κ bPos lam bNeg :=
  fun h ↦ not_isSkewPairing_zero h.isSkewPairing

end PairedQuantumSl2SkewPrimitive

/-- Positive witness on $\mathbb{Q}$: $(1, 0, 1, 0)$ is paired under `LinearMap.mul ℚ ℚ`. -/
theorem isPairedQuantumSl2SkewPrimitive_mul_one_zero_rat (q : ℚ) :
    IsPairedQuantumSl2SkewPrimitive (LinearMap.mul ℚ ℚ) q (1 : ℚ) 0 (1 : ℚ) 0 :=
  isPairedQuantumSl2SkewPrimitive_mul_one_zero q

/-- Negative witness on $\mathbb{Q}$: $(1, 0, 1, 0)$ is not paired under $0$. -/
theorem not_isPairedQuantumSl2SkewPrimitive_zero_rat (q : ℚ) :
    ¬ IsPairedQuantumSl2SkewPrimitive (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) q 1 0 1 0 :=
  not_isPairedQuantumSl2SkewPrimitive_zero q 1 0 1 0

/-! ### 3. Morphism pushforwards, equivalence invariance, and two-generator orthogonality -/

section MorphismInvariance

variable {k A A' B B' : Type*} [CommSemiring k]
  [Semiring A] [Bialgebra k A] [Semiring A'] [Bialgebra k A']
  [Semiring B] [Bialgebra k B] [Semiring B'] [Bialgebra k B']

/-- Every $k$-bialgebra homomorphism pushes forward positive $q$-braided skew-primitive pairs. -/
theorem IsPosBraidedSkewPrimitive.map_bialgHom {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (f : A →ₐc[k] A') :
    IsPosBraidedSkewPrimitive q (f κ) (f bPos) := by
  rw [isPosBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
  refine ⟨?_, h.isGroupLikeElem.map f, ?_⟩
  · rw [← map_mul, h.comm, map_smul, map_mul]
  · simpa only [map_one] using h.isSkewPrimitiveElem.map f

/-- Positive $q$-braided skew-primitive generator pairs are preserved and reflected by
$k$-bialgebra equivalences. -/
@[grind =] theorem isPosBraidedSkewPrimitive_map_iff (eA : A ≃ₐc[k] A') (q : k) (κ bPos : A) :
    IsPosBraidedSkewPrimitive q (eA κ) (eA bPos) ↔ IsPosBraidedSkewPrimitive q κ bPos :=
  ⟨fun h ↦ by simpa using h.map_bialgHom (eA.symm : A' →ₐc[k] A),
   fun h ↦ h.map_bialgHom (eA : A →ₐc[k] A')⟩

/-- Every $k$-bialgebra homomorphism pushes forward negative $q$-braided skew-primitive pairs. -/
theorem IsNegBraidedSkewPrimitive.map_bialgHom {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (g : B →ₐc[k] B') :
    IsNegBraidedSkewPrimitive q (g lam) (g bNeg) := by
  rw [isNegBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
  refine ⟨?_, h.isGroupLikeElem.map g, ?_⟩
  · rw [← map_mul, h.comm, map_smul, map_mul]
  · simpa only [map_one] using h.isSkewPrimitiveElem.map g

/-- Negative $q$-braided skew-primitive generator pairs are preserved and reflected by
$k$-bialgebra equivalences. -/
@[grind =] theorem isNegBraidedSkewPrimitive_map_iff (eB : B ≃ₐc[k] B') (q : k)
    (lam bNeg : B) :
    IsNegBraidedSkewPrimitive q (eB lam) (eB bNeg) ↔ IsNegBraidedSkewPrimitive q lam bNeg :=
  ⟨fun h ↦ by simpa using h.map_bialgHom (eB.symm : B' →ₐc[k] B),
   fun h ↦ h.map_bialgHom (eB : B →ₐc[k] B')⟩

/-- Invariance of `Bialgebra.IsPairedQuantumSl2SkewPrimitive` under pullback along $k$-bialgebra
equivalences $e_A : A \simeq_{\mathrm{bialg}} A'$ and $e_B : B \simeq_{\mathrm{bialg}} B'$. -/
theorem isPairedQuantumSl2SkewPrimitive_comp_iff (eA : A ≃ₐc[k] A') (eB : B ≃ₐc[k] B')
    (P' : A' →ₗ[k] B' →ₗ[k] k) (q : k) (κ bPos : A) (lam bNeg : B) :
    IsPairedQuantumSl2SkewPrimitive
        ((P'.comp (eA : A →ₐc[k] A').toAlgHom.toLinearMap).compl₂
          (eB : B →ₐc[k] B').toAlgHom.toLinearMap) q κ bPos lam bNeg ↔
      IsPairedQuantumSl2SkewPrimitive P' q (eA κ) (eA bPos) (eB lam) (eB bNeg) := by
  rw [isPairedQuantumSl2SkewPrimitive_iff, isPairedQuantumSl2SkewPrimitive_iff,
    isSkewPairing_comp_iff eA eB P', isPosBraidedSkewPrimitive_map_iff,
    isNegBraidedSkewPrimitive_map_iff]
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    BialgHom.coe_toAlgHom, BialgEquiv.coe_toBialgHom, map_pow]

end MorphismInvariance

section TwoGeneratorOrthogonality

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

private lemma pair_mul_left_bNeg {P : A →ₗ[k] B →ₗ[k] k} (hP : IsSkewPairing P)
    {q : k} {lam bNeg : B} (hneg : IsNegBraidedSkewPrimitive q lam bNeg) (a₁ a₂ : A) :
    P (a₁ * a₂) bNeg = P a₁ bNeg * Coalgebra.counit (R := k) a₂ + P a₁ lam * P a₂ bNeg := by
  rw [hP.pair_mul_left, Coalgebra.comulOp_apply, hneg.comul_right, map_add,
    _root_.TensorProduct.comm_tmul, _root_.TensorProduct.comm_tmul, map_add,
    tensorPairing_tmul, tensorPairing_tmul, hP.pair_one_right]

/-- Two-generator orthogonality criterion: given a skew bialgebra pairing $P$, a positive
$q$-braided skew-primitive pair $(\kappa, b_+)$, and a negative $q$-braided skew-primitive pair
$(\lambda, b_-)$, $(\kappa, b_+, \lambda, b_-)$ is a paired quantum $\mathfrak{sl}_2$
skew-primitive generator tuple under $P$ iff $P(\kappa, b_-) = 0$ and $P(b_+, \lambda) = 0$. -/
theorem isPairedQuantumSl2SkewPrimitive_iff_two_orth {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (hP : IsSkewPairing P)
    (hpos : IsPosBraidedSkewPrimitive q κ bPos) (hneg : IsNegBraidedSkewPrimitive q lam bNeg) :
    IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg ↔ P κ bNeg = 0 ∧ P bPos lam = 0 := by
  refine ⟨fun h ↦ ⟨h.pair_kappa_bNeg, h.pair_bPos_lam⟩, fun ⟨hκb, hblam⟩ ↦ ?_⟩
  refine ⟨hP, hpos, hneg, ?_, ?_, ?_⟩
  · intro m
    induction m with
    | zero => rw [pow_zero, hP.pair_one_left, hneg.counit_right]
    | succ m ih =>
      rw [pow_succ', pair_mul_left_bNeg hP hneg, hκb, zero_mul, ih, mul_zero, add_zero]
  · intro j hj
    rw [hP.pair_pow_left_of_isGroupLikeElem hneg.isGroupLikeElem, hblam,
      zero_pow (by omega : j ≠ 0)]
  · intro j' hj'
    cases j' with
    | zero => rw [pow_zero, hP.pair_one_left, hneg.counit_right]
    | succ k' =>
      cases k' with
      | zero => exact absurd rfl hj'
      | succ n =>
        rw [pow_succ' bPos (n + 1), pair_mul_left_bNeg hP hneg, Bialgebra.counit_pow,
          hpos.counit_right, zero_pow (Nat.succ_ne_zero n), mul_zero, hblam, zero_mul, add_zero]

end TwoGeneratorOrthogonality

/-! ### 4. Power commutation and coproduct formulas -/

section PosPowerRules

variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]

/-- In a positive $q$-braided skew-primitive pair $(\kappa, b_+)$,
$\kappa^m b_+^n = (q^2)^{m n} \cdot (b_+^n \kappa^m)$ for all $m, n \in \mathbb{N}$. -/
theorem IsPosBraidedSkewPrimitive.pow_mul_pow {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (m n : ℕ) :
    κ ^ m * bPos ^ n = (q ^ 2) ^ (m * n) • (bPos ^ n * κ ^ m) :=
  pow_mul_pow_of_qCommute h.comm m n

/-- Ordered monomial multiplication rule
$(b_+^n \kappa^m)(b_+^{n'} \kappa^{m'}) = (q^2)^{m n'} \cdot (b_+^{n+n'} \kappa^{m+m'})$. -/
theorem IsPosBraidedSkewPrimitive.pow_mul_mul_pow_mul {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (n m n' m' : ℕ) :
    (bPos ^ n * κ ^ m) * (bPos ^ n' * κ ^ m') =
      (q ^ 2) ^ (m * n') • (bPos ^ (n + n') * κ ^ (m + m')) := by
  calc (bPos ^ n * κ ^ m) * (bPos ^ n' * κ ^ m')
      = bPos ^ n * ((κ ^ m * bPos ^ n') * κ ^ m') := by simp only [mul_assoc]
    _ = (q ^ 2) ^ (m * n') • (bPos ^ (n + n') * κ ^ (m + m')) := by
        rw [h.pow_mul_pow m n', smul_mul_assoc, mul_smul_comm]; simp only [pow_add, mul_assoc]

/-- Coproduct $\Delta(\kappa^m) = \kappa^m \otimes \kappa^m$ of Cartan powers. -/
theorem IsPosBraidedSkewPrimitive.comul_pow_left {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (m : ℕ) :
    Coalgebra.comul (R := k) (κ ^ m) = (κ ^ m) ⊗ₜ[k] (κ ^ m) :=
  (h.isGroupLikeElem.pow (n := m)).comul_eq_tmul_self

/-- Counit $\varepsilon(\kappa^m) = 1$ of Cartan powers. -/
theorem IsPosBraidedSkewPrimitive.counit_pow_left {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (m : ℕ) :
    Coalgebra.counit (R := k) (κ ^ m) = 1 := (h.isGroupLikeElem.pow (n := m)).counit_eq_one

/-- Counit $\varepsilon(b_+^n) = \delta_{n, 0}$ of raising powers. -/
theorem IsPosBraidedSkewPrimitive.counit_pow_right {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (n : ℕ) :
    Coalgebra.counit (R := k) (bPos ^ n) = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Bialgebra.counit_pow, h.counit_right, zero_pow hn, hn]

/-- Counit $\varepsilon(b_+^n \kappa^m) = \delta_{n, 0}$ of ordered positive monomials. -/
theorem IsPosBraidedSkewPrimitive.counit_pow_mul_pow {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (n m : ℕ) :
    Coalgebra.counit (R := k) (bPos ^ n * κ ^ m) = if n = 0 then 1 else 0 := by
  rw [Bialgebra.counit_mul, h.counit_pow_right n, h.counit_pow_left m, mul_one]

/-- Gaussian $q^2$-binomial power coproduct formula
$\Delta(b_+^n) = \sum_{j=0}^n \binom{n}{j}_{q^2} \cdot ((b_+^j \kappa^{n-j}) \otimes b_+^{n-j})$. -/
theorem IsPosBraidedSkewPrimitive.comul_pow_right {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (n : ℕ) :
    Coalgebra.comul (R := k) (bPos ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        qBinom (q ^ 2) n j • ((bPos ^ j * κ ^ (n - j)) ⊗ₜ[k] (bPos ^ (n - j))) := by
  have hcomm : ((κ ⊗ₜ[k] bPos : A ⊗[k] A) * (bPos ⊗ₜ[k] 1)) =
      (q ^ 2) • ((bPos ⊗ₜ[k] 1 : A ⊗[k] A) * (κ ⊗ₜ[k] bPos)) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, h.comm, TensorProduct.smul_tmul']
  rw [Bialgebra.comul_pow, h.comul_right, add_comm, add_pow_of_qCommute hcomm n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

/-- Gaussian $q^2$-binomial coproduct formula for ordered positive monomials $b_+^n \kappa^m$. -/
theorem IsPosBraidedSkewPrimitive.comul_pow_mul_pow {q : k} {κ bPos : A}
    (h : IsPosBraidedSkewPrimitive q κ bPos) (n m : ℕ) :
    Coalgebra.comul (R := k) (bPos ^ n * κ ^ m) =
      ∑ j ∈ Finset.range (n + 1),
        qBinom (q ^ 2) n j • ((bPos ^ j * κ ^ (n - j + m)) ⊗ₜ[k] (bPos ^ (n - j) * κ ^ m)) := by
  rw [Bialgebra.comul_mul, h.comul_pow_right n, h.comul_pow_left m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc (bPos ^ j), ← pow_add]

end PosPowerRules

section NegPowerRules

variable {k B : Type*} [CommSemiring k] [Semiring B] [Bialgebra k B]

/-- In a negative $q$-braided skew-primitive pair $(\lambda, b_-)$,
$b_-^n \lambda^m = (q^2)^{n m} \cdot (\lambda^m b_-^n)$ for all $n, m \in \mathbb{N}$. -/
theorem IsNegBraidedSkewPrimitive.pow_mul_pow {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (n m : ℕ) :
    bNeg ^ n * lam ^ m = (q ^ 2) ^ (n * m) • (lam ^ m * bNeg ^ n) :=
  pow_mul_pow_of_qCommute h.comm n m

/-- Ordered monomial multiplication rule
$(\lambda^m b_-^n)(\lambda^{m'} b_-^{n'}) = (q^2)^{n m'} \cdot (\lambda^{m+m'} b_-^{n+n'})$. -/
theorem IsNegBraidedSkewPrimitive.pow_mul_mul_pow_mul {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (m n m' n' : ℕ) :
    (lam ^ m * bNeg ^ n) * (lam ^ m' * bNeg ^ n') =
      (q ^ 2) ^ (n * m') • (lam ^ (m + m') * bNeg ^ (n + n')) := by
  calc (lam ^ m * bNeg ^ n) * (lam ^ m' * bNeg ^ n')
      = lam ^ m * ((bNeg ^ n * lam ^ m') * bNeg ^ n') := by simp only [mul_assoc]
    _ = (q ^ 2) ^ (n * m') • (lam ^ (m + m') * bNeg ^ (n + n')) := by
        rw [h.pow_mul_pow n m', smul_mul_assoc, mul_smul_comm]; simp only [pow_add, mul_assoc]

/-- Coproduct $\Delta(\lambda^m) = \lambda^m \otimes \lambda^m$ of negative Cartan powers. -/
theorem IsNegBraidedSkewPrimitive.comul_pow_left {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (m : ℕ) :
    Coalgebra.comul (R := k) (lam ^ m) = (lam ^ m) ⊗ₜ[k] (lam ^ m) :=
  (h.isGroupLikeElem.pow (n := m)).comul_eq_tmul_self

/-- Counit $\varepsilon(\lambda^m) = 1$ of negative Cartan powers. -/
theorem IsNegBraidedSkewPrimitive.counit_pow_left {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (m : ℕ) :
    Coalgebra.counit (R := k) (lam ^ m) = 1 := (h.isGroupLikeElem.pow (n := m)).counit_eq_one

/-- Counit $\varepsilon(b_-^n) = \delta_{n, 0}$ of lowering powers. -/
theorem IsNegBraidedSkewPrimitive.counit_pow_right {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (n : ℕ) :
    Coalgebra.counit (R := k) (bNeg ^ n) = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Bialgebra.counit_pow, h.counit_right, zero_pow hn, hn]

/-- Counit $\varepsilon(\lambda^m b_-^n) = \delta_{n, 0}$ of ordered negative monomials. -/
theorem IsNegBraidedSkewPrimitive.counit_pow_mul_pow {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (m n : ℕ) :
    Coalgebra.counit (R := k) (lam ^ m * bNeg ^ n) = if n = 0 then 1 else 0 := by
  rw [Bialgebra.counit_mul, h.counit_pow_left m, h.counit_pow_right n, one_mul]

/-- Gaussian $q^2$-binomial power coproduct formula
$\Delta(b_-^n) = \sum_{j=0}^n \binom{n}{j}_{q^2} \cdot (b_-^j \otimes (\lambda^j b_-^{n-j}))$. -/
theorem IsNegBraidedSkewPrimitive.comul_pow_right {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (n : ℕ) :
    Coalgebra.comul (R := k) (bNeg ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        qBinom (q ^ 2) n j • ((bNeg ^ j) ⊗ₜ[k] (lam ^ j * bNeg ^ (n - j))) := by
  have hcomm : (((1 : B) ⊗ₜ[k] bNeg) * (bNeg ⊗ₜ[k] lam)) =
      (q ^ 2) • ((bNeg ⊗ₜ[k] lam : B ⊗[k] B) * (1 ⊗ₜ[k] bNeg)) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, h.comm, TensorProduct.tmul_smul]
  rw [Bialgebra.comul_pow, h.comul_right, add_comm, add_pow_of_qCommute hcomm n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

/-- Gaussian $q^2$-binomial coproduct formula for ordered negative monomials $\lambda^m b_-^n$. -/
theorem IsNegBraidedSkewPrimitive.comul_pow_mul_pow {q : k} {lam bNeg : B}
    (h : IsNegBraidedSkewPrimitive q lam bNeg) (m n : ℕ) :
    Coalgebra.comul (R := k) (lam ^ m * bNeg ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        qBinom (q ^ 2) n j • ((lam ^ m * bNeg ^ j) ⊗ₜ[k] (lam ^ (m + j) * bNeg ^ (n - j))) := by
  rw [Bialgebra.comul_mul, h.comul_pow_left m, h.comul_pow_right n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc (lam ^ m), ← pow_add]

end NegPowerRules

/-! ### 5. Quantum $\mathfrak{sl}_2$ power pairings, linear independence, and $1$D subspaces -/

section PairedPowerPairings

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

/-- Pairing $b_+^n \kappa^m$ against $\lambda$ yields $\delta_{n, 0} P(\kappa, \lambda)^m$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_pow_mul_pow_lam {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (n m : ℕ) : P (bPos ^ n * κ ^ m) lam = if n = 0 then P κ lam ^ m else 0 := by
  rw [h.isSkewPairing.pair_mul_left_of_comul_eq_tmul h.isNegBraidedSkewPrimitive.comul_left,
    h.isSkewPairing.pair_pow_left_of_isGroupLikeElem h.isNegBraidedSkewPrimitive.isGroupLikeElem κ]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [h.isSkewPairing.pair_one_left, h.isNegBraidedSkewPrimitive.counit_left]
  · simp [h.pair_bPos_pow_lam (Nat.pos_of_ne_zero hn), hn]

/-- Right multiplication by $\kappa^m$ leaves pairings against $b_-$ unchanged:
$P(b_+^n \kappa^m, b_-) = P(b_+^n, b_-)$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_pow_mul_pow_bNeg {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (n m : ℕ) : P (bPos ^ n * κ ^ m) bNeg = P (bPos ^ n) bNeg := by
  rw [pair_mul_left_bNeg h.isSkewPairing h.isNegBraidedSkewPrimitive,
    h.isPosBraidedSkewPrimitive.counit_pow_left m, mul_one, h.pair_pow_bNeg m, mul_zero, add_zero]

/-- Step recurrence
$P(b_+^{n+1}, b_-^{m+1}) = \binom{n+1}{1}_{q^2} P(b_+, b_-) P(b_+^n, b_-^m)$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_bPos_pow_succ_bNeg_pow_succ {P : A →ₗ[k] B →ₗ[k] k}
    {q : k} {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (n m : ℕ) : P (bPos ^ (n + 1)) (bNeg ^ (m + 1)) =
      qBinom (q ^ 2) (n + 1) 1 * P bPos bNeg * P (bPos ^ n) (bNeg ^ m) := by
  rw [pow_succ' bNeg m, h.isSkewPairing.pair_mul_right,
    h.isPosBraidedSkewPrimitive.comul_pow_right (n + 1), map_sum, LinearMap.sum_apply]
  have hmem : (1 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  refine (Finset.sum_eq_single 1 ?_ (fun hnot ↦ absurd hmem hnot)).trans ?_
  · intro j _ hj1
    rw [map_smul, LinearMap.smul_apply, tensorPairing_tmul, h.pair_pow_mul_pow_bNeg,
      h.pair_bPos_pow_bNeg hj1, zero_mul, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, tensorPairing_tmul, h.pair_pow_mul_pow_bNeg,
      pow_one, Nat.add_sub_cancel, smul_eq_mul, mul_assoc]

/-- Diagonal step recurrence
$P(b_+^{n+1}, b_-^{n+1}) = \binom{n+1}{1}_{q^2} P(b_+, b_-) P(b_+^n, b_-^n)$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_pow_succ_self {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (n : ℕ) : P (bPos ^ (n + 1)) (bNeg ^ (n + 1)) =
      qBinom (q ^ 2) (n + 1) 1 * P bPos bNeg * P (bPos ^ n) (bNeg ^ n) :=
  h.pair_bPos_pow_succ_bNeg_pow_succ n n

/-- Closed-form power pairing formula
$P(b_+^n, b_-^m) = \delta_{n, m} [n]_{q^2}! \, P(b_+, b_-)^n$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_bPos_pow_bNeg_pow {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (n m : ℕ) :
    P (bPos ^ n) (bNeg ^ m) =
      if n = m then QAnalogue.qFactorial (q ^ 2) n * P bPos bNeg ^ n else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [h.isSkewPairing.pair_one_left]
    | succ m =>
      rw [pow_zero,
        h.isSkewPairing.pair_pow_right_of_isGroupLikeElem IsGroupLikeElem.one bNeg (m + 1),
        h.isSkewPairing.pair_one_left, h.isNegBraidedSkewPrimitive.counit_right]
      simp [zero_pow (Nat.succ_ne_zero m)]
  | succ n ih =>
    cases m with
    | zero =>
      rw [pow_zero, h.isSkewPairing.pair_one_right,
        h.isPosBraidedSkewPrimitive.counit_pow_right (n + 1)]; simp
    | succ m =>
      rw [h.pair_bPos_pow_succ_bNeg_pow_succ n m, ih m]
      rcases eq_or_ne n m with rfl | hnm
      · simp only [↓reduceIte, QAnalogue.qFactorial_succ_eq_qBinom_mul, pow_succ']; ac_rfl
      · simp [hnm]

/-- Diagonal Gaussian $q^2$-factorial pairing identity
$P(b_+^n, b_-^n) = [n]_{q^2}! \, P(b_+, b_-)^n$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_pow_self {P : A →ₗ[k] B →ₗ[k] k} {q : k}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (n : ℕ) : P (bPos ^ n) (bNeg ^ n) = QAnalogue.qFactorial (q ^ 2) n * P bPos bNeg ^ n := by
  simp [h.pair_bPos_pow_bNeg_pow]

end PairedPowerPairings

section PairPowNeZero

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Module k A] [Semiring B] [Module k B]

/-- If $P(b_+^n, b_-^n) \neq 0$ under $P : A \to_k B \to_k k$, then $b_+^n \neq 0$. -/
theorem pow_ne_zero_left_of_pair_ne_zero (P : A →ₗ[k] B →ₗ[k] k) {bPos : A} {bNeg : B} {n : ℕ}
    (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) : bPos ^ n ≠ 0 := by
  intro h0; rw [h0, map_zero, LinearMap.zero_apply] at hne; exact hne rfl

/-- If $P(b_+^n, b_-^n) \neq 0$ under $P : A \to_k B \to_k k$, then $b_-^n \neq 0$. -/
theorem pow_ne_zero_right_of_pair_ne_zero (P : A →ₗ[k] B →ₗ[k] k) {bPos : A} {bNeg : B} {n : ℕ}
    (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) : bNeg ^ n ≠ 0 := by
  intro h0; rw [h0, map_zero] at hne; exact hne rfl

end PairPowNeZero

section PairedPowerNeZero

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

/-- Over $k$ without nonzero zero divisors, $[n]_{q^2}! \neq 0$ and $P(b_+, b_-) \neq 0$ imply
$P(b_+^n, b_-^n) \neq 0$. -/
theorem IsPairedQuantumSl2SkewPrimitive.pair_pow_self_ne_zero [NoZeroDivisors k]
    {P : A →ₗ[k] B →ₗ[k] k} {q : k} {κ bPos : A} {lam bNeg : B} {n : ℕ}
    (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (hq : QAnalogue.qFactorial (q ^ 2) n ≠ 0) (hp : P bPos bNeg ≠ 0) :
    P (bPos ^ n) (bNeg ^ n) ≠ 0 := by
  rw [h.pair_pow_self]; exact mul_ne_zero hq (pow_ne_zero n hp)

/-- Over $k$ without nonzero zero divisors, $[n]_{q^2}! \neq 0$ and $P(b_+, b_-) \neq 0$ imply
$b_+^n \neq 0$. -/
theorem IsPairedQuantumSl2SkewPrimitive.bPos_pow_ne_zero [NoZeroDivisors k]
    {P : A →ₗ[k] B →ₗ[k] k} {q : k} {κ bPos : A} {lam bNeg : B} {n : ℕ}
    (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (hq : QAnalogue.qFactorial (q ^ 2) n ≠ 0) (hp : P bPos bNeg ≠ 0) : bPos ^ n ≠ 0 :=
  pow_ne_zero_left_of_pair_ne_zero P (h.pair_pow_self_ne_zero hq hp)

/-- Over $k$ without nonzero zero divisors, $[n]_{q^2}! \neq 0$ and $P(b_+, b_-) \neq 0$ imply
$b_-^n \neq 0$. -/
theorem IsPairedQuantumSl2SkewPrimitive.bNeg_pow_ne_zero [NoZeroDivisors k]
    {P : A →ₗ[k] B →ₗ[k] k} {q : k} {κ bPos : A} {lam bNeg : B} {n : ℕ}
    (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (hq : QAnalogue.qFactorial (q ^ 2) n ≠ 0) (hp : P bPos bNeg ≠ 0) : bNeg ^ n ≠ 0 :=
  pow_ne_zero_right_of_pair_ne_zero P (h.pair_pow_self_ne_zero hq hp)

end PairedPowerNeZero

section DomainLinearIndependence

variable {R A B : Type*} [CommRing R] [NoZeroDivisors R]
  [Ring A] [Bialgebra R A] [Ring B] [Bialgebra R B]

/-- Over a commutative ring $R$ without nonzero zero divisors, if $[n]_{q^2}! \neq 0$ for all $n$
and $P(b_+, b_-) \neq 0$, then $(b_+^n)_{n \in \mathbb{N}}$ is $R$-linearly independent in $A$. -/
theorem IsPairedQuantumSl2SkewPrimitive.linearIndependent_bPos_pow {P : A →ₗ[R] B →ₗ[R] R} {q : R}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (hq : ∀ n : ℕ, QAnalogue.qFactorial (q ^ 2) n ≠ 0) (hp : P bPos bNeg ≠ 0) :
    LinearIndependent R (fun n : ℕ ↦ bPos ^ n) :=
  linearIndependent_left_of_pair_eq_zero P (v := fun n : ℕ ↦ bNeg ^ n)
    (fun i j hij ↦ by simp [h.pair_bPos_pow_bNeg_pow, hij])
    (fun i ↦ mul_left_injective₀ (h.pair_pow_self_ne_zero (hq i) hp))

/-- Over a commutative ring $R$ without nonzero zero divisors, if $[n]_{q^2}! \neq 0$ for all $n$
and $P(b_+, b_-) \neq 0$, then $(b_-^n)_{n \in \mathbb{N}}$ is $R$-linearly independent in $B$. -/
theorem IsPairedQuantumSl2SkewPrimitive.linearIndependent_bNeg_pow {P : A →ₗ[R] B →ₗ[R] R} {q : R}
    {κ bPos : A} {lam bNeg : B} (h : IsPairedQuantumSl2SkewPrimitive P q κ bPos lam bNeg)
    (hq : ∀ n : ℕ, QAnalogue.qFactorial (q ^ 2) n ≠ 0) (hp : P bPos bNeg ≠ 0) :
    LinearIndependent R (fun n : ℕ ↦ bNeg ^ n) :=
  linearIndependent_right_of_pair_eq_zero P (u := fun n : ℕ ↦ bPos ^ n)
    (fun i j hij ↦ by simp [h.pair_bPos_pow_bNeg_pow, hij])
    (fun i ↦ mul_left_injective₀ (h.pair_pow_self_ne_zero (hq i) hp))

end DomainLinearIndependence

section FieldOneDimSubspace

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- Over a field $K$, if $P(b_+^n, b_-^n) \neq 0$ and $V \le A$ is a $1$-dimensional $K$-subspace
containing $b_+^n$, then $b_+^n$ spans $V$ over $K$. -/
theorem span_pow_left_eq_of_finrank_eq_one (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B} {n : ℕ}
    (V : Submodule K A) [Module.Finite K V]
    (hdim : Module.finrank K V = 1) (hm : bPos ^ n ∈ V) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    Submodule.span K ({bPos ^ n} : Set A) = V := by
  have hb0 : bPos ^ n ≠ 0 := pow_ne_zero_left_of_pair_ne_zero P hne
  let x : V := ⟨bPos ^ n, hm⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hb0 (congrArg Subtype.val h0)
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := K) (V := V)).mp hdim.le
  obtain ⟨c₀, hc₀⟩ := hv x
  have hc₀0 : c₀ ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc₀.symm)
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)) fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := hv ⟨y, hy⟩
  rw [Submodule.mem_span_singleton]
  have hvx : c₀⁻¹ • x = v := by rw [← hc₀, inv_smul_smul₀ hc₀0]
  have hcy : (c * c₀⁻¹) • x = ⟨y, hy⟩ := by rw [mul_smul, hvx, hc]
  exact ⟨c * c₀⁻¹, congrArg Subtype.val hcy⟩

/-- Over a field $K$, when $P(b_+^n, b_-^n) \neq 0$, the element $b_+^n$ spans any $1$-dimensional
$K$-subspace $V \le A$ containing it as a `Fin 1`-indexed family. -/
theorem top_le_span_const_left_of_finrank_eq_one (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B}
    {n : ℕ} (V : Submodule K A) [Module.Finite K V]
    (hdim : Module.finrank K V = 1) (hm : bPos ^ n ∈ V) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    (⊤ : Submodule K V) ≤ Submodule.span K (Set.range fun _ : Fin 1 ↦ (⟨bPos ^ n, hm⟩ : V)) := by
  intro w _
  have hw : (w : A) ∈ Submodule.span K ({bPos ^ n} : Set A) :=
    (span_pow_left_eq_of_finrank_eq_one P V hdim hm hne).symm ▸ w.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  rw [Set.range_const, Submodule.mem_span_singleton]; exact ⟨c, Subtype.ext hc⟩

/-- Over a field $K$, when $P(b_+^n, b_-^n) \neq 0$, the `Fin 1`-indexed family sending `0` to
$b_+^n \in V$ is $K$-linearly independent. -/
theorem linearIndependent_const_left_of_pair_ne_zero (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B}
    {n : ℕ} (V : Submodule K A) (hm : bPos ^ n ∈ V) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    LinearIndependent K (fun _ : Fin 1 ↦ (⟨bPos ^ n, hm⟩ : V)) :=
  linearIndependent_unique_iff.mpr fun h0 ↦
    pow_ne_zero_left_of_pair_ne_zero P hne (congrArg Subtype.val h0)

/-- Over a field $K$, when $P(b_+^n, b_-^n) \neq 0$, the element $b_+^n$ forms a $1$-element
`Fin 1`-indexed $K$-basis of any $1$-dimensional $K$-subspace $V \le A$ containing it. -/
noncomputable def basisFinOneLeftOfPairNeZero (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B}
    {n : ℕ} (V : Submodule K A) [Module.Finite K V]
    (hdim : Module.finrank K V = 1) (hm : bPos ^ n ∈ V) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    Module.Basis (Fin 1) K V :=
  Module.Basis.mk (v := fun _ : Fin 1 ↦ (⟨bPos ^ n, hm⟩ : V))
    (linearIndependent_const_left_of_pair_ne_zero P V hm hne)
    (top_le_span_const_left_of_finrank_eq_one P V hdim hm hne)

/-- Explicit `Module.Basis.mk` definition of `Bialgebra.basisFinOneLeftOfPairNeZero`. -/
theorem basisFinOneLeftOfPairNeZero_def (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B}
    {n : ℕ} (V : Submodule K A) [Module.Finite K V]
    (hdim : Module.finrank K V = 1) (hm : bPos ^ n ∈ V) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    basisFinOneLeftOfPairNeZero P V hdim hm hne =
      Module.Basis.mk (v := fun _ : Fin 1 ↦ (⟨bPos ^ n, hm⟩ : V))
        (linearIndependent_const_left_of_pair_ne_zero P V hm hne)
        (top_le_span_const_left_of_finrank_eq_one P V hdim hm hne) := rfl

/-- Evaluating the `Fin 1`-indexed $K$-basis `basisFinOneLeftOfPairNeZero` at `i : Fin 1`
returns the generator `⟨bPos ^ n, hm⟩` in `V`. -/
@[simp, grind =] theorem basisFinOneLeftOfPairNeZero_apply (P : A →ₗ[K] B →ₗ[K] K) {bPos : A}
    {bNeg : B} {n : ℕ} (V : Submodule K A) [Module.Finite K V]
    (hdim : Module.finrank K V = 1) (hm : bPos ^ n ∈ V) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0)
    (i : Fin 1) : basisFinOneLeftOfPairNeZero P V hdim hm hne i = ⟨bPos ^ n, hm⟩ := by
  simp [basisFinOneLeftOfPairNeZero]

/-- Over a field $K$, if $P(b_+^n, b_-^n) \neq 0$ and $W \le B$ is a $1$-dimensional $K$-subspace
containing $b_-^n$, then $b_-^n$ spans $W$ over $K$. -/
theorem span_pow_right_eq_of_finrank_eq_one (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B} {n : ℕ}
    (W : Submodule K B) [Module.Finite K W]
    (hdim : Module.finrank K W = 1) (hm : bNeg ^ n ∈ W) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    Submodule.span K ({bNeg ^ n} : Set B) = W :=
  span_pow_left_eq_of_finrank_eq_one P.flip W hdim hm hne

/-- Over a field $K$, when $P(b_+^n, b_-^n) \neq 0$, the element $b_-^n$ forms a $1$-element
`Fin 1`-indexed $K$-basis of any $1$-dimensional $K$-subspace $W \le B$ containing it. -/
noncomputable def basisFinOneRightOfPairNeZero (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B}
    {n : ℕ} (W : Submodule K B) [Module.Finite K W]
    (hdim : Module.finrank K W = 1) (hm : bNeg ^ n ∈ W) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    Module.Basis (Fin 1) K W :=
  basisFinOneLeftOfPairNeZero P.flip W hdim hm hne

/-- Explicit definition of `Bialgebra.basisFinOneRightOfPairNeZero` via `P.flip`. -/
theorem basisFinOneRightOfPairNeZero_def (P : A →ₗ[K] B →ₗ[K] K) {bPos : A} {bNeg : B}
    {n : ℕ} (W : Submodule K B) [Module.Finite K W]
    (hdim : Module.finrank K W = 1) (hm : bNeg ^ n ∈ W) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0) :
    basisFinOneRightOfPairNeZero P W hdim hm hne =
      basisFinOneLeftOfPairNeZero P.flip W hdim hm hne := rfl

/-- Evaluating the `Fin 1`-indexed $K$-basis `basisFinOneRightOfPairNeZero` at `i : Fin 1`
returns the generator `⟨bNeg ^ n, hm⟩` in `W`. -/
@[simp, grind =] theorem basisFinOneRightOfPairNeZero_apply (P : A →ₗ[K] B →ₗ[K] K) {bPos : A}
    {bNeg : B} {n : ℕ} (W : Submodule K B) [Module.Finite K W]
    (hdim : Module.finrank K W = 1) (hm : bNeg ^ n ∈ W) (hne : P (bPos ^ n) (bNeg ^ n) ≠ 0)
    (i : Fin 1) : basisFinOneRightOfPairNeZero P W hdim hm hne i = ⟨bNeg ^ n, hm⟩ :=
  basisFinOneLeftOfPairNeZero_apply P.flip W hdim hm hne i

end FieldOneDimSubspace

end Bialgebra
