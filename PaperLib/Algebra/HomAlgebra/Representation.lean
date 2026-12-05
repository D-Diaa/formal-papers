module

public import PaperLib.Algebra.HomAlgebra.TransposedPoisson

import Mathlib.Tactic.FinCases

/-!
# Hom-Algebra Representations, Bimodules, Semidirect Products, and Duals

Coordinate-free representation and bimodule theory for commutative Hom-associative algebras,
Hom-Lie algebras, transposed Hom-Poisson algebras, Hom-pre-Lie algebras, and Hom-pre-Lie Poisson
algebras over arbitrary commutative base rings `R` (without assuming `2` is invertible or
finite dimensionality unless stated).

## Main declarations

- `LinearMap.IsHomAssocBimodule`, `LinearMap.IsHomLieRep`, `LinearMap.IsTransposedHomPoissonRep`,
  `LinearMap.IsHomPreLieBimodule`, `LinearMap.IsHomPreLiePoissonBimodule`: bimodule and
  representation predicates with `_def`, `@[simp, grind =] _iff`, component projections, and zero
  lemmas.
- `LinearMap.homSemidirectCommMul`, `LinearMap.homSemidirectLieBr`,
  `LinearMap.homSemidirectPreLie`, `LinearMap.homSemidirectAlpha`: semidirect product operations
  on `A × V`.
- `LinearMap.isCommHomAssociative_homSemidirectCommMul_iff`,
  `LinearMap.IsHomAssocBimodule.isCommHomAssociative_semidirect`,
  `LinearMap.isHomLieBracket_homSemidirectLieBr_iff`,
  `LinearMap.IsHomLieRep.isHomLieBracket_semidirect`,
  `LinearMap.isTransposedHomPoisson_homSemidirect_iff`,
  `LinearMap.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect`,
  `LinearMap.isHomPreLie_homSemidirectPreLie_iff`,
  `LinearMap.IsHomPreLieBimodule.isHomPreLie_semidirect`,
  `LinearMap.isHomPreLiePoisson_homSemidirect_iff`,
  `LinearMap.IsHomPreLiePoissonBimodule.isHomPreLiePoisson_semidirect`,
  `LinearMap.isMultiplicativeHomAlg_homSemidirectCommMul_iff`,
  `LinearMap.isMultiplicativeHomAlg_homSemidirectPreLie_iff`: semidirect product
  characterizations.
- `LinearMap.IsHomPreLieBimodule.isHomLieRep_sub`,
  `LinearMap.IsHomPreLiePoissonBimodule.isTransposedHomPoissonRep_sub`: sub-adjacent representation
  functors.
- `LinearMap.leftAction`, `LinearMap.rightAction`,
  `LinearMap.IsTransposedHomPoisson.isTransposedHomPoissonRep_regular`,
  `LinearMap.IsHomPreLiePoisson.isHomPreLiePoissonBimodule_regular`,
  `LinearMap.IsHomPairHom.isTransposedHomPoissonRep_pullback`,
  `LinearMap.IsHomPairHom.isHomPreLiePoissonBimodule_pullback`: regular and pullback bimodules.
- `LinearMap.twistAction`, `LinearMap.IsHomPreLiePoissonBimodule.twist`,
  `LinearMap.IsHomPreLiePoissonBimodule.twist_pow`: twisting Hom-pre-Lie Poisson bimodules.
- `LinearMap.dualNegTrans`, `LinearMap.IsTransposedHomPoissonRep.dual`,
  `LinearMap.isTransposedHomPoissonRep_dual_iff_of_injective_eval`,
  `LinearMap.isTransposedHomPoissonRep_dual_iff_of_isReflexive`,
  `LinearMap.isTransposedHomPoissonRep_dual_iff_of_projective`,
  `LinearMap.isTransposedHomPoissonRep_dual_iff`: sharp dual representations on `Module.Dual R V`.
- `LinearMap.repWitnessMul`, `LinearMap.repWitnessAst`, `LinearMap.repWitnessAlpha`,
  `LinearMap.repWitnessS`, `LinearMap.repWitnessL`, `LinearMap.repWitnessBeta`, plus negative
  witnesses for non-multiplicative regular actions and un-compatible dual actions.
-/

@[expose] public section

namespace LinearMap

/-! ### 1. Bimodule and Representation Predicates -/

section RepPredicates
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

section HomAssocBimodule
/-- `(s, β)` is a *bimodule* of a commutative Hom-associative algebra `(μ, α)` if `s` is
equivariant (`β ∘ₗ s x = s (α x) ∘ₗ β`) and `s (μ x y) ∘ₗ β = s (α x) ∘ₗ s y`. -/
def IsHomAssocBimodule (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s : A →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x y : A, s (μ x y) ∘ₗ β = s (α x) ∘ₗ s y) ∧ (∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β)

theorem isHomAssocBimodule_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomAssocBimodule μ α s β =
      ((∀ x y : A, s (μ x y) ∘ₗ β = s (α x) ∘ₗ s y) ∧ (∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β)) :=
  rfl

@[simp, grind =] theorem isHomAssocBimodule_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsHomAssocBimodule μ α s β ↔
      (∀ x y : A, s (μ x y) ∘ₗ β = s (α x) ∘ₗ s y) ∧ (∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β) :=
  Iff.rfl

/-- The zero action is a Hom-associative bimodule. -/
theorem isHomAssocBimodule_zero (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (β : Module.End R V) :
    IsHomAssocBimodule μ α (0 : A →ₗ[R] Module.End R V) β :=
  ⟨fun _ _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

variable {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s : A →ₗ[R] Module.End R V}
  {β : Module.End R V}
/-- Composition form of the Hom-associative bimodule action law. -/
theorem IsHomAssocBimodule.comp_mul (h : IsHomAssocBimodule μ α s β) (x y : A) :
    s (μ x y) ∘ₗ β = s (α x) ∘ₗ s y := h.1 x y

/-- Elementwise form of the Hom-associative bimodule action law. -/
theorem IsHomAssocBimodule.map_mul (h : IsHomAssocBimodule μ α s β) (x y : A) (v : V) :
    s (μ x y) (β v) = s (α x) (s y v) := LinearMap.congr_fun (h.1 x y) v

/-- Equivariance `β ∘ₗ s x = s (α x) ∘ₗ β` of a Hom-associative bimodule. -/
theorem IsHomAssocBimodule.equivariant (h : IsHomAssocBimodule μ α s β) (x : A) :
    β ∘ₗ s x = s (α x) ∘ₗ β := h.2 x

/-- Elementwise equivariance `β (s x v) = s (α x) (β v)`. -/
theorem IsHomAssocBimodule.beta_apply (h : IsHomAssocBimodule μ α s β) (x : A) (v : V) :
    β (s x v) = s (α x) (β v) := LinearMap.congr_fun (h.2 x) v
end HomAssocBimodule

section HomLieRep
/-- `(ρ, β)` is a *representation* of a Hom-Lie algebra `(br, α)` if `ρ` is equivariant
(`β ∘ₗ ρ x = ρ (α x) ∘ₗ β`) and `ρ (br x y) ∘ₗ β = ρ (α x) ∘ₗ ρ y - ρ (α y) ∘ₗ ρ x`. -/
def IsHomLieRep (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x y : A, ρ (br x y) ∘ₗ β = ρ (α x) ∘ₗ ρ y - ρ (α y) ∘ₗ ρ x) ∧
    (∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β)

theorem isHomLieRep_def (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomLieRep br α ρ β =
      ((∀ x y : A, ρ (br x y) ∘ₗ β = ρ (α x) ∘ₗ ρ y - ρ (α y) ∘ₗ ρ x) ∧
        (∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β)) := rfl

@[simp, grind =] theorem isHomLieRep_iff {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsHomLieRep br α ρ β ↔
      (∀ x y : A, ρ (br x y) ∘ₗ β = ρ (α x) ∘ₗ ρ y - ρ (α y) ∘ₗ ρ x) ∧
        (∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β) := Iff.rfl

/-- The zero action is a Hom-Lie representation. -/
theorem isHomLieRep_zero (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (β : Module.End R V) :
    IsHomLieRep br α (0 : A →ₗ[R] Module.End R V) β :=
  ⟨fun _ _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

variable {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V}
  {β : Module.End R V}
/-- Composition form of the Hom-Lie representation axiom. -/
theorem IsHomLieRep.comp_br (h : IsHomLieRep br α ρ β) (x y : A) :
    ρ (br x y) ∘ₗ β = ρ (α x) ∘ₗ ρ y - ρ (α y) ∘ₗ ρ x := h.1 x y

/-- Elementwise form of the Hom-Lie representation axiom. -/
theorem IsHomLieRep.map_br (h : IsHomLieRep br α ρ β) (x y : A) (v : V) :
    ρ (br x y) (β v) = ρ (α x) (ρ y v) - ρ (α y) (ρ x v) := LinearMap.congr_fun (h.1 x y) v

/-- Equivariance `β ∘ₗ ρ x = ρ (α x) ∘ₗ β` of a Hom-Lie representation. -/
theorem IsHomLieRep.equivariant (h : IsHomLieRep br α ρ β) (x : A) :
    β ∘ₗ ρ x = ρ (α x) ∘ₗ β := h.2 x

/-- Elementwise equivariance `β (ρ x v) = ρ (α x) (β v)`. -/
theorem IsHomLieRep.beta_apply (h : IsHomLieRep br α ρ β) (x : A) (v : V) :
    β (ρ x v) = ρ (α x) (β v) := LinearMap.congr_fun (h.2 x) v
end HomLieRep

section TransposedHomPoissonRep
/-- `(s, ρ, β)` is a *representation* of a transposed Hom-Poisson algebra `(μ, br, α)`. -/
def IsTransposedHomPoissonRep (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  IsHomAssocBimodule μ α s β ∧ IsHomLieRep br α ρ β ∧
    (∀ x y : A, (2 : ℕ) • (s (br x y) ∘ₗ β) = ρ (α x) ∘ₗ s y - ρ (α y) ∘ₗ s x) ∧
    (∀ x y : A, (2 : ℕ) • (s (α x) ∘ₗ ρ y) = ρ (μ x y) ∘ₗ β + ρ (α y) ∘ₗ s x)

theorem isTransposedHomPoissonRep_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsTransposedHomPoissonRep μ br α s ρ β =
      (IsHomAssocBimodule μ α s β ∧ IsHomLieRep br α ρ β ∧
        (∀ x y : A, (2 : ℕ) • (s (br x y) ∘ₗ β) = ρ (α x) ∘ₗ s y - ρ (α y) ∘ₗ s x) ∧
        (∀ x y : A, (2 : ℕ) • (s (α x) ∘ₗ ρ y) = ρ (μ x y) ∘ₗ β + ρ (α y) ∘ₗ s x)) := rfl

@[simp, grind =] theorem isTransposedHomPoissonRep_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsTransposedHomPoissonRep μ br α s ρ β ↔
      IsHomAssocBimodule μ α s β ∧ IsHomLieRep br α ρ β ∧
        (∀ x y : A, (2 : ℕ) • (s (br x y) ∘ₗ β) = ρ (α x) ∘ₗ s y - ρ (α y) ∘ₗ s x) ∧
        (∀ x y : A, (2 : ℕ) • (s (α x) ∘ₗ ρ y) = ρ (μ x y) ∘ₗ β + ρ (α y) ∘ₗ s x) := Iff.rfl

/-- The zero pair `(0, 0)` is a transposed Hom-Poisson representation. -/
theorem isTransposedHomPoissonRep_zero (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (β : Module.End R V) :
    IsTransposedHomPoissonRep μ br α (0 : A →ₗ[R] Module.End R V)
      (0 : A →ₗ[R] Module.End R V) β :=
  ⟨isHomAssocBimodule_zero μ α β, isHomLieRep_zero br α β,
    fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp⟩

variable {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
  {β : Module.End R V}
/-- Hom-associative bimodule projection from `LinearMap.IsTransposedHomPoissonRep`. -/
theorem IsTransposedHomPoissonRep.isHomAssocBimodule (h : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsHomAssocBimodule μ α s β := h.1

/-- Hom-Lie representation projection from `LinearMap.IsTransposedHomPoissonRep`. -/
theorem IsTransposedHomPoissonRep.isHomLieRep (h : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsHomLieRep br α ρ β := h.2.1

/-- First transposed Hom-Poisson compatibility identity (composition form). -/
theorem IsTransposedHomPoissonRep.comp_br_mul (h : IsTransposedHomPoissonRep μ br α s ρ β)
    (x y : A) : (2 : ℕ) • (s (br x y) ∘ₗ β) = ρ (α x) ∘ₗ s y - ρ (α y) ∘ₗ s x := h.2.2.1 x y

/-- First transposed Hom-Poisson compatibility identity (elementwise form). -/
theorem IsTransposedHomPoissonRep.two_nsmul_br_apply (h : IsTransposedHomPoissonRep μ br α s ρ β)
    (x y : A) (v : V) : (2 : ℕ) • s (br x y) (β v) = ρ (α x) (s y v) - ρ (α y) (s x v) :=
  LinearMap.congr_fun (h.2.2.1 x y) v

/-- Second transposed Hom-Poisson compatibility identity (composition form). -/
theorem IsTransposedHomPoissonRep.comp_mul_rep (h : IsTransposedHomPoissonRep μ br α s ρ β)
    (x y : A) : (2 : ℕ) • (s (α x) ∘ₗ ρ y) = ρ (μ x y) ∘ₗ β + ρ (α y) ∘ₗ s x := h.2.2.2 x y

/-- Second transposed Hom-Poisson compatibility identity (elementwise form). -/
theorem IsTransposedHomPoissonRep.two_nsmul_mul_apply (h : IsTransposedHomPoissonRep μ br α s ρ β)
    (x y : A) (v : V) : (2 : ℕ) • s (α x) (ρ y v) = ρ (μ x y) (β v) + ρ (α y) (s x v) :=
  LinearMap.congr_fun (h.2.2.2 x y) v
end TransposedHomPoissonRep

section HomPreLieBimodule
/-- `(l, r, β)` is a *bimodule* of a Hom-pre-Lie algebra `(ast, α)`. -/
def IsHomPreLieBimodule (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (l r : A →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x y : A, l (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ l y - l (α y) ∘ₗ l x) ∧
    (∀ x y : A, r (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ r y - r (ast x y) ∘ₗ β) ∧
    (∀ x : A, β ∘ₗ l x = l (α x) ∘ₗ β) ∧ (∀ x : A, β ∘ₗ r x = r (α x) ∘ₗ β)

theorem isHomPreLieBimodule_def (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (l r : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomPreLieBimodule ast α l r β =
      ((∀ x y : A, l (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ l y - l (α y) ∘ₗ l x) ∧
        (∀ x y : A, r (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ r y - r (ast x y) ∘ₗ β) ∧
        (∀ x : A, β ∘ₗ l x = l (α x) ∘ₗ β) ∧ (∀ x : A, β ∘ₗ r x = r (α x) ∘ₗ β)) := rfl

@[simp, grind =] theorem isHomPreLieBimodule_iff {ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {l r : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsHomPreLieBimodule ast α l r β ↔
      (∀ x y : A, l (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ l y - l (α y) ∘ₗ l x) ∧
        (∀ x y : A, r (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ r y - r (ast x y) ∘ₗ β) ∧
        (∀ x : A, β ∘ₗ l x = l (α x) ∘ₗ β) ∧ (∀ x : A, β ∘ₗ r x = r (α x) ∘ₗ β) := Iff.rfl

/-- The zero pair `(0, 0)` is a Hom-pre-Lie bimodule. -/
theorem isHomPreLieBimodule_zero (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (β : Module.End R V) :
    IsHomPreLieBimodule ast α (0 : A →ₗ[R] Module.End R V) (0 : A →ₗ[R] Module.End R V) β :=
  ⟨fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

variable {ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {l r : A →ₗ[R] Module.End R V}
  {β : Module.End R V}
/-- Left-action commutator identity for a Hom-pre-Lie bimodule (composition form). -/
theorem IsHomPreLieBimodule.comp_left_comm (h : IsHomPreLieBimodule ast α l r β) (x y : A) :
    l (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ l y - l (α y) ∘ₗ l x := h.1 x y

/-- Left-action commutator identity for a Hom-pre-Lie bimodule (elementwise form). -/
theorem IsHomPreLieBimodule.left_comm_apply (h : IsHomPreLieBimodule ast α l r β)
    (x y : A) (v : V) : l (ast x y - ast y x) (β v) = l (α x) (l y v) - l (α y) (l x v) :=
  LinearMap.congr_fun (h.1 x y) v

/-- Right-action mixed identity for a Hom-pre-Lie bimodule (composition form). -/
theorem IsHomPreLieBimodule.comp_right_sub (h : IsHomPreLieBimodule ast α l r β) (x y : A) :
    r (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ r y - r (ast x y) ∘ₗ β := h.2.1 x y

/-- Right-action mixed identity for a Hom-pre-Lie bimodule (elementwise form). -/
theorem IsHomPreLieBimodule.right_sub_apply (h : IsHomPreLieBimodule ast α l r β)
    (x y : A) (v : V) : r (α y) (l x v - r x v) = l (α x) (r y v) - r (ast x y) (β v) :=
  LinearMap.congr_fun (h.2.1 x y) v

/-- Equivariance of the left action in a Hom-pre-Lie bimodule. -/
theorem IsHomPreLieBimodule.equivariant_left (h : IsHomPreLieBimodule ast α l r β) (x : A) :
    β ∘ₗ l x = l (α x) ∘ₗ β := h.2.2.1 x

/-- Elementwise equivariance of the left action in a Hom-pre-Lie bimodule. -/
theorem IsHomPreLieBimodule.beta_left_apply (h : IsHomPreLieBimodule ast α l r β)
    (x : A) (v : V) : β (l x v) = l (α x) (β v) := LinearMap.congr_fun (h.2.2.1 x) v

/-- Equivariance of the right action in a Hom-pre-Lie bimodule. -/
theorem IsHomPreLieBimodule.equivariant_right (h : IsHomPreLieBimodule ast α l r β) (x : A) :
    β ∘ₗ r x = r (α x) ∘ₗ β := h.2.2.2 x

/-- Elementwise equivariance of the right action in a Hom-pre-Lie bimodule. -/
theorem IsHomPreLieBimodule.beta_right_apply (h : IsHomPreLieBimodule ast α l r β)
    (x : A) (v : V) : β (r x v) = r (α x) (β v) := LinearMap.congr_fun (h.2.2.2 x) v
end HomPreLieBimodule

section HomPreLiePoissonBimodule
/-- `(s, l, r, β)` is a *bimodule* of a Hom-pre-Lie Poisson algebra `(μ, ast, α)`. -/
def IsHomPreLiePoissonBimodule (μ ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s l r : A →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  IsHomPreLieBimodule ast α l r β ∧ IsHomAssocBimodule μ α s β ∧
    (∀ x y : A, l (μ x y) ∘ₗ β = s (α x) ∘ₗ l y) ∧
    (∀ x y : A, r (α y) ∘ₗ s x = s (ast x y) ∘ₗ β) ∧
    (∀ x y : A, r (α y) ∘ₗ s x = s (α x) ∘ₗ r y) ∧
    (∀ x y : A, s (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ s y - l (α y) ∘ₗ s x) ∧
    (∀ x y : A, s (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ s y - r (μ x y) ∘ₗ β)

theorem isHomPreLiePoissonBimodule_def (μ ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s l r : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomPreLiePoissonBimodule μ ast α s l r β =
      (IsHomPreLieBimodule ast α l r β ∧ IsHomAssocBimodule μ α s β ∧
        (∀ x y : A, l (μ x y) ∘ₗ β = s (α x) ∘ₗ l y) ∧
        (∀ x y : A, r (α y) ∘ₗ s x = s (ast x y) ∘ₗ β) ∧
        (∀ x y : A, r (α y) ∘ₗ s x = s (α x) ∘ₗ r y) ∧
        (∀ x y : A, s (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ s y - l (α y) ∘ₗ s x) ∧
        (∀ x y : A, s (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ s y - r (μ x y) ∘ₗ β)) := rfl

@[simp, grind =] theorem isHomPreLiePoissonBimodule_iff {μ ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s l r : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsHomPreLiePoissonBimodule μ ast α s l r β ↔
      IsHomPreLieBimodule ast α l r β ∧ IsHomAssocBimodule μ α s β ∧
        (∀ x y : A, l (μ x y) ∘ₗ β = s (α x) ∘ₗ l y) ∧
        (∀ x y : A, r (α y) ∘ₗ s x = s (ast x y) ∘ₗ β) ∧
        (∀ x y : A, r (α y) ∘ₗ s x = s (α x) ∘ₗ r y) ∧
        (∀ x y : A, s (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ s y - l (α y) ∘ₗ s x) ∧
        (∀ x y : A, s (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ s y - r (μ x y) ∘ₗ β) := Iff.rfl

/-- The zero triple `(0, 0, 0)` is a Hom-pre-Lie Poisson bimodule. -/
theorem isHomPreLiePoissonBimodule_zero (μ ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (β : Module.End R V) :
    IsHomPreLiePoissonBimodule μ ast α (0 : A →ₗ[R] Module.End R V)
      (0 : A →ₗ[R] Module.End R V) (0 : A →ₗ[R] Module.End R V) β :=
  ⟨isHomPreLieBimodule_zero ast α β, isHomAssocBimodule_zero μ α β,
    fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp,
    fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp⟩

variable {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s l r : A →ₗ[R] Module.End R V}
  {β : Module.End R V}
/-- Hom-pre-Lie bimodule projection from `LinearMap.IsHomPreLiePoissonBimodule`. -/
theorem IsHomPreLiePoissonBimodule.isHomPreLieBimodule
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) : IsHomPreLieBimodule ast α l r β := h.1

/-- Hom-associative bimodule projection from `LinearMap.IsHomPreLiePoissonBimodule`. -/
theorem IsHomPreLiePoissonBimodule.isHomAssocBimodule
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) : IsHomAssocBimodule μ α s β := h.2.1

/-- Compatibility `l (μ x y) ∘ₗ β = s (α x) ∘ₗ l y` (composition form). -/
theorem IsHomPreLiePoissonBimodule.comp_left_mul
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) :
    l (μ x y) ∘ₗ β = s (α x) ∘ₗ l y := h.2.2.1 x y

/-- Compatibility `l (μ x y) (β v) = s (α x) (l y v)`. -/
theorem IsHomPreLiePoissonBimodule.left_mul_apply
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) (v : V) :
    l (μ x y) (β v) = s (α x) (l y v) := LinearMap.congr_fun (h.2.2.1 x y) v

/-- Compatibility `r (α y) ∘ₗ s x = s (ast x y) ∘ₗ β` (composition form). -/
theorem IsHomPreLiePoissonBimodule.comp_right_act
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) :
    r (α y) ∘ₗ s x = s (ast x y) ∘ₗ β := h.2.2.2.1 x y

/-- Compatibility `r (α y) (s x v) = s (ast x y) (β v)`. -/
theorem IsHomPreLiePoissonBimodule.right_act_apply
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) (v : V) :
    r (α y) (s x v) = s (ast x y) (β v) := LinearMap.congr_fun (h.2.2.2.1 x y) v

/-- Compatibility `r (α y) ∘ₗ s x = s (α x) ∘ₗ r y` (composition form). -/
theorem IsHomPreLiePoissonBimodule.comp_right_comm
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) :
    r (α y) ∘ₗ s x = s (α x) ∘ₗ r y := h.2.2.2.2.1 x y

/-- Compatibility `r (α y) (s x v) = s (α x) (r y v)`. -/
theorem IsHomPreLiePoissonBimodule.right_comm_apply
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) (v : V) :
    r (α y) (s x v) = s (α x) (r y v) := LinearMap.congr_fun (h.2.2.2.2.1 x y) v

/-- Compatibility `s (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ s y - l (α y) ∘ₗ s x`. -/
theorem IsHomPreLiePoissonBimodule.comp_mul_comm
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) :
    s (ast x y - ast y x) ∘ₗ β = l (α x) ∘ₗ s y - l (α y) ∘ₗ s x := h.2.2.2.2.2.1 x y

/-- Compatibility `s (ast x y - ast y x) (β v) = l (α x) (s y v) - l (α y) (s x v)`. -/
theorem IsHomPreLiePoissonBimodule.mul_comm_apply
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) (v : V) :
    s (ast x y - ast y x) (β v) = l (α x) (s y v) - l (α y) (s x v) :=
  LinearMap.congr_fun (h.2.2.2.2.2.1 x y) v

/-- Compatibility `s (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ s y - r (μ x y) ∘ₗ β`. -/
theorem IsHomPreLiePoissonBimodule.comp_mul_sub
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) :
    s (α y) ∘ₗ (l x - r x) = l (α x) ∘ₗ s y - r (μ x y) ∘ₗ β := h.2.2.2.2.2.2 x y

/-- Compatibility `s (α y) (l x v - r x v) = l (α x) (s y v) - r (μ x y) (β v)`. -/
theorem IsHomPreLiePoissonBimodule.mul_sub_apply
    (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (x y : A) (v : V) :
    s (α y) (l x v - r x v) = l (α x) (s y v) - r (μ x y) (β v) :=
  LinearMap.congr_fun (h.2.2.2.2.2.2 x y) v
end HomPreLiePoissonBimodule
end RepPredicates

/-! ### 2. Semidirect Product Operations on `A × V` and Equivalences -/

section SemidirectProducts
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Semidirect product multiplication `(x₁, v₁) · (x₂, v₂) = (μ x₁ x₂, s x₁ v₂ + s x₂ v₁)`. -/
def homSemidirectCommMul (μ : A →ₗ[R] A →ₗ[R] A) (s : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  LinearMap.mk₂ R (fun p₁ p₂ ↦ (μ p₁.1 p₂.1, s p₁.1 p₂.2 + s p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> simp; abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp; abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])

theorem homSemidirectCommMul_def (μ : A →ₗ[R] A →ₗ[R] A) (s : A →ₗ[R] Module.End R V)
    (p₁ p₂ : A × V) :
    homSemidirectCommMul μ s p₁ p₂ = (μ p₁.1 p₂.1, s p₁.1 p₂.2 + s p₂.1 p₁.2) := rfl

@[simp, grind =] theorem homSemidirectCommMul_apply (μ : A →ₗ[R] A →ₗ[R] A)
    (s : A →ₗ[R] Module.End R V) (p₁ p₂ : A × V) :
    homSemidirectCommMul μ s p₁ p₂ = (μ p₁.1 p₂.1, s p₁.1 p₂.2 + s p₂.1 p₁.2) := rfl

/-- Semidirect product Lie bracket `[(x₁, v₁), (x₂, v₂)] = (br x₁ x₂, ρ x₁ v₂ - ρ x₂ v₁)`. -/
def homSemidirectLieBr (br : A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  LinearMap.mk₂ R (fun p₁ p₂ ↦ (br p₁.1 p₂.1, ρ p₁.1 p₂.2 - ρ p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> simp; abel) (fun _ _ _ ↦ by ext <;> simp [smul_sub])
    (fun _ _ _ ↦ by ext <;> simp; abel) (fun _ _ _ ↦ by ext <;> simp [smul_sub])

theorem homSemidirectLieBr_def (br : A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V)
    (p₁ p₂ : A × V) :
    homSemidirectLieBr br ρ p₁ p₂ = (br p₁.1 p₂.1, ρ p₁.1 p₂.2 - ρ p₂.1 p₁.2) := rfl

@[simp, grind =] theorem homSemidirectLieBr_apply (br : A →ₗ[R] A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (p₁ p₂ : A × V) :
    homSemidirectLieBr br ρ p₁ p₂ = (br p₁.1 p₂.1, ρ p₁.1 p₂.2 - ρ p₂.1 p₁.2) := rfl

/-- Semidirect product pre-Lie multiplication
`(x₁, v₁) * (x₂, v₂) = (ast x₁ x₂, l x₁ v₂ + r x₂ v₁)` on `A × V`. -/
def homSemidirectPreLie (ast : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  LinearMap.mk₂ R (fun p₁ p₂ ↦ (ast p₁.1 p₂.1, l p₁.1 p₂.2 + r p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> simp; abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp; abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])

theorem homSemidirectPreLie_def (ast : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V)
    (p₁ p₂ : A × V) :
    homSemidirectPreLie ast l r p₁ p₂ = (ast p₁.1 p₂.1, l p₁.1 p₂.2 + r p₂.1 p₁.2) := rfl

@[simp, grind =] theorem homSemidirectPreLie_apply (ast : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) (p₁ p₂ : A × V) :
    homSemidirectPreLie ast l r p₁ p₂ = (ast p₁.1 p₂.1, l p₁.1 p₂.2 + r p₂.1 p₁.2) := rfl

/-- Semidirect product twisting endomorphism `LinearMap.prodMap α β` on `A × V`. -/
def homSemidirectAlpha (α : Module.End R A) (β : Module.End R V) : Module.End R (A × V) :=
  LinearMap.prodMap α β

theorem homSemidirectAlpha_def (α : Module.End R A) (β : Module.End R V) :
    homSemidirectAlpha α β = LinearMap.prodMap α β := rfl

@[simp, grind =] theorem homSemidirectAlpha_apply (α : Module.End R A) (β : Module.End R V)
    (p : A × V) : homSemidirectAlpha α β p = (α p.1, β p.2) := rfl

/-- Multiplicativity of `homSemidirectAlpha α β` on `homSemidirectCommMul μ s` is equivalent to
multiplicativity of `(μ, α)` together with equivariance of `s`. -/
theorem isMultiplicativeHomAlg_homSemidirectCommMul_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsMultiplicativeHomAlg (homSemidirectCommMul μ s) (homSemidirectAlpha α β) ↔
      IsMultiplicativeHomAlg μ α ∧ ∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β := by
  refine ⟨fun hm ↦ ⟨fun x y ↦ congrArg Prod.fst (hm (x, 0) (y, 0)), fun x ↦ ?_⟩,
      fun ⟨hm, heq⟩ p₁ p₂ ↦ ?_⟩
  · ext v
    simpa [homSemidirectAlpha_apply, homSemidirectCommMul_apply] using
      congrArg Prod.snd (hm (x, 0) (0, v))
  · ext
    · exact hm p₁.1 p₂.1
    · have e1 := LinearMap.congr_fun (heq p₁.1) p₂.2
      have e2 := LinearMap.congr_fun (heq p₂.1) p₁.2
      simp only [LinearMap.comp_apply] at e1 e2
      simp only [homSemidirectAlpha_apply, homSemidirectCommMul_apply, map_add, e1, e2]

/-- Multiplicativity of `homSemidirectAlpha α β` on `homSemidirectPreLie ast l r` is equivalent to
multiplicativity of `(ast, α)` together with equivariance of `l` and `r`. -/
theorem isMultiplicativeHomAlg_homSemidirectPreLie_iff {ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {l r : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsMultiplicativeHomAlg (homSemidirectPreLie ast l r) (homSemidirectAlpha α β) ↔
      IsMultiplicativeHomAlg ast α ∧ (∀ x : A, β ∘ₗ l x = l (α x) ∘ₗ β) ∧
        (∀ x : A, β ∘ₗ r x = r (α x) ∘ₗ β) := by
  refine ⟨fun hm ↦ ⟨fun x y ↦ congrArg Prod.fst (hm (x, 0) (y, 0)),
      fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨hm, hl, hr⟩ p₁ p₂ ↦ ?_⟩
  · ext v
    simpa [homSemidirectAlpha_apply, homSemidirectPreLie_apply] using
      congrArg Prod.snd (hm (x, 0) (0, v))
  · ext v
    simpa [homSemidirectAlpha_apply, homSemidirectPreLie_apply] using
      congrArg Prod.snd (hm (0, v) (x, 0))
  · ext
    · exact hm p₁.1 p₂.1
    · have e1 := LinearMap.congr_fun (hl p₁.1) p₂.2
      have e2 := LinearMap.congr_fun (hr p₂.1) p₁.2
      simp only [LinearMap.comp_apply] at e1 e2
      simp only [homSemidirectAlpha_apply, homSemidirectPreLie_apply, map_add, e1, e2]

private lemma isCommHomAssociative_semidirect_raw {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsCommHomAssociative (homSemidirectCommMul μ s) (homSemidirectAlpha α β) ↔
      IsCommHomAssociative μ α ∧ ∀ x y : A, s (μ x y) ∘ₗ β = s (α x) ∘ₗ s y := by
  constructor
  · rintro ⟨hcomm, hassoc⟩
    refine ⟨⟨fun x y ↦ congrArg Prod.fst (hcomm (x, 0) (y, 0)),
        fun x y z ↦ congrArg Prod.fst (hassoc (x, 0) (y, 0) (z, 0))⟩, fun x y ↦ ?_⟩
    ext v; simpa [homSemidirectCommMul_apply, homSemidirectAlpha_apply] using
      congrArg Prod.snd (hassoc (x, 0) (y, 0) (0, v))
  · rintro ⟨hμ, hs⟩
    refine ⟨fun p₁ p₂ ↦ by ext <;> simp [hμ.comm p₁.1 p₂.1, add_comm], fun p₁ p₂ p₃ ↦ ?_⟩
    ext
    · exact hμ.assoc p₁.1 p₂.1 p₃.1
    · simp only [homSemidirectCommMul_apply, homSemidirectAlpha_apply, map_add]
      have h1 := LinearMap.congr_fun (hs p₁.1 p₂.1) p₃.2
      have h2 := (LinearMap.congr_fun (hs p₃.1 p₁.1) p₂.2).symm
      have h3 := (LinearMap.congr_fun (hs p₃.1 p₂.1) p₁.2).symm
      have h4 := (LinearMap.congr_fun (hs p₁.1 p₃.1) p₂.2).symm
      simp only [LinearMap.comp_apply] at h1 h2 h3 h4
      rw [h1, h2, h3, h4, hμ.comm p₂.1 p₃.1, hμ.comm p₁.1 p₃.1]; abel

/-- Equivalence characterizing commutative Hom-associativity of `homSemidirectCommMul μ s`
under equivariance of `s`. -/
theorem isCommHomAssociative_homSemidirectCommMul_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hμ : IsCommHomAssociative μ α) (heq : ∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β) :
    IsCommHomAssociative (homSemidirectCommMul μ s) (homSemidirectAlpha α β) ↔
      IsHomAssocBimodule μ α s β :=
  isCommHomAssociative_semidirect_raw.trans ⟨fun ⟨_, hs⟩ ↦ ⟨hs, heq⟩, fun hs ↦ ⟨hμ, hs.1⟩⟩

/-- Forward semidirect product construction for a commutative Hom-associative bimodule. -/
theorem IsHomAssocBimodule.isCommHomAssociative_semidirect {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hs : IsHomAssocBimodule μ α s β) (hμ : IsCommHomAssociative μ α) :
    IsCommHomAssociative (homSemidirectCommMul μ s) (homSemidirectAlpha α β) :=
  (isCommHomAssociative_homSemidirectCommMul_iff hμ hs.2).mpr hs

private lemma isHomLieBracket_semidirect_raw {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsHomLieBracket (homSemidirectLieBr br ρ) (homSemidirectAlpha α β) ↔
      IsHomLieBracket br α ∧
        ∀ x y : A, ρ (br x y) ∘ₗ β = ρ (α x) ∘ₗ ρ y - ρ (α y) ∘ₗ ρ x := by
  constructor
  · rintro ⟨hskew, hjac⟩
    refine ⟨⟨fun x y ↦ congrArg Prod.fst (hskew (x, 0) (y, 0)),
        fun x y z ↦ congrArg Prod.fst (hjac (x, 0) (y, 0) (z, 0))⟩, fun x y ↦ ?_⟩
    ext v
    have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, v))
    simp only [cyclicSum_apply, homSemidirectAlpha_apply, homSemidirectLieBr_apply, map_zero,
      LinearMap.zero_apply, sub_zero, zero_sub, map_neg, Prod.snd_add, Prod.snd_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h]; abel)
  · rintro ⟨hbr, hρ⟩
    refine ⟨fun p₁ p₂ ↦ by ext <;> simp [hbr.skew p₁.1 p₂.1], fun p₁ p₂ p₃ ↦ ?_⟩
    ext
    · exact hbr.jacobi p₁.1 p₂.1 p₃.1
    · simp only [cyclicSum_apply, homSemidirectAlpha_apply, homSemidirectLieBr_apply, map_sub,
        Prod.snd_add, Prod.snd_zero]
      have e1 := LinearMap.congr_fun (hρ p₂.1 p₃.1) p₁.2
      have e2 := LinearMap.congr_fun (hρ p₃.1 p₁.1) p₂.2
      have e3 := LinearMap.congr_fun (hρ p₁.1 p₂.1) p₃.2
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at e1 e2 e3
      rw [e1, e2, e3]; abel

/-- Equivalence characterizing Hom-Lie brackets of `homSemidirectLieBr br ρ` under
equivariance of `ρ`. -/
theorem isHomLieBracket_homSemidirectLieBr_iff {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hbr : IsHomLieBracket br α) (heq : ∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β) :
    IsHomLieBracket (homSemidirectLieBr br ρ) (homSemidirectAlpha α β) ↔
      IsHomLieRep br α ρ β :=
  isHomLieBracket_semidirect_raw.trans ⟨fun ⟨_, hρ⟩ ↦ ⟨hρ, heq⟩, fun hρ ↦ ⟨hbr, hρ.1⟩⟩

/-- Forward semidirect product construction for a Hom-Lie representation. -/
theorem IsHomLieRep.isHomLieBracket_semidirect {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hρ : IsHomLieRep br α ρ β) (hbr : IsHomLieBracket br α) :
    IsHomLieBracket (homSemidirectLieBr br ρ) (homSemidirectAlpha α β) :=
  (isHomLieBracket_homSemidirectLieBr_iff hbr hρ.2).mpr hρ

/-- Equivalence characterizing transposed Hom-Poisson algebras on `A × V` under equivariance
of `s` and `ρ`. -/
theorem isTransposedHomPoisson_homSemidirect_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsTransposedHomPoisson μ br α) (heqs : ∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β)
    (heqρ : ∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β) :
    IsTransposedHomPoisson (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) ↔ IsTransposedHomPoissonRep μ br α s ρ β := by
  constructor
  · rintro ⟨hμs, hbrρ, htl⟩
    refine ⟨(isCommHomAssociative_homSemidirectCommMul_iff h.1 heqs).mp hμs,
      (isHomLieBracket_homSemidirectLieBr_iff h.2.1 heqρ).mp hbrρ, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
      ext v
    · have ht := congrArg Prod.snd (htl (x, 0) (y, 0) (0, v))
      simp only [homSemidirectAlpha_apply, homSemidirectLieBr_apply, homSemidirectCommMul_apply,
        map_zero, LinearMap.zero_apply, sub_zero, zero_sub, zero_add, Prod.smul_snd,
        Prod.snd_add] at ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply]; rw [ht]; abel
    · have ht := congrArg Prod.snd (htl (0, v) (y, 0) (x, 0))
      simp only [homSemidirectAlpha_apply, homSemidirectLieBr_apply, map_zero,
        LinearMap.zero_apply, zero_sub, homSemidirectCommMul_apply, add_zero, map_neg,
        Prod.smul_snd, Prod.snd_add] at ht
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply]
      rw [smul_neg] at ht; exact neg_inj.mp (by rw [ht]; abel)
  · intro hrep
    refine ⟨hrep.1.isCommHomAssociative_semidirect h.1, hrep.2.1.isHomLieBracket_semidirect h.2.1,
      fun p₁ p₂ p₃ ↦ ?_⟩
    ext
    · exact h.transposedHomLeibniz p₁.1 p₂.1 p₃.1
    · simp only [homSemidirectAlpha_apply, homSemidirectLieBr_apply, homSemidirectCommMul_apply,
        Prod.smul_snd, Prod.snd_add, map_sub, map_add, smul_add, smul_sub]
      rw [hrep.two_nsmul_br_apply p₁.1 p₂.1 p₃.2, hrep.two_nsmul_mul_apply p₃.1 p₁.1 p₂.2,
        hrep.two_nsmul_mul_apply p₃.1 p₂.1 p₁.2]; abel

/-- Forward semidirect product construction for a transposed Hom-Poisson representation. -/
theorem IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} (hrep : IsTransposedHomPoissonRep μ br α s ρ β)
    (h : IsTransposedHomPoisson μ br α) :
    IsTransposedHomPoisson (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) :=
  (isTransposedHomPoisson_homSemidirect_iff h hrep.1.2 hrep.2.1.2).mpr hrep

private lemma homAssociator_semidirectPreLie {ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {l r : A →ₗ[R] Module.End R V} {β : Module.End R V} (p₁ p₂ p₃ : A × V) :
    homAssociator (homSemidirectPreLie ast l r) (homSemidirectAlpha α β) p₁ p₂ p₃ =
      (homAssociator ast α p₁.1 p₂.1 p₃.1,
        (l (ast p₁.1 p₂.1) (β p₃.2) - l (α p₁.1) (l p₂.1 p₃.2)) +
          (r (α p₃.1) (l p₁.1 p₂.2) - l (α p₁.1) (r p₃.1 p₂.2)) +
          (r (α p₃.1) (r p₂.1 p₁.2) - r (ast p₂.1 p₃.1) (β p₁.2))) := by
  ext
  · simp [homAssociator_apply]
  · simp only [homAssociator_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply,
      map_add, Prod.snd_sub]; abel

/-- Equivalence characterizing Hom-pre-Lie algebras on `A × V` under equivariance of `l` and
`r`. -/
theorem isHomPreLie_homSemidirectPreLie_iff {ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {l r : A →ₗ[R] Module.End R V} {β : Module.End R V} (hast : IsHomPreLie ast α)
    (heql : ∀ x : A, β ∘ₗ l x = l (α x) ∘ₗ β) (heqr : ∀ x : A, β ∘ₗ r x = r (α x) ∘ₗ β) :
    IsHomPreLie (homSemidirectPreLie ast l r) (homSemidirectAlpha α β) ↔
      IsHomPreLieBimodule ast α l r β := by
  constructor
  · intro hpl
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, heql, heqr⟩ <;> ext v
    · have h := congrArg Prod.snd (hpl (x, 0) (y, 0) (0, v))
      simp only [homAssociator_semidirectPreLie, map_zero, sub_zero, add_zero] at h
      simp only [LinearMap.comp_apply, map_sub, LinearMap.sub_apply]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    · have h := congrArg Prod.snd (hpl (x, 0) (0, v) (y, 0))
      simp only [homAssociator_semidirectPreLie, map_zero, LinearMap.zero_apply, sub_zero,
        add_zero, zero_add] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
  · intro hbim p₁ p₂ p₃
    ext
    · simp only [homAssociator_semidirectPreLie, hast p₁.1 p₂.1 p₃.1]
    · simp only [homAssociator_semidirectPreLie]
      have d1 := sub_eq_zero.mpr (hbim.left_comm_apply p₁.1 p₂.1 p₃.2)
      have d2 := sub_eq_zero.mpr (hbim.right_sub_apply p₁.1 p₃.1 p₂.2)
      have d3 := sub_eq_zero.mpr (hbim.right_sub_apply p₂.1 p₃.1 p₁.2)
      simp only [map_sub, LinearMap.sub_apply] at d1 d2 d3
      exact eq_of_sub_eq_zero (by
        calc _ = (l (ast p₁.1 p₂.1) (β p₃.2) - l (ast p₂.1 p₁.1) (β p₃.2) -
                (l (α p₁.1) (l p₂.1 p₃.2) - l (α p₂.1) (l p₁.1 p₃.2))) +
              (r (α p₃.1) (l p₁.1 p₂.2) - r (α p₃.1) (r p₁.1 p₂.2) -
                (l (α p₁.1) (r p₃.1 p₂.2) - r (ast p₁.1 p₃.1) (β p₂.2))) -
              (r (α p₃.1) (l p₂.1 p₁.2) - r (α p₃.1) (r p₂.1 p₁.2) -
                (l (α p₂.1) (r p₃.1 p₁.2) - r (ast p₂.1 p₃.1) (β p₁.2))) := by abel
          _ = 0 := by rw [d1, d2, d3]; abel)

/-- Forward semidirect product construction for a Hom-pre-Lie bimodule. -/
theorem IsHomPreLieBimodule.isHomPreLie_semidirect {ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {l r : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hbim : IsHomPreLieBimodule ast α l r β) (hast : IsHomPreLie ast α) :
    IsHomPreLie (homSemidirectPreLie ast l r) (homSemidirectAlpha α β) :=
  (isHomPreLie_homSemidirectPreLie_iff hast hbim.2.2.1 hbim.2.2.2).mpr hbim

/-- Equivalence characterizing Hom-pre-Lie Poisson algebras on `A × V` under equivariance of
`s`, `l`, and `r`. -/
theorem isHomPreLiePoisson_homSemidirect_iff {μ ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s l r : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsHomPreLiePoisson μ ast α) (heqs : ∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β)
    (heql : ∀ x : A, β ∘ₗ l x = l (α x) ∘ₗ β) (heqr : ∀ x : A, β ∘ₗ r x = r (α x) ∘ₗ β) :
    IsHomPreLiePoisson (homSemidirectCommMul μ s) (homSemidirectPreLie ast l r)
      (homSemidirectAlpha α β) ↔ IsHomPreLiePoissonBimodule μ ast α s l r β := by
  constructor
  · rintro ⟨hμs, hastlr, hc1, hc2⟩
    refine ⟨(isHomPreLie_homSemidirectPreLie_iff h.2.1 heql heqr).mp hastlr,
      (isCommHomAssociative_homSemidirectCommMul_iff h.1 heqs).mp hμs,
      fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext v
    · simpa [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hc1 (x, 0) (y, 0) (0, v))
    · simpa [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hc1 (0, v) (x, 0) (y, 0))
    · simpa [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hc1 (x, 0) (0, v) (y, 0))
    · simpa [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hc2 (x, 0) (y, 0) (0, v))
    · simpa [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply] using
        congrArg Prod.snd (hc2 (x, 0) (0, v) (y, 0))
  · intro hbim
    refine ⟨hbim.2.1.isCommHomAssociative_semidirect h.1,
      hbim.1.isHomPreLie_semidirect h.2.1, fun p₁ p₂ p₃ ↦ ?_, fun p₁ p₂ p₃ ↦ ?_⟩
    · ext
      · exact h.2.2.1 p₁.1 p₂.1 p₃.1
      · simp only [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply,
          map_add]
        rw [hbim.left_mul_apply p₁.1 p₂.1 p₃.2, hbim.right_comm_apply p₁.1 p₃.1 p₂.2,
          hbim.right_act_apply p₂.1 p₃.1 p₁.2]; abel
    · ext
      · exact h.2.2.2 p₁.1 p₂.1 p₃.1
      · simp only [homSemidirectCommMul_apply, homSemidirectPreLie_apply, homSemidirectAlpha_apply,
          Prod.snd_sub]
        have d1 := sub_eq_zero.mpr (hbim.mul_comm_apply p₁.1 p₂.1 p₃.2)
        have d2 := sub_eq_zero.mpr (hbim.mul_sub_apply p₁.1 p₃.1 p₂.2)
        have d3 := sub_eq_zero.mpr (hbim.mul_sub_apply p₂.1 p₃.1 p₁.2)
        simp only [map_sub, LinearMap.sub_apply, map_add] at d1 d2 d3 ⊢
        exact eq_of_sub_eq_zero (by
          calc _ = (s (ast p₁.1 p₂.1) (β p₃.2) - s (ast p₂.1 p₁.1) (β p₃.2) -
                  (l (α p₁.1) (s p₂.1 p₃.2) - l (α p₂.1) (s p₁.1 p₃.2))) +
                (s (α p₃.1) (l p₁.1 p₂.2) - s (α p₃.1) (r p₁.1 p₂.2) -
                  (l (α p₁.1) (s p₃.1 p₂.2) - r (μ p₁.1 p₃.1) (β p₂.2))) -
                (s (α p₃.1) (l p₂.1 p₁.2) - s (α p₃.1) (r p₂.1 p₁.2) -
                  (l (α p₂.1) (s p₃.1 p₁.2) - r (μ p₂.1 p₃.1) (β p₁.2))) := by abel
            _ = 0 := by rw [d1, d2, d3]; abel)

/-- Forward semidirect product construction for a Hom-pre-Lie Poisson bimodule. -/
theorem IsHomPreLiePoissonBimodule.isHomPreLiePoisson_semidirect
    {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s l r : A →ₗ[R] Module.End R V}
    {β : Module.End R V} (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β)
    (h : IsHomPreLiePoisson μ ast α) :
    IsHomPreLiePoisson (homSemidirectCommMul μ s) (homSemidirectPreLie ast l r)
      (homSemidirectAlpha α β) :=
  (isHomPreLiePoisson_homSemidirect_iff h hbim.2.1.2 hbim.1.2.2.1 hbim.1.2.2.2).mpr hbim
end SemidirectProducts

/-! ### 3. Sub-Adjacent Representations, Regular & Pullback Bimodules, Twisting, and Duals -/

section SubAdjacentAndRegular
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Sub-adjacent Hom-Lie representation `l - r` attached to a Hom-pre-Lie bimodule `(l, r, β)`.
-/
theorem IsHomPreLieBimodule.isHomLieRep_sub {ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {l r : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsHomPreLieBimodule ast α l r β) :
    IsHomLieRep (commBracket ast) α (l - r) β := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;> ext v
  · have d1 := sub_eq_zero.mpr (h.left_comm_apply x y v)
    have d2 := sub_eq_zero.mpr (h.right_sub_apply x y v)
    have d3 := sub_eq_zero.mpr (h.right_sub_apply y x v)
    simp only [commBracket_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at d1 d2 d3 ⊢
    exact eq_of_sub_eq_zero (by
      calc _ = (l (ast x y) (β v) - l (ast y x) (β v) - (l (α x) (l y v) - l (α y) (l x v))) -
            (r (α y) (l x v) - r (α y) (r x v) - (l (α x) (r y v) - r (ast x y) (β v))) +
            (r (α x) (l y v) - r (α x) (r y v) - (l (α y) (r x v) - r (ast y x) (β v))) := by abel
        _ = 0 := by rw [d1, d2, d3]; abel)
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, h.beta_left_apply x v,
      h.beta_right_apply x v]

/-- Sub-adjacent transposed Hom-Poisson representation `(s, l - r, β)` attached to a Hom-pre-Lie
Poisson bimodule `(s, l, r, β)` when `μ` is symmetric. -/
theorem IsHomPreLiePoissonBimodule.isTransposedHomPoissonRep_sub
    {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s l r : A →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsHomPreLiePoissonBimodule μ ast α s l r β) (hμ : IsSymmMul μ) :
    IsTransposedHomPoissonRep μ (commBracket ast) α s (l - r) β := by
  refine ⟨h.isHomAssocBimodule, h.isHomPreLieBimodule.isHomLieRep_sub, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext v
    have e1 := h.mul_comm_apply x y v
    rw [map_sub, LinearMap.sub_apply] at e1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, commBracket_apply,
      LinearMap.sub_apply, two_nsmul, map_sub]
    nth_rw 2 [← h.right_act_apply x y v]
    nth_rw 2 [← h.right_act_apply y x v]
    rw [e1]; abel
  · ext v
    have e3 := h.mul_sub_apply y x v
    rw [hμ.comm y x] at e3
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, two_nsmul,
      map_sub] at e3 ⊢
    calc (s (α x) (l y v) - s (α x) (r y v)) + (s (α x) (l y v) - s (α x) (r y v))
        = (l (μ x y) (β v) - r (α y) (s x v)) + (l (α y) (s x v) - r (μ x y) (β v)) := by
          rw [h.left_mul_apply x y v, h.right_comm_apply x y v, e3]
      _ = _ := by abel

/-- Left regular action `x ↦ μ x` as a linear map `A →ₗ[R] Module.End R A`. -/
def leftAction (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := μ

theorem leftAction_def (μ : A →ₗ[R] A →ₗ[R] A) : leftAction μ = μ := rfl

@[simp, grind =] theorem leftAction_apply (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    leftAction μ x y = μ x y := rfl

/-- Right regular action `x ↦ (y ↦ μ y x)` as a linear map `A →ₗ[R] Module.End R A`. -/
def rightAction (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := μ.flip

theorem rightAction_def (μ : A →ₗ[R] A →ₗ[R] A) : rightAction μ = μ.flip := rfl

@[simp, grind =] theorem rightAction_apply (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    rightAction μ x y = μ y x := rfl
end SubAdjacentAndRegular

section PullbackAndRegular
variable {R A A' : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']

/-- Pullback of the regular representation of a multiplicative transposed Hom-Poisson algebra
`(μ', br', α')` along a Hom-pair morphism `f : A →ₗ[R] A'`. -/
theorem IsHomPairHom.isTransposedHomPoissonRep_pullback
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {μ' br' : A' →ₗ[R] A' →ₗ[R] A'} {α' : Module.End R A'}
    {f : A →ₗ[R] A'} (hf : IsHomPairHom μ br α μ' br' α' f)
    (h : IsTransposedHomPoisson μ' br' α')
    (hμ' : IsMultiplicativeHomAlg μ' α') (hbr' : IsMultiplicativeHomAlg br' α') :
    IsTransposedHomPoissonRep μ br α (leftAction μ' ∘ₗ f) (leftAction br' ∘ₗ f) α' := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x ↦ ?_⟩,
      fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext z
  · simp only [LinearMap.comp_apply, leftAction_apply, hf.map_mul, h.1.assoc, hf.map_alpha]
  · simp only [LinearMap.comp_apply, leftAction_apply, hμ' (f x) z, hf.map_alpha]
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, hf.map_br, hf.map_alpha]
    rw [h.2.1.jacobi_leibniz (f x) (f y) z]; abel
  · simp only [LinearMap.comp_apply, leftAction_apply, hbr' (f x) z, hf.map_alpha]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply,
      hf.map_br, hf.map_alpha]
    have htl := h.transposedHomLeibniz (f x) (f y) z
    rw [h.1.comm (α' z) (br' (f x) (f y)), h.1.comm z (f x), h.1.comm z (f y),
      h.2.1.skew (μ' (f x) z) (α' (f y))] at htl
    rw [htl]; abel
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, leftAction_apply,
      hf.map_mul, hf.map_alpha]
    exact h.transposedHomLeibniz (f y) z (f x)

/-- Regular representation of a multiplicative transposed Hom-Poisson algebra. -/
theorem IsTransposedHomPoisson.isTransposedHomPoissonRep_regular
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsTransposedHomPoisson μ br α)
    (hμ : IsMultiplicativeHomAlg μ α) (hbr : IsMultiplicativeHomAlg br α) :
    IsTransposedHomPoissonRep μ br α (leftAction μ) (leftAction br) α :=
  (isHomPairHom_id μ br α).isTransposedHomPoissonRep_pullback h hμ hbr

/-- Pullback of the regular bimodule of a multiplicative Hom-pre-Lie Poisson algebra
`(μ', ast', α')` along a Hom-pair morphism `f : A →ₗ[R] A'`. -/
theorem IsHomPairHom.isHomPreLiePoissonBimodule_pullback
    {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {μ' ast' : A' →ₗ[R] A' →ₗ[R] A'} {α' : Module.End R A'}
    {f : A →ₗ[R] A'} (hf : IsHomPairHom μ ast α μ' ast' α' f)
    (h : IsHomPreLiePoisson μ' ast' α')
    (hμ' : IsMultiplicativeHomAlg μ' α') (hast' : IsMultiplicativeHomAlg ast' α') :
    IsHomPreLiePoissonBimodule μ ast α (leftAction μ' ∘ₗ f) (leftAction ast' ∘ₗ f)
      (rightAction ast' ∘ₗ f) α' := by
  refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩,
      ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
      fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext z
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, map_sub, hf.map_br,
      hf.map_alpha]
    have hp := h.2.1 (f x) (f y) z; simp only [homAssociator_apply] at hp
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hp]; abel)
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, rightAction_apply,
      map_sub, hf.map_br, hf.map_alpha]
    have hp := h.2.1 (f x) z (f y); simp only [homAssociator_apply] at hp
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hp]; abel)
  · simp only [LinearMap.comp_apply, leftAction_apply, hast' (f x) z, hf.map_alpha]
  · simp only [LinearMap.comp_apply, rightAction_apply, hast' z (f x), hf.map_alpha]
  · simp only [LinearMap.comp_apply, leftAction_apply, hf.map_mul, h.1.assoc, hf.map_alpha]
  · simp only [LinearMap.comp_apply, leftAction_apply, hμ' (f x) z, hf.map_alpha]
  · simp only [LinearMap.comp_apply, leftAction_apply, hf.map_mul, h.2.2.1 (f x) (f y) z,
      hf.map_alpha]
  · simp only [LinearMap.comp_apply, rightAction_apply, leftAction_apply, hf.map_br, hf.map_alpha]
    rw [h.1.comm (f x) z, h.2.2.1 z (f x) (f y), h.1.comm (α' z) (ast' (f x) (f y))]
  · simp only [LinearMap.comp_apply, rightAction_apply, leftAction_apply, hf.map_alpha]
    exact h.2.2.1 (f x) z (f y)
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, map_sub, hf.map_br,
      hf.map_alpha]
    exact h.2.2.2 (f x) (f y) z
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, rightAction_apply,
      map_sub, hf.map_mul, hf.map_alpha]
    have hc := h.2.2.2 (f x) z (f y)
    rw [h.1.comm z (f y)] at hc
    rw [h.1.comm (α' (f y)) (ast' (f x) z), h.1.comm (α' (f y)) (ast' z (f x))]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hc])

/-- Regular bimodule of a multiplicative Hom-pre-Lie Poisson algebra. -/
theorem IsHomPreLiePoisson.isHomPreLiePoissonBimodule_regular
    {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomPreLiePoisson μ ast α)
    (hμ : IsMultiplicativeHomAlg μ α) (hast : IsMultiplicativeHomAlg ast α) :
    IsHomPreLiePoissonBimodule μ ast α (leftAction μ) (leftAction ast) (rightAction ast) α :=
  (isHomPairHom_id μ ast α).isHomPreLiePoissonBimodule_pullback h hμ hast
end PullbackAndRegular

section TwistingBimodules
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Twisting an action `f : A →ₗ[R] Module.End R V` by `(α', β')` via `x ↦ f (α' x) ∘ₗ β'`. -/
def twistAction (f : A →ₗ[R] Module.End R V) (α' : Module.End R A) (β' : Module.End R V) :
    A →ₗ[R] Module.End R V where
  toFun x := f (α' x) ∘ₗ β'
  map_add' x y := by simp only [map_add, LinearMap.add_comp]
  map_smul' c x := by simp only [map_smul, LinearMap.smul_comp, RingHom.id_apply]

theorem twistAction_def (f : A →ₗ[R] Module.End R V) (α' : Module.End R A)
    (β' : Module.End R V) (x : A) : twistAction f α' β' x = f (α' x) ∘ₗ β' := rfl

@[simp, grind =] theorem twistAction_apply (f : A →ₗ[R] Module.End R V) (α' : Module.End R A)
    (β' : Module.End R V) (x : A) (v : V) : twistAction f α' β' x v = f (α' x) (β' v) := rfl

/-- Twisting an action by the identity endomorphisms leaves it unchanged. -/
@[simp, grind =] theorem twistAction_id (f : A →ₗ[R] Module.End R V) :
    twistAction f LinearMap.id LinearMap.id = f := by ext x v; rfl

private lemma twistAction_equivariant {f : A →ₗ[R] Module.End R V} {α α' : Module.End R A}
    {β β' : Module.End R V} (hα : α' ∘ₗ α = α ∘ₗ α') (hβ : β' ∘ₗ β = β ∘ₗ β')
    (hf : ∀ x : A, β ∘ₗ f x = f (α x) ∘ₗ β)
    (hf' : ∀ x : A, β' ∘ₗ f x = f (α' x) ∘ₗ β') (x : A) :
    (β ∘ₗ β') ∘ₗ twistAction f α' β' x = twistAction f α' β' ((α ∘ₗ α') x) ∘ₗ (β ∘ₗ β') := by
  ext v; simp only [LinearMap.comp_apply, twistAction_apply]
  have h1 := LinearMap.congr_fun (hf' (α' x)) (β' v)
  have h2 := LinearMap.congr_fun (hf (α' (α' x))) (β' (β' v))
  have h3 := LinearMap.congr_fun hα (α' x)
  have h4 := LinearMap.congr_fun hβ (β' v)
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4; rw [h1, h2, h3, h4]

private lemma twistAction_comp_yauTwist {f : A →ₗ[R] Module.End R V} {g : A →ₗ[R] A →ₗ[R] A}
    {α' : Module.End R A} {β β' : Module.End R V}
    (hg : ∀ x y : A, α' (g x y) = g (α' x) (α' y)) (hβ : β' ∘ₗ β = β ∘ₗ β') (x y : A) :
    twistAction f α' β' (yauTwist g α' x y) ∘ₗ (β ∘ₗ β') =
      (f (g (α' (α' x)) (α' (α' y))) ∘ₗ β) ∘ₗ (β' ∘ₗ β') := by
  ext v; simp only [LinearMap.comp_apply, twistAction_apply, yauTwist_apply]
  have h1 := LinearMap.congr_fun hβ (β' v); simp only [LinearMap.comp_apply] at h1
  rw [hg x y, hg (α' x) (α' y), h1]

private lemma twistAction_comp_alpha (f : A →ₗ[R] Module.End R V) {g : A →ₗ[R] Module.End R V}
    {α α' : Module.End R A} {β' : Module.End R V} (hα : α' ∘ₗ α = α ∘ₗ α')
    (hg' : ∀ x : A, β' ∘ₗ g x = g (α' x) ∘ₗ β') (x y : A) :
    twistAction f α' β' ((α ∘ₗ α') x) ∘ₗ twistAction g α' β' y =
      (f (α (α' (α' x))) ∘ₗ g (α' (α' y))) ∘ₗ (β' ∘ₗ β') := by
  ext v; simp only [LinearMap.comp_apply, twistAction_apply]
  have h1 := LinearMap.congr_fun (hg' (α' y)) (β' v)
  have h2 := LinearMap.congr_fun hα (α' x)
  simp only [LinearMap.comp_apply] at h1 h2; rw [h1, h2]

/-- Twisting a Hom-pre-Lie Poisson bimodule `(s, l, r, β)` by a commuting endomorphism `α'` of
`(μ, ast, α)` and a compatible endomorphism `β'` of `V`. -/
theorem IsHomPreLiePoissonBimodule.twist {μ ast : A →ₗ[R] A →ₗ[R] A} {α α' : Module.End R A}
    {s l r : A →ₗ[R] Module.End R V} {β β' : Module.End R V}
    (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β)
    (hα' : IsHomPairHom μ ast α μ ast α α') (hβ' : β' ∘ₗ β = β ∘ₗ β')
    (hs' : ∀ x : A, β' ∘ₗ s x = s (α' x) ∘ₗ β')
    (hl' : ∀ x : A, β' ∘ₗ l x = l (α' x) ∘ₗ β')
    (hr' : ∀ x : A, β' ∘ₗ r x = r (α' x) ∘ₗ β') :
    IsHomPreLiePoissonBimodule (yauTwist μ α') (yauTwist ast α') (α ∘ₗ α')
      (twistAction s α' β') (twistAction l α' β') (twistAction r α' β') (β ∘ₗ β') := by
  have hαc : α' ∘ₗ α = α ∘ₗ α' := hα'.1
  refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_,
      twistAction_equivariant hαc hβ' hbim.isHomPreLieBimodule.equivariant_left hl',
      twistAction_equivariant hαc hβ' hbim.isHomPreLieBimodule.equivariant_right hr'⟩,
      ⟨fun x y ↦ ?_, twistAction_equivariant hαc hβ' hbim.isHomAssocBimodule.equivariant hs'⟩,
      fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := twistAction_comp_yauTwist (f := l) hα'.map_br hβ' x y
    have h2 := twistAction_comp_yauTwist (f := l) hα'.map_br hβ' y x
    rw [map_sub, LinearMap.sub_comp, h1, h2, twistAction_comp_alpha l hαc hl' x y,
      twistAction_comp_alpha l hαc hl' y x, ← LinearMap.sub_comp, ← LinearMap.sub_comp,
      ← map_sub, ← LinearMap.sub_comp,
      hbim.isHomPreLieBimodule.comp_left_comm (α' (α' x)) (α' (α' y)), LinearMap.sub_comp]
  · rw [LinearMap.comp_sub, twistAction_comp_alpha r hαc hl' y x,
      twistAction_comp_alpha r hαc hr' y x, twistAction_comp_alpha l hαc hr' x y,
      twistAction_comp_yauTwist (f := r) hα'.map_br hβ' x y, ← LinearMap.sub_comp,
      ← LinearMap.sub_comp, ← LinearMap.comp_sub,
      hbim.isHomPreLieBimodule.comp_right_sub (α' (α' x)) (α' (α' y)), LinearMap.sub_comp]
  · rw [twistAction_comp_yauTwist (f := s) hα'.map_mul hβ' x y,
      twistAction_comp_alpha s hαc hs' x y,
      hbim.isHomAssocBimodule.comp_mul (α' (α' x)) (α' (α' y))]
  · rw [twistAction_comp_yauTwist (f := l) hα'.map_mul hβ' x y,
      twistAction_comp_alpha s hαc hl' x y, hbim.comp_left_mul (α' (α' x)) (α' (α' y))]
  · rw [twistAction_comp_alpha r hαc hs' y x,
      twistAction_comp_yauTwist (f := s) hα'.map_br hβ' x y,
      hbim.comp_right_act (α' (α' x)) (α' (α' y))]
  · rw [twistAction_comp_alpha r hαc hs' y x, twistAction_comp_alpha s hαc hr' x y,
      hbim.comp_right_comm (α' (α' x)) (α' (α' y))]
  · have h1 := twistAction_comp_yauTwist (f := s) hα'.map_br hβ' x y
    have h2 := twistAction_comp_yauTwist (f := s) hα'.map_br hβ' y x
    rw [map_sub, LinearMap.sub_comp, h1, h2, twistAction_comp_alpha l hαc hs' x y,
      twistAction_comp_alpha l hαc hs' y x, ← LinearMap.sub_comp, ← LinearMap.sub_comp,
      ← map_sub, ← LinearMap.sub_comp,
      hbim.comp_mul_comm (α' (α' x)) (α' (α' y)), LinearMap.sub_comp]
  · rw [LinearMap.comp_sub, twistAction_comp_alpha s hαc hl' y x,
      twistAction_comp_alpha s hαc hr' y x, twistAction_comp_alpha l hαc hs' x y,
      twistAction_comp_yauTwist (f := r) hα'.map_mul hβ' x y, ← LinearMap.sub_comp,
      ← LinearMap.sub_comp, ← LinearMap.comp_sub, hbim.comp_mul_sub (α' (α' x)) (α' (α' y)),
      LinearMap.sub_comp]

private lemma isHomPairHom_pow_self_rep {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hμ : IsMultiplicativeHomAlg μ α) (hast : IsMultiplicativeHomAlg ast α) (p : ℕ) :
    IsHomPairHom μ ast α μ ast α (α ^ p) := by
  induction p with
  | zero => exact isHomPairHom_id μ ast α
  | succ p ih =>
    have hpow : α ^ (p + 1) = α ∘ₗ (α ^ p) := by rw [pow_succ']; rfl
    rw [hpow]; exact IsHomPairHom.comp ⟨rfl, hμ, hast⟩ ih

private lemma equivariant_pow {f : A →ₗ[R] Module.End R V} {α : Module.End R A} {β : Module.End R V}
    (hf : ∀ x : A, β ∘ₗ f x = f (α x) ∘ₗ β) (p : ℕ) (x : A) :
    (β ^ p) ∘ₗ f x = f ((α ^ p) x) ∘ₗ (β ^ p) := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    have hβ : β ^ (p + 1) = β ∘ₗ (β ^ p) := by rw [pow_succ']; rfl
    have hα : α ^ (p + 1) = α ∘ₗ (α ^ p) := by rw [pow_succ']; rfl
    rw [hβ, LinearMap.comp_assoc, ih x, ← LinearMap.comp_assoc, hf ((α ^ p) x),
      LinearMap.comp_assoc, hα]; rfl

/-- Twisting a Hom-pre-Lie Poisson bimodule by matching powers `(α ^ p, β ^ p)` when `(μ, ast, α)`
is multiplicative. -/
theorem IsHomPreLiePoissonBimodule.twist_pow {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s l r : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β)
    (hμ : IsMultiplicativeHomAlg μ α) (hast : IsMultiplicativeHomAlg ast α) (p : ℕ) :
    IsHomPreLiePoissonBimodule (yauTwist μ (α ^ p)) (yauTwist ast (α ^ p)) (α ^ (p + 1))
      (twistAction s (α ^ p) (β ^ p)) (twistAction l (α ^ p) (β ^ p))
      (twistAction r (α ^ p) (β ^ p)) (β ^ (p + 1)) := by
  have hαp : α ∘ₗ (α ^ p) = α ^ (p + 1) := by rw [pow_succ']; rfl
  have hβp : β ∘ₗ (β ^ p) = β ^ (p + 1) := by rw [pow_succ']; rfl
  have hβc : (β ^ p) ∘ₗ β = β ∘ₗ (β ^ p) := by
    change (β ^ p) * β = β * (β ^ p); rw [Commute.pow_self β p]
  rw [← hαp, ← hβp]
  exact hbim.twist (isHomPairHom_pow_self_rep hμ hast p) hβc
    (equivariant_pow hbim.isHomAssocBimodule.equivariant p)
    (equivariant_pow hbim.isHomPreLieBimodule.equivariant_left p)
    (equivariant_pow hbim.isHomPreLieBimodule.equivariant_right p)
end TwistingBimodules

section DualRepresentations
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Negative dual transpose `x ↦ -Module.Dual.transpose (f x)` mapping `A` to endomorphisms of
`Module.Dual R V`. -/
def dualNegTrans (f : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  -Module.Dual.transpose ∘ₗ f

theorem dualNegTrans_def (f : A →ₗ[R] Module.End R V) :
    dualNegTrans f = -Module.Dual.transpose ∘ₗ f := rfl

@[simp, grind =] theorem dualNegTrans_apply_apply (f : A →ₗ[R] Module.End R V) (x : A)
    (u : Module.Dual R V) (v : V) : dualNegTrans f x u v = -u (f x v) := rfl

/-- The zero action has zero negative dual transpose. -/
theorem dualNegTrans_zero : dualNegTrans (0 : A →ₗ[R] Module.End R V) = 0 := by ext x u v; simp

/-- Evaluation of `-dualNegTrans s` removes the negative sign:
`(-dualNegTrans s) x u v = u (s x v)`. -/
theorem neg_dualNegTrans_apply_apply (s : A →ₗ[R] Module.End R V) (x : A) (u : Module.Dual R V)
    (v : V) : (-dualNegTrans s) x u v = u (s x v) := by
  simp only [LinearMap.neg_apply, dualNegTrans_apply_apply, neg_neg]

private lemma isTransposedHomPoissonRep_dual_iff_paired
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans s) (dualNegTrans ρ)
        (Module.Dual.transpose β) ↔
      (∀ x : A, ∀ u : Module.Dual R V, ∀ v : V, u (β (s (α x) v)) = u (s x (β v))) ∧
        (∀ x : A, ∀ u : Module.Dual R V, ∀ v : V, u (β (ρ (α x) v)) = u (ρ x (β v))) ∧
        (∀ x y : A, ∀ u : Module.Dual R V, ∀ v : V,
          u (β (s (μ x y) v)) = u (s y (s (α x) v))) ∧
        (∀ x y : A, ∀ u : Module.Dual R V, ∀ v : V,
          u (-(β (ρ (br x y) v))) = u (ρ y (ρ (α x) v) - ρ x (ρ (α y) v))) ∧
        (∀ x y : A, ∀ u : Module.Dual R V, ∀ v : V,
          u ((2 : ℕ) • β (s (br x y) v)) = u (s x (ρ (α y) v) - s y (ρ (α x) v))) ∧
        (∀ x y : A, ∀ u : Module.Dual R V, ∀ v : V,
          u ((2 : ℕ) • ρ y (s (α x) v)) = u (β (ρ (μ x y) v) + s x (ρ (α y) v))) := by
  simp only [isTransposedHomPoissonRep_iff, isHomAssocBimodule_iff, isHomLieRep_iff,
    LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, Module.Dual.transpose_apply,
    dualNegTrans_apply_apply, neg_neg, map_sub, map_add, map_nsmul, map_neg]
  refine ⟨fun ⟨⟨hs₁, hs₂⟩, ⟨hρ₁, hρ₂⟩, h₁, h₂⟩ ↦
      ⟨fun x u v ↦ (hs₂ x u v).symm, fun x u v ↦ neg_inj.mp (hρ₂ x u v).symm,
       fun x y u v ↦ hs₁ x y u v, fun x y u v ↦ hρ₁ x y u v,
       fun x y u v ↦ by rw [h₁ x y u v]; abel,
       fun x y u v ↦ by have h := h₂ x y u v; rw [smul_neg, ← neg_add] at h; exact neg_inj.mp h⟩,
    fun ⟨hs₂, hρ₂, hs₁, hρ₁, h₁, h₂⟩ ↦
      ⟨⟨fun x y u v ↦ hs₁ x y u v, fun x u v ↦ (hs₂ x u v).symm⟩,
       ⟨fun x y u v ↦ hρ₁ x y u v, fun x u v ↦ neg_inj.mpr (hρ₂ x u v).symm⟩,
       fun x y u v ↦ by rw [h₁ x y u v]; abel,
       fun x y u v ↦ by rw [smul_neg, h₂ x y u v]; abel⟩⟩

/-- **Sharp dual representation theorem** over any commutative ring `R`: if `(s, ρ, β)` satisfies
the six dual-compatibility identities, then `(-dualNegTrans s, dualNegTrans ρ, transpose β)` is
a transposed Hom-Poisson representation on `Module.Dual R V`. -/
theorem IsTransposedHomPoissonRep.dual
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hs_eq : ∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β)
    (hρ_eq : ∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β)
    (hs_alg : ∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x))
    (hρ_alg : ∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y))
    (htp₁ : ∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x))
    (htp₂ : ∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans s) (dualNegTrans ρ)
      (Module.Dual.transpose β) := by
  rw [isTransposedHomPoissonRep_dual_iff_paired]
  exact ⟨fun x u v ↦ congrArg u (LinearMap.congr_fun (hs_eq x) v),
    fun x u v ↦ congrArg u (LinearMap.congr_fun (hρ_eq x) v),
    fun x y u v ↦ congrArg u (LinearMap.congr_fun (hs_alg x y) v),
    fun x y u v ↦ congrArg u (LinearMap.congr_fun (hρ_alg x y) v),
    fun x y u v ↦ congrArg u (LinearMap.congr_fun (htp₁ x y) v),
    fun x y u v ↦ congrArg u (LinearMap.congr_fun (htp₂ x y) v)⟩

/-- Dual representation equivalence whenever `V` separates `Module.Dual R V` (i.e.
`Module.Dual.eval R V` is injective). -/
theorem isTransposedHomPoissonRep_dual_iff_of_injective_eval
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hinj : Function.Injective (Module.Dual.eval R V)) :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans s) (dualNegTrans ρ)
        (Module.Dual.transpose β) ↔
      (∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β) ∧ (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) ∧
        (∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x)) ∧
        (∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) := by
  refine ⟨fun h ↦ ?_,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ IsTransposedHomPoissonRep.dual h1 h2 h3 h4 h5 h6⟩
  rw [isTransposedHomPoissonRep_dual_iff_paired] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have lift : ∀ {v₁ v₂ : V}, (∀ u : Module.Dual R V, u v₁ = u v₂) → v₁ = v₂ :=
    fun hv ↦ hinj (LinearMap.ext fun u ↦ hv u)
  exact ⟨fun x ↦ LinearMap.ext fun v ↦ lift fun u ↦ h1 x u v,
    fun x ↦ LinearMap.ext fun v ↦ lift fun u ↦ h2 x u v,
    fun x y ↦ LinearMap.ext fun v ↦ lift fun u ↦ h3 x y u v,
    fun x y ↦ LinearMap.ext fun v ↦ lift fun u ↦ h4 x y u v,
    fun x y ↦ LinearMap.ext fun v ↦ lift fun u ↦ h5 x y u v,
    fun x y ↦ LinearMap.ext fun v ↦ lift fun u ↦ h6 x y u v⟩

/-- Dual representation equivalence for reflexive `R`-modules (using `Module.evalEquiv`). -/
theorem isTransposedHomPoissonRep_dual_iff_of_isReflexive
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} [Module.IsReflexive R V] :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans s) (dualNegTrans ρ)
        (Module.Dual.transpose β) ↔
      (∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β) ∧ (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) ∧
        (∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x)) ∧
        (∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) :=
  isTransposedHomPoissonRep_dual_iff_of_injective_eval (Module.evalEquiv R V).injective

/-- Dual representation equivalence for any projective `R`-module `V` (in particular, any free
`R`-module). -/
theorem isTransposedHomPoissonRep_dual_iff_of_projective
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} [Module.Projective R V] :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans s) (dualNegTrans ρ)
        (Module.Dual.transpose β) ↔
      (∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β) ∧ (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) ∧
        (∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x)) ∧
        (∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) := by
  refine isTransposedHomPoissonRep_dual_iff_of_injective_eval fun v₁ v₂ hv ↦ ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff R (v₁ - v₂)]
  intro φ; rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hv φ
end DualRepresentations

section DualField
variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]

/-- Dual representation equivalence over an arbitrary field `K` (without finite-dimensionality).
-/
theorem isTransposedHomPoissonRep_dual_iff
    {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {s ρ : A →ₗ[K] Module.End K V} {β : Module.End K V} :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans s) (dualNegTrans ρ)
        (Module.Dual.transpose β) ↔
      (∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β) ∧ (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) ∧
        (∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x)) ∧
        (∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) :=
  isTransposedHomPoissonRep_dual_iff_of_projective
end DualField

/-! ### 4. Nontrivial Witnesses over `[CommRing R] [Nontrivial R]` -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Commutative product on `Fin 3 → R`: Yau twist of `e₀ · eᵢ = eᵢ` along
`α(x₀, x₁, x₂) = (x₀, x₁, x₁ + x₂)`. -/
def repWitnessMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y i ↦ match i with
      | 0 => x 0 * y 0
      | 1 => x 0 * y 1 + x 1 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0 + x 0 * y 2 + x 2 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem repWitnessMul_def (x y : Fin 3 → R) :
    repWitnessMul R x y = fun i ↦ match i with
      | 0 => x 0 * y 0 | 1 => x 0 * y 1 + x 1 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0 + x 0 * y 2 + x 2 * y 0 := rfl

@[simp, grind =] theorem repWitnessMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    repWitnessMul R x y i = match i with
      | 0 => x 0 * y 0 | 1 => x 0 * y 1 + x 1 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0 + x 0 * y 2 + x 2 * y 0 := rfl

/-- Hom-pre-Lie product `(x, y) ↦ (0, 0, x₀ y₁)` on `Fin 3 → R`. -/
def repWitnessAst : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem repWitnessAst_def (x y : Fin 3 → R) :
    repWitnessAst R x y = fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 := rfl

@[simp, grind =] theorem repWitnessAst_apply (x y : Fin 3 → R) (i : Fin 3) :
    repWitnessAst R x y i = match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 := rfl

/-- Twisting endomorphism `(x₀, x₁, x₂) ↦ (x₀, x₁, x₁ + x₂)` on `Fin 3 → R`. -/
def repWitnessAlpha : Module.End R (Fin 3 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => x 1 | 2 => x 1 + x 2
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring

theorem repWitnessAlpha_def (x : Fin 3 → R) :
    repWitnessAlpha R x = fun i ↦ match i with | 0 => x 0 | 1 => x 1 | 2 => x 1 + x 2 := rfl

@[simp, grind =] theorem repWitnessAlpha_apply (x : Fin 3 → R) (i : Fin 3) :
    repWitnessAlpha R x i = match i with | 0 => x 0 | 1 => x 1 | 2 => x 1 + x 2 := rfl

/-- `(repWitnessMul R, repWitnessAst R, repWitnessAlpha R)` is a multiplicative Hom-pre-Lie
Poisson algebra. -/
theorem isHomPreLiePoisson_repWitness :
    IsHomPreLiePoisson (repWitnessMul R) (repWitnessAst R) (repWitnessAlpha R) ∧
      IsMultiplicativeHomAlg (repWitnessMul R) (repWitnessAlpha R) ∧
      IsMultiplicativeHomAlg (repWitnessAst R) (repWitnessAlpha R) := by
  refine ⟨⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
      fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
    first | (simp; done) | (simp; ring)

/-- Over `[Nontrivial R]`, `repWitnessAlpha R ≠ LinearMap.id`, `repWitnessMul R` is
non-associative, and `commBracket (repWitnessAst R) ≠ 0`. -/
theorem repWitness_nontrivial [Nontrivial R] :
    repWitnessAlpha R ≠ LinearMap.id ∧ ¬ IsAssociative (repWitnessMul R) ∧
      commBracket (repWitnessAst R) ≠ 0 := by
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → R := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun h e₁) 2; simp [e₁] at hv
  · have hv := congrFun (h e₀ e₀ e₁) 2; simp only [repWitnessMul_apply, e₀, e₁] at hv
    exact one_ne_zero (add_left_cancel (a := (1 : R)) (by
      rw [add_zero]; simpa [one_add_one_eq_two] using hv.symm))
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2
    simp [commBracket_apply, e₀, e₁] at hv

/-- Commutative action `s x (v₀, v₁) = (x₀ v₀, x₀ v₀ + x₀ v₁)` of `Fin 3 → R` on `Fin 2 → R`. -/
def repWitnessS : (Fin 3 → R) →ₗ[R] Module.End R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x v i ↦ match i with | 0 => x 0 * v 0 | 1 => x 0 * v 0 + x 0 * v 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem repWitnessS_def (x : Fin 3 → R) (v : Fin 2 → R) :
    repWitnessS R x v = fun i ↦ match i with | 0 => x 0 * v 0 | 1 => x 0 * v 0 + x 0 * v 1 := rfl

@[simp, grind =] theorem repWitnessS_apply (x : Fin 3 → R) (v : Fin 2 → R) (i : Fin 2) :
    repWitnessS R x v i = match i with | 0 => x 0 * v 0 | 1 => x 0 * v 0 + x 0 * v 1 := rfl

/-- Left Hom-pre-Lie action `l x (v₀, v₁) = (0, x₀ v₀)` of `Fin 3 → R` on `Fin 2 → R`. -/
def repWitnessL : (Fin 3 → R) →ₗ[R] Module.End R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x v i ↦ match i with | 0 => 0 | 1 => x 0 * v 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem repWitnessL_def (x : Fin 3 → R) (v : Fin 2 → R) :
    repWitnessL R x v = fun i ↦ match i with | 0 => 0 | 1 => x 0 * v 0 := rfl

@[simp, grind =] theorem repWitnessL_apply (x : Fin 3 → R) (v : Fin 2 → R) (i : Fin 2) :
    repWitnessL R x v i = match i with | 0 => 0 | 1 => x 0 * v 0 := rfl

/-- Twisting map `β (v₀, v₁) = (v₀, v₀ + v₁)` on `Fin 2 → R`. -/
def repWitnessBeta : Module.End R (Fin 2 → R) where
  toFun v i := match i with | 0 => v 0 | 1 => v 0 + v 1
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring

theorem repWitnessBeta_def (v : Fin 2 → R) :
    repWitnessBeta R v = fun i ↦ match i with | 0 => v 0 | 1 => v 0 + v 1 := rfl

@[simp, grind =] theorem repWitnessBeta_apply (v : Fin 2 → R) (i : Fin 2) :
    repWitnessBeta R v i = match i with | 0 => v 0 | 1 => v 0 + v 1 := rfl

/-- `(repWitnessS R, repWitnessL R, 0, repWitnessBeta R)` is a Hom-pre-Lie Poisson bimodule of
`(repWitnessMul R, repWitnessAst R, repWitnessAlpha R)` on `Fin 2 → R`, yielding a nontrivial
semidirect product Hom-pre-Lie Poisson algebra on `(Fin 3 → R) × (Fin 2 → R)`. -/
theorem isHomPreLiePoissonBimodule_repWitness :
    IsHomPreLiePoissonBimodule (repWitnessMul R) (repWitnessAst R) (repWitnessAlpha R)
        (repWitnessS R) (repWitnessL R) 0 (repWitnessBeta R) ∧
      IsHomPreLiePoisson
        (homSemidirectCommMul (repWitnessMul R) (repWitnessS R))
        (homSemidirectPreLie (repWitnessAst R) (repWitnessL R) 0)
        (homSemidirectAlpha (repWitnessAlpha R) (repWitnessBeta R)) := by
  have hbim : IsHomPreLiePoissonBimodule (repWitnessMul R) (repWitnessAst R) (repWitnessAlpha R)
      (repWitnessS R) (repWitnessL R) 0 (repWitnessBeta R) := by
    refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩,
        ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
        fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext v i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)
  exact ⟨hbim, hbim.isHomPreLiePoisson_semidirect (isHomPreLiePoisson_repWitness R).1⟩

/-- Over `[Nontrivial R]`, `repWitnessS R`, `repWitnessL R`, and `repWitnessBeta R ≠ LinearMap.id`
are all nontrivial. -/
theorem repWitness_module_nontrivial [Nontrivial R] :
    repWitnessS R ≠ 0 ∧ repWitnessL R ≠ 0 ∧ repWitnessBeta R ≠ LinearMap.id := by
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let v₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) v₀) 0; simp [e₀, v₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) v₀) 1; simp [e₀, v₀] at hv
  · have hv := congrFun (LinearMap.congr_fun h v₀) 1; simp [v₀] at hv

/-- **Negative witness (non-multiplicative regular action)**: `(nonMultPreLieMul R,
nonMultPreLieAlpha R)` is commutative Hom-associative (and Hom-pre-Lie Poisson), yet over any
`[Nontrivial R]` its regular action fails `IsHomAssocBimodule` (hence also fails
`IsTransposedHomPoissonRep` and `IsHomPreLiePoissonBimodule`). -/
theorem nonMultPreLie_not_isHomAssocBimodule_regular [Nontrivial R] :
    IsCommHomAssociative (nonMultPreLieMul R) (nonMultPreLieAlpha R) ∧
      ¬ IsHomAssocBimodule (nonMultPreLieMul R) (nonMultPreLieAlpha R)
        (leftAction (nonMultPreLieMul R)) (nonMultPreLieAlpha R) := by
  refine ⟨(isHomPreLiePoisson_nonMultPreLie R).1, fun h ↦ ?_⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  have heq := congrFun (h.beta_apply e₀ e₀) 1; simp [e₀] at heq

/-- **Negative witness (sharpness of dual compatibility)**: `(leftAction (dualNumMul R),
leftAction (dualNumBracket R), LinearMap.id)` is a transposed Hom-Poisson representation of the
untwisted dual-number algebra. -/
theorem dualNum_regular_isTransposedHomPoissonRep :
    IsTransposedHomPoissonRep (dualNumMul R) (dualNumBracket R) LinearMap.id
      (leftAction (dualNumMul R)) (leftAction (dualNumBracket R)) LinearMap.id := by
  have hμ : IsCommHomAssociative (dualNumMul R) LinearMap.id :=
    ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      fun x y z ↦ by ext i; fin_cases i <;> simp <;> ring⟩
  have hD : IsHomDerivation (dualNumMul R) LinearMap.id (dualNumDeriv R) :=
    ⟨rfl, fun x y ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)⟩
  have hTP : IsTransposedHomPoisson (dualNumMul R) (dualNumBracket R) LinearMap.id := by
    rw [dualNumBracket_def]; exact hμ.isTransposedHomPoisson_homWronskianBracket hD
  exact hTP.isTransposedHomPoissonRep_regular
    (isMultiplicativeHomAlg_id _) (isMultiplicativeHomAlg_id _)

/-- Dual of the regular representation of `(dualNumMul R, dualNumBracket R, LinearMap.id)` fails
`IsTransposedHomPoissonRep` whenever `(3 : R) ≠ 0`. -/
theorem dualNum_regular_dual_not_isTransposedHomPoissonRep (h3 : (3 : R) ≠ 0) :
    ¬ IsTransposedHomPoissonRep (dualNumMul R) (dualNumBracket R) LinearMap.id
      (-dualNegTrans (leftAction (dualNumMul R)))
      (dualNegTrans (leftAction (dualNumBracket R)))
      (Module.Dual.transpose (LinearMap.id : Module.End R (Fin 2 → R))) := by
  intro h
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  let u : Module.Dual R (Fin 2 → R) := LinearMap.proj 1
  have h1 := LinearMap.congr_fun (h.two_nsmul_br_apply e₀ e₁ u) e₀
  simp only [LinearMap.id_apply, Module.Dual.transpose_apply, LinearMap.neg_apply, u, e₀, e₁] at h1
  norm_num at h1; apply h3
  calc (3 : R) = 2 + 1 := by norm_num
    _ = -1 + 1 := by rw [h1]
    _ = 0 := neg_add_cancel 1
end Witnesses

end LinearMap
