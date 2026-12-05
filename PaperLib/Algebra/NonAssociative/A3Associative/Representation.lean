module

public import PaperLib.Algebra.NonAssociative.A3Associative.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Representations, Dual Actions, Semi-Direct Products, and Matched Pairs

Representation theory of $A_3$-associative algebras over a commutative ring `R`: representations and
admissible representations (`IsRepresentation`, `IsAdmissibleRep`), associative bimodules, adjoint
representation `(leftMul R A, rightMul R A)`, equivalence (`IsRepEquiv`, `.conj`), dual actions
(`dualAction`) and dual/negated-dual characterizations, semi-direct products (`Semidirect l r`),
matched pairs and bicrossed products (`IsMatchedPair`, `Bicrossed lA rA lB rB`), and concrete
witnesses on `AdmissibleEx213 ℚ` and `NonAbelianLie2D ℚ`.

## Main declarations

- `PaperLib.A3Associative.IsRepresentation`, `PaperLib.A3Associative.isRepresentation_def`,
  `PaperLib.A3Associative.isRepresentation_iff`,
  `PaperLib.A3Associative.isRepresentation_iff_apply`,
  `PaperLib.A3Associative.isRepresentation_zero`, `PaperLib.A3Associative.IsAdmissibleRep`,
  `PaperLib.A3Associative.isAdmissibleRep_def`, `PaperLib.A3Associative.isAdmissibleRep_iff`,
  `PaperLib.A3Associative.isAdmissibleRep_iff_apply`, `PaperLib.A3Associative.isAdmissibleRep_zero`.
- `PaperLib.A3Associative.isRepresentation_of_assocBimodule`,
  `PaperLib.A3Associative.isAdmissibleRep_of_assocBimodule`,
  `PaperLib.A3Associative.isRepresentation_adjoint`,
  `PaperLib.A3Associative.isAdmissibleRep_adjoint_iff`,
  `PaperLib.A3Associative.isAdmissibleRep_adjoint`, `PaperLib.A3Associative.IsRepEquiv`,
  `PaperLib.A3Associative.IsRepEquiv.refl`, `PaperLib.A3Associative.IsRepEquiv.symm`,
  `PaperLib.A3Associative.IsRepEquiv.trans`, `PaperLib.A3Associative.IsRepresentation.conj`,
  `PaperLib.A3Associative.IsAdmissibleRep.conj`.
- `PaperLib.A3Associative.dualAction`,
  `PaperLib.A3Associative.IsRepresentation.isRepresentation_dual_iff`,
  `PaperLib.A3Associative.IsAdmissibleRep.dual`,
  `PaperLib.A3Associative.IsRepresentation.isRepresentation_negDual_iff`.
- `PaperLib.A3Associative.Semidirect`, `PaperLib.A3Associative.Semidirect.toProdEquiv`,
  `PaperLib.A3Associative.Semidirect.fstLinear`, `PaperLib.A3Associative.Semidirect.sndLinear`,
  `PaperLib.A3Associative.Semidirect.inl`, `PaperLib.A3Associative.Semidirect.inr`,
  `PaperLib.A3Associative.Semidirect.inlHom`, `PaperLib.A3Associative.Semidirect.fstHom`,
  `PaperLib.A3Associative.isRepresentation_iff_isA3Associative_semidirect`,
  `PaperLib.A3Associative.Semidirect.instIsA3Associative`, `IsAntiFlexible.semidirect_adjoint`,
  `IsAntiFlexible.semidirect_coadjoint`.
- `PaperLib.A3Associative.IsMatchedPair`, `PaperLib.A3Associative.IsMatchedPair.symm`,
  `PaperLib.A3Associative.isMatchedPair_zero`, `PaperLib.A3Associative.Bicrossed`,
  `PaperLib.A3Associative.Bicrossed.toProdEquiv`, `PaperLib.A3Associative.Bicrossed.inl`,
  `PaperLib.A3Associative.Bicrossed.inr`, `PaperLib.A3Associative.Bicrossed.inlHom`,
  `PaperLib.A3Associative.Bicrossed.inrHom`,
  `PaperLib.A3Associative.Bicrossed.isCompl_range_inl_range_inr`,
  `PaperLib.A3Associative.isMatchedPair_iff_isA3Associative_bicrossed`,
  `PaperLib.A3Associative.Bicrossed.instIsA3Associative`.
-/

public section

namespace PaperLib.A3Associative

section PrivateHelpers

private def cyclicAssoc {M : Type*} [NonUnitalNonAssocRing M] (u v w : M) : M :=
  associator u v w + associator v w u + associator w u v

private theorem isA3Associative_iff_cyclicAssoc {M : Type*} [NonUnitalNonAssocRing M] :
    IsA3Associative M ↔ ∀ u v w : M, cyclicAssoc u v w = 0 := ⟨fun h ↦ h.a3_assoc, fun h ↦ ⟨h⟩⟩

private lemma cyclicAssoc_cycle {M : Type*} [NonUnitalNonAssocRing M] (u v w : M) :
    cyclicAssoc u v w = cyclicAssoc v w u := by simp only [cyclicAssoc]; abel

private lemma cyclicAssoc_cycle₂ {M : Type*} [NonUnitalNonAssocRing M] (u v w : M) :
    cyclicAssoc u v w = cyclicAssoc w u v := by simp only [cyclicAssoc]; abel

private lemma cyclicAssoc_add₃_eq_zero {M : Type*} [NonUnitalNonAssocRing M]
    {x₁ x₂ y₁ y₂ z₁ z₂ : M}
    (h111 : cyclicAssoc x₁ y₁ z₁ = 0) (h112 : cyclicAssoc x₁ y₁ z₂ = 0)
    (h121 : cyclicAssoc x₁ y₂ z₁ = 0) (h211 : cyclicAssoc x₂ y₁ z₁ = 0)
    (h122 : cyclicAssoc x₁ y₂ z₂ = 0) (h212 : cyclicAssoc x₂ y₁ z₂ = 0)
    (h221 : cyclicAssoc x₂ y₂ z₁ = 0) (h222 : cyclicAssoc x₂ y₂ z₂ = 0) :
    cyclicAssoc (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = 0 := by
  have hadd : cyclicAssoc (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) =
      cyclicAssoc x₁ y₁ z₁ + cyclicAssoc x₁ y₁ z₂ + cyclicAssoc x₁ y₂ z₁ +
        cyclicAssoc x₂ y₁ z₁ + cyclicAssoc x₁ y₂ z₂ + cyclicAssoc x₂ y₁ z₂ +
        cyclicAssoc x₂ y₂ z₁ + cyclicAssoc x₂ y₂ z₂ := by
    simp only [cyclicAssoc, associator_apply, add_mul, mul_add]; abel
  rw [hadd, h111, h112, h121, h211, h122, h212, h221, h222]; simp

end PrivateHelpers

/-! ### 1. Representations, Admissible Representations, and Equivalence -/

section RepDefs
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- A pair `l, r : A →ₗ[R] Module.End R V` is a *representation* of `A` on `V` if for all
`x, y : A`, `l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x = 0`. -/
@[expose] def IsRepresentation (l r : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x = 0

/-- Definitional formula for `A3Associative.IsRepresentation`. -/
theorem isRepresentation_def (l r : A →ₗ[R] Module.End R V) : IsRepresentation l r = (∀ x y : A,
    l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x = 0) := rfl

@[grind =] theorem isRepresentation_iff {l r : A →ₗ[R] Module.End R V} :
    IsRepresentation l r ↔ ∀ x y : A,
      l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x = 0 := Iff.rfl

/-- Pointwise characterization of `A3Associative.IsRepresentation`. -/
theorem isRepresentation_iff_apply {l r : A →ₗ[R] Module.End R V} :
    IsRepresentation l r ↔ ∀ x y : A, ∀ v : V,
      l (x * y) v - r (x * y) v + r x (l y v) - l x (l y v) + r y (r x v) - l y (r x v) = 0 := by
  simp only [isRepresentation_iff, LinearMap.ext_iff, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.zero_apply]

/-- Pointwise identity of a representation `h : IsRepresentation l r`. -/
theorem IsRepresentation.rep_apply {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation l r)
    (x y : A) (v : V) :
    l (x * y) v - r (x * y) v + r x (l y v) - l x (l y v) + r y (r x v) - l y (r x v) = 0 :=
  isRepresentation_iff_apply.mp h x y v

/-- The trivial zero action `(0, 0)` is a representation of `A` on `V`. -/
theorem isRepresentation_zero :
    IsRepresentation (0 : A →ₗ[R] Module.End R V) 0 := fun _ _ ↦ by simp

/-- A pair `l, r : A →ₗ[R] Module.End R V` satisfies *admissible representation* compatibility
on `V` if for all `x, y : A`, `r y ∘ₗ l x - l x ∘ₗ r y + r x ∘ₗ l y - l y ∘ₗ r x = 0`. -/
@[expose] def IsAdmissibleRep (l r : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, r y ∘ₗ l x - l x ∘ₗ r y + r x ∘ₗ l y - l y ∘ₗ r x = 0

/-- Definitional formula for `A3Associative.IsAdmissibleRep`. -/
theorem isAdmissibleRep_def (l r : A →ₗ[R] Module.End R V) : IsAdmissibleRep l r =
    (∀ x y : A, r y ∘ₗ l x - l x ∘ₗ r y + r x ∘ₗ l y - l y ∘ₗ r x = 0) := rfl

@[grind =] theorem isAdmissibleRep_iff {l r : A →ₗ[R] Module.End R V} :
    IsAdmissibleRep l r ↔
      ∀ x y : A, r y ∘ₗ l x - l x ∘ₗ r y + r x ∘ₗ l y - l y ∘ₗ r x = 0 := Iff.rfl

/-- Pointwise characterization of `A3Associative.IsAdmissibleRep`. -/
theorem isAdmissibleRep_iff_apply {l r : A →ₗ[R] Module.End R V} :
    IsAdmissibleRep l r ↔
      ∀ x y : A, ∀ v : V, r y (l x v) - l x (r y v) + r x (l y v) - l y (r x v) = 0 := by
  simp only [isAdmissibleRep_iff, LinearMap.ext_iff, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.zero_apply]

/-- Pointwise identity of an admissible representation `h : IsAdmissibleRep l r`. -/
theorem IsAdmissibleRep.adm_apply {l r : A →ₗ[R] Module.End R V} (h : IsAdmissibleRep l r)
    (x y : A) (v : V) : r y (l x v) - l x (r y v) + r x (l y v) - l y (r x v) = 0 :=
  isAdmissibleRep_iff_apply.mp h x y v

/-- The trivial zero action `(0, 0)` satisfies `IsAdmissibleRep`. -/
theorem isAdmissibleRep_zero :
    IsAdmissibleRep (0 : A →ₗ[R] Module.End R V) 0 := fun _ _ ↦ by simp

end RepDefs

section AssocBimodule
variable {R A V : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Every associative bimodule `(l, r)` over an associative non-unital `R`-algebra `A` is a
representation of `A` as an $A_3$-associative algebra. -/
theorem isRepresentation_of_assocBimodule {l r : A →ₗ[R] Module.End R V}
    (hl : ∀ x y : A, l (x * y) = l x ∘ₗ l y) (hr : ∀ x y : A, r (x * y) = r y ∘ₗ r x)
    (hcomm : ∀ x y : A, l x ∘ₗ r y = r y ∘ₗ l x) : IsRepresentation l r := fun x y ↦ by
  rw [hl x y, hr x y, ← hcomm y x]; abel

/-- Every pair of commuting actions `(l, r)` over an associative non-unital `R`-algebra `A`
satisfies `IsAdmissibleRep l r`. -/
theorem isAdmissibleRep_of_assocBimodule {l r : A →ₗ[R] Module.End R V}
    (hcomm : ∀ x y : A, l x ∘ₗ r y = r y ∘ₗ l x) : IsAdmissibleRep l r := fun x y ↦ by
  rw [← hcomm x y, ← hcomm y x]; abel

end AssocBimodule

section AdjointRep
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The **adjoint representation** `(leftMul R A, rightMul R A)` of an $A_3$-associative
`R`-algebra `A` on itself. -/
theorem isRepresentation_adjoint [IsA3Associative A] :
    IsRepresentation (leftMul R A) (rightMul R A) := by
  rw [isRepresentation_iff_apply]; intro x y z; simp only [leftMul_apply, rightMul_apply]
  have ha := IsA3Associative.a3_assoc x y z; simp only [associator_apply] at ha
  calc (x * y) * z - z * (x * y) + (y * z) * x - x * (y * z) + (z * x) * y - y * (z * x)
      = ((x * y) * z - x * (y * z)) + ((y * z) * x - y * (z * x)) +
          ((z * x) * y - z * (x * y)) := by abel
    _ = 0 := ha

/-- The adjoint pair `(leftMul R A, rightMul R A)` satisfies `IsAdmissibleRep` iff `A` is
anti-flexible (`IsAntiFlexible A`). -/
theorem isAdmissibleRep_adjoint_iff :
    IsAdmissibleRep (leftMul R A) (rightMul R A) ↔ IsAntiFlexible A := by
  rw [isAdmissibleRep_iff_apply, isAntiFlexible_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hx := h x y z; simp only [leftMul_apply, rightMul_apply] at hx
    exact sub_eq_zero.mp (by rw [← hx]; abel)
  · simp only [leftMul_apply, rightMul_apply]
    have hx := sub_eq_zero.mpr (h x y z); rw [← hx]; abel

/-- For an anti-flexible `R`-algebra `A`, `(leftMul R A, rightMul R A)` satisfies
`IsAdmissibleRep`. -/
theorem isAdmissibleRep_adjoint [IsAntiFlexible A] :
    IsAdmissibleRep (leftMul R A) (rightMul R A) :=
  (isAdmissibleRep_adjoint_iff R A).mpr inferInstance

end AdjointRep

section RepEquiv
variable {R A V V' : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

/-- Equivalence of pairs `(l, r)` on `V` and `(l', r')` on `V'` along `φ : V ≃ₗ[R] V'`. -/
@[expose] def IsRepEquiv (l r : A →ₗ[R] Module.End R V) (l' r' : A →ₗ[R] Module.End R V')
    (φ : V ≃ₗ[R] V') : Prop :=
  ∀ x : A, ∀ v : V, φ (l x v) = l' x (φ v) ∧ φ (r x v) = r' x (φ v)

/-- Definitional formula for `A3Associative.IsRepEquiv`. -/
theorem isRepEquiv_def (l r : A →ₗ[R] Module.End R V) (l' r' : A →ₗ[R] Module.End R V')
    (φ : V ≃ₗ[R] V') : IsRepEquiv l r l' r' φ =
      (∀ x : A, ∀ v : V, φ (l x v) = l' x (φ v) ∧ φ (r x v) = r' x (φ v)) := rfl

@[grind =] theorem isRepEquiv_iff {l r : A →ₗ[R] Module.End R V}
    {l' r' : A →ₗ[R] Module.End R V'} {φ : V ≃ₗ[R] V'} : IsRepEquiv l r l' r' φ ↔
      ∀ x : A, ∀ v : V, φ (l x v) = l' x (φ v) ∧ φ (r x v) = r' x (φ v) := Iff.rfl

/-- Left equivariance of `IsRepEquiv`: `φ (l x v) = l' x (φ v)`. -/
theorem IsRepEquiv.map_l {l r : A →ₗ[R] Module.End R V} {l' r' : A →ₗ[R] Module.End R V'}
    {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ) (x : A) (v : V) :
    φ (l x v) = l' x (φ v) := (h x v).1

/-- Right equivariance of `IsRepEquiv`: `φ (r x v) = r' x (φ v)`. -/
theorem IsRepEquiv.map_r {l r : A →ₗ[R] Module.End R V} {l' r' : A →ₗ[R] Module.End R V'}
    {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ) (x : A) (v : V) :
    φ (r x v) = r' x (φ v) := (h x v).2

/-- Reflexivity of `IsRepEquiv` along `LinearEquiv.refl R V`. -/
theorem IsRepEquiv.refl (l r : A →ₗ[R] Module.End R V) :
    IsRepEquiv l r l r (LinearEquiv.refl R V) := fun _ _ ↦ ⟨rfl, rfl⟩

/-- Symmetry of `IsRepEquiv` along `φ.symm`. -/
theorem IsRepEquiv.symm {l r : A →ₗ[R] Module.End R V} {l' r' : A →ₗ[R] Module.End R V'}
    {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ) : IsRepEquiv l' r' l r φ.symm := fun x v' ↦
  ⟨φ.injective (by simp only [LinearEquiv.apply_symm_apply, h.map_l]),
   φ.injective (by simp only [LinearEquiv.apply_symm_apply, h.map_r])⟩

/-- Transitivity of `IsRepEquiv` along `φ.trans ψ`. -/
theorem IsRepEquiv.trans {V'' : Type*} [AddCommGroup V''] [Module R V'']
    {l r : A →ₗ[R] Module.End R V} {l' r' : A →ₗ[R] Module.End R V'}
    {l'' r'' : A →ₗ[R] Module.End R V''} {φ : V ≃ₗ[R] V'} {ψ : V' ≃ₗ[R] V''}
    (h1 : IsRepEquiv l r l' r' φ) (h2 : IsRepEquiv l' r' l'' r'' ψ) :
    IsRepEquiv l r l'' r'' (φ.trans ψ) := fun x v ↦
  ⟨by simp only [LinearEquiv.trans_apply, h1.map_l, h2.map_l],
   by simp only [LinearEquiv.trans_apply, h1.map_r, h2.map_r]⟩

/-- Conjugation by `φ : V ≃ₗ[R] V'` yields an `IsRepEquiv`. -/
theorem isRepEquiv_conj (l r : A →ₗ[R] Module.End R V) (φ : V ≃ₗ[R] V') :
    IsRepEquiv l r (φ.conj.toLinearMap ∘ₗ l) (φ.conj.toLinearMap ∘ₗ r) φ := fun x v ↦ by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply,
    LinearEquiv.symm_apply_apply, and_self]

/-- Representation equivalence preserves `IsRepresentation`. -/
theorem IsRepEquiv.isRepresentation_iff {l r : A →ₗ[R] Module.End R V}
    {l' r' : A →ₗ[R] Module.End R V'} {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ) :
    IsRepresentation l r ↔ IsRepresentation l' r' := by
  rw [isRepresentation_iff_apply, isRepresentation_iff_apply]
  refine ⟨fun hl x y v' ↦ ?_, fun hr x y v ↦ φ.injective ?_⟩
  · simpa only [map_sub, map_add, map_zero, h.map_l, h.map_r, LinearEquiv.apply_symm_apply] using
      congrArg φ (hl x y (φ.symm v'))
  · simpa only [map_sub, map_add, map_zero, h.map_l, h.map_r] using hr x y (φ v)

/-- Representation equivalence preserves `IsAdmissibleRep`. -/
theorem IsRepEquiv.isAdmissibleRep_iff {l r : A →ₗ[R] Module.End R V}
    {l' r' : A →ₗ[R] Module.End R V'} {φ : V ≃ₗ[R] V'} (h : IsRepEquiv l r l' r' φ) :
    IsAdmissibleRep l r ↔ IsAdmissibleRep l' r' := by
  rw [isAdmissibleRep_iff_apply, isAdmissibleRep_iff_apply]
  refine ⟨fun hl x y v' ↦ ?_, fun hr x y v ↦ φ.injective ?_⟩
  · simpa only [map_sub, map_add, map_zero, h.map_l, h.map_r, LinearEquiv.apply_symm_apply] using
      congrArg φ (hl x y (φ.symm v'))
  · simpa only [map_sub, map_add, map_zero, h.map_l, h.map_r] using hr x y (φ v)

/-- Transport a representation `(l, r)` on `V` along `φ : V ≃ₗ[R] V'`. -/
theorem IsRepresentation.conj {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation l r)
    (φ : V ≃ₗ[R] V') : IsRepresentation (φ.conj.toLinearMap ∘ₗ l) (φ.conj.toLinearMap ∘ₗ r) :=
  (isRepEquiv_conj l r φ).isRepresentation_iff.mp h

/-- Transport an admissible representation `(l, r)` on `V` along `φ : V ≃ₗ[R] V'`. -/
theorem IsAdmissibleRep.conj {l r : A →ₗ[R] Module.End R V} (h : IsAdmissibleRep l r)
    (φ : V ≃ₗ[R] V') : IsAdmissibleRep (φ.conj.toLinearMap ∘ₗ l) (φ.conj.toLinearMap ∘ₗ r) :=
  (isRepEquiv_conj l r φ).isAdmissibleRep_iff.mp h

end RepEquiv

/-! ### 2. Dual Actions and Dual Representations -/

section DualAction
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Local shortcut to `LinearMap.addCommGroup` so negation and subtraction on
`A →ₗ[R] Module.End R (Module.Dual R V)` synthesize at `maxSynthPendingDepth = 1`. -/
local instance instAddCommGroupDualAction : AddCommGroup (Module.Dual R V) :=
  LinearMap.addCommGroup

/-- Dual operator family `f* : A →ₗ[R] Module.End R (Module.Dual R V)` defined by
`dualAction f x ξ v = ξ (f x v)` (that is, `Module.Dual.transpose ∘ₗ f`). -/
@[expose] def dualAction (f : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  Module.Dual.transpose ∘ₗ f

/-- Definitional formula for `A3Associative.dualAction`. -/
theorem dualAction_def (f : A →ₗ[R] Module.End R V) :
    dualAction f = Module.Dual.transpose ∘ₗ f := rfl

@[simp, grind =] theorem dualAction_apply (f : A →ₗ[R] Module.End R V) (x : A)
    (ξ : Module.Dual R V) (v : V) : dualAction f x ξ v = ξ (f x v) := rfl

/-- Pointwise identity `dualAction f x = (f x).dualMap`. -/
theorem dualAction_eq_dualMap (f : A →ₗ[R] Module.End R V) (x : A) :
    dualAction f x = (f x).dualMap := rfl

@[simp, grind =] theorem dualAction_zero : dualAction (0 : A →ₗ[R] Module.End R V) = 0 := by
  ext x ξ v; simp

@[simp, grind =] theorem dualAction_add (f g : A →ₗ[R] Module.End R V) :
    dualAction (f + g) = dualAction f + dualAction g := by ext x ξ v; simp

@[simp, grind =] theorem dualAction_neg (f : A →ₗ[R] Module.End R V) :
    dualAction (-f) = -dualAction f := by ext x ξ v; simp

@[simp, grind =] theorem dualAction_sub (f g : A →ₗ[R] Module.End R V) :
    dualAction (f - g) = dualAction f - dualAction g := by ext x ξ v; simp

/-- Contravariance of `dualAction`: `dualAction f x ∘ₗ dualAction g y = (g y ∘ₗ f x).dualMap`. -/
theorem dualAction_comp (f g : A →ₗ[R] Module.End R V) (x y : A) :
    dualAction f x ∘ₗ dualAction g y = (g y ∘ₗ f x).dualMap := rfl

end DualAction

section DualRep
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Local shortcut to `LinearMap.addCommGroup` so negation on
`A →ₗ[R] Module.End R (Module.Dual R V)` synthesizes at `maxSynthPendingDepth = 1`. -/
local instance instAddCommGroupDualRep : AddCommGroup (Module.Dual R V) :=
  LinearMap.addCommGroup

private lemma injective_dual_eval_of_free [Module.Free R V] :
    Function.Injective (Module.Dual.eval R V) := by
  intro v₁ v₂ h; let b := Module.Free.chooseBasis R V; apply b.repr.injective; ext i
  have hi := congrArg (fun f : Module.Dual R (Module.Dual R V) ↦ f (b.coord i)) h
  simpa only [Module.Dual.eval_apply, Module.Basis.coord_apply] using hi

private lemma dualAction_rep_apply (l r : A →ₗ[R] Module.End R V) (x y : A)
    (ξ : Module.Dual R V) (v : V) :
    (dualAction r (x * y) ξ - dualAction l (x * y) ξ + dualAction l x (dualAction r y ξ) -
        dualAction r x (dualAction r y ξ) + dualAction l y (dualAction l x ξ) -
        dualAction r y (dualAction l x ξ)) v =
      ξ ((r y ∘ₗ l x - l x ∘ₗ r y + r x ∘ₗ l y - l y ∘ₗ r x) v -
        (l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x) v) := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, dualAction_apply,
    map_sub, map_add]; abel

private lemma dualAction_neg_rep_apply (l r : A →ₗ[R] Module.End R V) (x y : A)
    (ξ : Module.Dual R V) (v : V) :
    ((-dualAction r) (x * y) ξ - (-dualAction l) (x * y) ξ +
        (-dualAction l) x ((-dualAction r) y ξ) - (-dualAction r) x ((-dualAction r) y ξ) +
        (-dualAction l) y ((-dualAction l) x ξ) - (-dualAction r) y ((-dualAction l) x ξ)) v =
      ξ ((l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x) v +
        ((r y ∘ₗ l x - l x ∘ₗ r y - (r x ∘ₗ l y - l y ∘ₗ r x)) v -
          (2 • (r y ∘ₗ r x) - 2 • (l x ∘ₗ l y)) v)) := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    dualAction_apply, two_nsmul, map_sub, map_add]; abel

/-- Unconditional sufficiency: if `(l, r)` is an admissible representation of `A` on `V`, then
`(dualAction r, dualAction l)` is a representation of `A` on `Module.Dual R V`. -/
theorem IsRepresentation.isRepresentation_dual {l r : A →ₗ[R] Module.End R V}
    (h : IsRepresentation l r) (hadm : IsAdmissibleRep l r) :
    IsRepresentation (dualAction r) (dualAction l) := by
  rw [isRepresentation_iff_apply]; intro x y ξ; ext v
  rw [LinearMap.zero_apply, dualAction_rep_apply, hadm x y, h x y, LinearMap.zero_apply,
    sub_zero, map_zero]

/-- If `(l, r)` satisfies `IsAdmissibleRep`, then `(dualAction r, dualAction l)` also satisfies
`IsAdmissibleRep`. -/
theorem IsAdmissibleRep.dual_self {l r : A →ₗ[R] Module.End R V} (hadm : IsAdmissibleRep l r) :
    IsAdmissibleRep (dualAction r) (dualAction l) := by
  rw [isAdmissibleRep_iff_apply]; intro x y ξ; ext v
  have ha := congrArg ξ (hadm.adm_apply y x v); rw [map_zero] at ha
  simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply, LinearMap.zero_apply,
    map_sub, map_add] at ha ⊢
  rw [← ha]

/-- **Dual representation characterization**: assuming `IsRepresentation l r` and injectivity of
`Module.Dual.eval R V`, `(dualAction r, dualAction l)` is a representation iff `(l, r)` is
admissible. -/
theorem IsRepresentation.isRepresentation_dual_iff {l r : A →ₗ[R] Module.End R V}
    (h : IsRepresentation l r) (hEval : Function.Injective (Module.Dual.eval R V)) :
    IsRepresentation (dualAction r) (dualAction l) ↔ IsAdmissibleRep l r := by
  refine ⟨fun hd ↦ isAdmissibleRep_iff.mpr fun x y ↦ LinearMap.ext fun v ↦ hEval ?_,
    fun hadm ↦ h.isRepresentation_dual hadm⟩
  ext ξ; have h0 := DFunLike.congr_fun (hd.rep_apply x y ξ) v
  rw [dualAction_rep_apply, h x y, LinearMap.zero_apply, sub_zero] at h0
  simpa only [Module.Dual.eval_apply, LinearMap.zero_apply, map_zero] using h0

/-- Free-module specialization of `IsRepresentation.isRepresentation_dual_iff`. -/
theorem IsRepresentation.isRepresentation_dual_iff_of_free [Module.Free R V]
    {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation l r) :
    IsRepresentation (dualAction r) (dualAction l) ↔ IsAdmissibleRep l r :=
  h.isRepresentation_dual_iff injective_dual_eval_of_free

/-- **Admissible dual representation**: if `(l, r)` is an admissible representation of `A` on `V`,
then `(dualAction r, dualAction l)` is an admissible representation on `Module.Dual R V`. -/
theorem IsAdmissibleRep.dual {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation l r)
    (hadm : IsAdmissibleRep l r) : IsRepresentation (dualAction r) (dualAction l) ∧
      IsAdmissibleRep (dualAction r) (dualAction l) :=
  ⟨h.isRepresentation_dual hadm, hadm.dual_self⟩

/-- Unconditional sufficiency for negated dual actions `(-l*, -r*)`. -/
theorem IsRepresentation.isRepresentation_negDual {l r : A →ₗ[R] Module.End R V}
    (h : IsRepresentation l r) (hneg : ∀ x y : A,
      r y ∘ₗ l x - l x ∘ₗ r y - (r x ∘ₗ l y - l y ∘ₗ r x) =
        2 • (r y ∘ₗ r x) - 2 • (l x ∘ₗ l y)) :
    IsRepresentation (-dualAction r) (-dualAction l) := by
  rw [isRepresentation_iff_apply]; intro x y ξ; ext v
  have hxy := DFunLike.congr_fun (hneg x y) v
  rw [LinearMap.zero_apply, dualAction_neg_rep_apply, h x y, LinearMap.zero_apply, zero_add]
  simpa [sub_eq_zero] using congrArg ξ (sub_eq_zero.mpr hxy)

/-- **Negated dual representation characterization**: assuming `IsRepresentation l r` and
injectivity of `Module.Dual.eval R V`, `(-dualAction r, -dualAction l)` is a representation iff
`[r y, l x] - [r x, l y] = 2 • (r y ∘ₗ r x) - 2 • (l x ∘ₗ l y)` for all `x, y : A`. -/
theorem IsRepresentation.isRepresentation_negDual_iff {l r : A →ₗ[R] Module.End R V}
    (h : IsRepresentation l r) (hEval : Function.Injective (Module.Dual.eval R V)) :
    IsRepresentation (-dualAction r) (-dualAction l) ↔
      ∀ x y : A, r y ∘ₗ l x - l x ∘ₗ r y - (r x ∘ₗ l y - l y ∘ₗ r x) =
        2 • (r y ∘ₗ r x) - 2 • (l x ∘ₗ l y) := by
  refine ⟨fun hd x y ↦ LinearMap.ext fun v ↦ sub_eq_zero.mp (hEval ?_),
    fun hneg ↦ h.isRepresentation_negDual hneg⟩
  ext ξ; have h0 := DFunLike.congr_fun (hd.rep_apply x y ξ) v
  rw [dualAction_neg_rep_apply, h x y, LinearMap.zero_apply, zero_add] at h0
  simpa only [Module.Dual.eval_apply, LinearMap.sub_apply, LinearMap.zero_apply, map_zero] using h0

/-- Free-module specialization of `IsRepresentation.isRepresentation_negDual_iff`. -/
theorem IsRepresentation.isRepresentation_negDual_iff_of_free [Module.Free R V]
    {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation l r) :
    IsRepresentation (-dualAction r) (-dualAction l) ↔
      ∀ x y : A, r y ∘ₗ l x - l x ∘ₗ r y - (r x ∘ₗ l y - l y ∘ₗ r x) =
        2 • (r y ∘ₗ r x) - 2 • (l x ∘ₗ l y) :=
  h.isRepresentation_negDual_iff injective_dual_eval_of_free

end DualRep

/-! ### 3. Semi-Direct Products `Semidirect l r` -/

section SemidirectCarrier
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Bundled semi-direct product `A ⋉_{l, r} V` associated to `l, r : A →ₗ[R] Module.End R V`, with
multiplication `(x, u) * (y, v) = (x * y, l x v + r y u)`. -/
@[ext]
structure Semidirect (l r : A →ₗ[R] Module.End R V) where
  /-- First component in `A`. -/
  fst : A
  /-- Second component in `V`. -/
  snd : V

namespace Semidirect
variable {l r : A →ₗ[R] Module.End R V}
local notation "S" => Semidirect l r

/-- Zero element of `Semidirect l r`. -/
instance instZero : Zero S := ⟨⟨0, 0⟩⟩

/-- Inhabited witness `0` on `Semidirect l r`. -/
instance instInhabited : Inhabited S := ⟨0⟩

/-- Addition on `Semidirect l r`. -/
instance instAdd : Add S := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Negation on `Semidirect l r`. -/
instance instNeg : Neg S := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Subtraction on `Semidirect l r`. -/
instance instSub : Sub S := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

/-- Natural-number scalar multiplication on `Semidirect l r`. -/
instance instSMulNat : SMul ℕ S := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩

/-- Integer scalar multiplication on `Semidirect l r`. -/
instance instSMulInt : SMul ℤ S := ⟨fun z u ↦ ⟨z • u.fst, z • u.snd⟩⟩

/-- `R`-scalar multiplication on `Semidirect l r`. -/
instance instSMul : SMul R S := ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩

/-- Multiplication `(x, u) * (y, v) = (x * y, l x v + r y u)` on `Semidirect l r`. -/
instance instMul : Mul S := ⟨fun u v ↦ ⟨u.fst * v.fst, l u.fst v.snd + r v.fst u.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : S).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : S).snd = 0 := rfl

@[simp, grind =] theorem add_fst (u v : S) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem add_snd (u v : S) : (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem neg_fst (u : S) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem neg_snd (u : S) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem sub_fst (u v : S) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem sub_snd (u v : S) : (u - v).snd = u.snd - v.snd := rfl

@[simp] theorem nsmul_fst (n : ℕ) (u : S) : (n • u).fst = n • u.fst := rfl

@[simp] theorem nsmul_snd (n : ℕ) (u : S) : (n • u).snd = n • u.snd := rfl

@[simp] theorem zsmul_fst (z : ℤ) (u : S) : (z • u).fst = z • u.fst := rfl

@[simp] theorem zsmul_snd (z : ℤ) (u : S) : (z • u).snd = z • u.snd := rfl

@[simp, grind =] theorem smul_fst (c : R) (u : S) : (c • u).fst = c • u.fst := rfl

@[simp, grind =] theorem smul_snd (c : R) (u : S) : (c • u).snd = c • u.snd := rfl

@[simp, grind =] theorem mul_fst (u v : S) : (u * v).fst = u.fst * v.fst := rfl

@[simp, grind =] theorem mul_snd (u v : S) : (u * v).snd = l u.fst v.snd + r v.fst u.snd := rfl

/-- Equality in `Semidirect` from equality of underlying pairs in `A × V`. -/
theorem ext_of_prod {u v : S} (h : (u.fst, u.snd) = (v.fst, v.snd)) : u = v :=
  Semidirect.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Additive commutative group structure on `Semidirect l r`. -/
instance instAddCommGroup : AddCommGroup S :=
  Function.Injective.addCommGroup (fun u ↦ (u.fst, u.snd)) (fun _ _ ↦ ext_of_prod)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `Semidirect l r`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing S where
  __ := instAddCommGroup
  left_distrib u v w := by
    ext; · simp [mul_add]
    · simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel
  right_distrib u v w := by
    ext; · simp [add_mul]
    · simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp

/-- `R`-module structure on `Semidirect l r`. -/
instance instModule : Module R S :=
  Function.Injective.module R
    { toFun := fun u ↦ (u.fst, u.snd), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ext_of_prod) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `Semidirect l r`. -/
instance instIsScalarTower [IsScalarTower R A A] : IsScalarTower R S S where
  smul_assoc c u v := by
    change (c • u) * v = c • (u * v)
    ext; · simp [smul_mul_assoc]
    · simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]

/-- Right scalar commutativity on `Semidirect l r`. -/
instance instSMulCommClass [SMulCommClass R A A] : SMulCommClass R S S where
  smul_comm c u v := by
    change c • (u * v) = u * (c • v)
    ext; · simp [mul_smul_comm]
    · simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]

variable (l r) in
/-- Canonical `R`-linear equivalence `Semidirect l r ≃ₗ[R] A × V`. -/
@[expose] def toProdEquiv : S ≃ₗ[R] A × V :=
  { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toProdEquiv_apply (u : S) : toProdEquiv l r u = (u.fst, u.snd) := rfl

@[simp, grind =] theorem toProdEquiv_symm_fst (p : A × V) :
    ((toProdEquiv l r).symm p).fst = p.1 := rfl

@[simp, grind =] theorem toProdEquiv_symm_snd (p : A × V) :
    ((toProdEquiv l r).symm p).snd = p.2 := rfl

variable (l r) in
/-- First projection `Semidirect l r →ₗ[R] A`. -/
@[expose]
def fstLinear : S →ₗ[R] A := { toFun := fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem fstLinear_apply (u : S) : fstLinear l r u = u.fst := rfl

variable (l r) in
/-- Second projection `Semidirect l r →ₗ[R] V`. -/
@[expose]
def sndLinear : S →ₗ[R] V := { toFun := snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem sndLinear_apply (u : S) : sndLinear l r u = u.snd := rfl

variable (l r) in
/-- Canonical left `R`-linear inclusion `x ↦ (x, 0)` of `A` into `Semidirect l r`. -/
@[expose] def inl : A →ₗ[R] S :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inl_fst (x : A) : (inl l r x).fst = x := rfl

@[simp, grind =] theorem inl_snd (x : A) : (inl l r x).snd = 0 := rfl

variable (l r) in
/-- Canonical right `R`-linear inclusion `v ↦ (0, v)` of `V` into `Semidirect l r`. -/
@[expose] def inr : V →ₗ[R] S :=
  { toFun := fun v ↦ ⟨0, v⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inr_fst (v : V) : (inr l r v).fst = 0 := rfl

@[simp, grind =] theorem inr_snd (v : V) : (inr l r v).snd = v := rfl

variable (l r) in
/-- Canonical left inclusion `A →ₙₐ[R] Semidirect l r` as a non-unital `R`-algebra hom. -/
@[expose] def inlHom : A →ₙₐ[R] S :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_zero' := by ext <;> simp,
    map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp,
    map_mul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inlHom_apply (x : A) : inlHom l r x = inl l r x := rfl

variable (l r) in
/-- Canonical first projection `Semidirect l r →ₙₐ[R] A` as a non-unital `R`-algebra hom. -/
@[expose] def fstHom : S →ₙₐ[R] A :=
  { toFun := fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem fstHom_apply (u : S) : fstHom l r u = u.fst := rfl

/-- Decomposition `u = inl u.fst + inr u.snd` in `Semidirect l r`. -/
theorem inl_fst_add_inr_snd (u : S) : inl l r u.fst + inr l r u.snd = u := by ext <;> simp

@[simp, grind =] theorem inl_mul_inr (x : A) (v : V) :
    inl l r x * inr l r v = inr l r (l x v) := by ext <;> simp

@[simp, grind =] theorem inr_mul_inl (v : V) (y : A) :
    inr l r v * inl l r y = inr l r (r y v) := by ext <;> simp

@[simp, grind =] theorem inr_mul_inr (v w : V) : inr l r v * inr l r w = 0 := by ext <;> simp

/-- `Semidirect l r` is a free `R`-module whenever `A` and `V` are free `R`-modules. -/
instance instModuleFree [Module.Free R A] [Module.Free R V] : Module.Free R S :=
  Module.Free.of_equiv (toProdEquiv l r).symm

/-- `Semidirect l r` is a finitely generated `R`-module whenever `A` and `V` are finitely
generated `R`-modules. -/
instance instModuleFinite [Module.Finite R A] [Module.Finite R V] : Module.Finite R S :=
  Module.Finite.equiv (toProdEquiv l r).symm

end Semidirect

private lemma semidirect_cyclicAssoc_inl_inl_inl {l r : A →ₗ[R] Module.End R V} (x y z : A) :
    cyclicAssoc (Semidirect.inl l r x) (Semidirect.inl l r y) (Semidirect.inl l r z) =
      Semidirect.inl l r (cyclicAssoc x y z) := by ext <;> simp [cyclicAssoc, associator_apply]

private lemma semidirect_cyclicAssoc_inl_inl_inr {l r : A →ₗ[R] Module.End R V} (x y : A)
    (w : V) :
    cyclicAssoc (Semidirect.inl l r x) (Semidirect.inl l r y) (Semidirect.inr l r w) =
      Semidirect.inr l r
        ((l (x * y) - r (x * y) + r x ∘ₗ l y - l x ∘ₗ l y + r y ∘ₗ r x - l y ∘ₗ r x) w) := by
  ext <;> simp [cyclicAssoc, associator_apply]; abel

private lemma semidirect_cyclicAssoc_inl_inr_inr {l r : A →ₗ[R] Module.End R V} (x : A)
    (v w : V) :
    cyclicAssoc (Semidirect.inl l r x) (Semidirect.inr l r v) (Semidirect.inr l r w) = 0 := by
  ext <;> simp [cyclicAssoc, associator_apply]

private lemma semidirect_cyclicAssoc_inr_inr_inr {l r : A →ₗ[R] Module.End R V} (u v w : V) :
    cyclicAssoc (Semidirect.inr l r u) (Semidirect.inr l r v) (Semidirect.inr l r w) = 0 := by
  ext <;> simp [cyclicAssoc, associator_apply]

/-- Unconditional characterization of $A_3$-associativity of `Semidirect l r`: `Semidirect l r` is
$A_3$-associative iff `A` is $A_3$-associative and `(l, r)` is a representation. -/
theorem isA3Associative_semidirect_iff {l r : A →ₗ[R] Module.End R V} :
    IsA3Associative (Semidirect l r) ↔ IsA3Associative A ∧ IsRepresentation l r := by
  rw [isA3Associative_iff_cyclicAssoc, isA3Associative_iff_cyclicAssoc, isRepresentation_iff_apply]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_, fun x y w ↦ ?_⟩, fun ⟨hA, hRep⟩ u v w ↦ ?_⟩
  · have hx := congrArg Semidirect.fst
      (h (Semidirect.inl l r x) (Semidirect.inl l r y) (Semidirect.inl l r z))
    rwa [semidirect_cyclicAssoc_inl_inl_inl] at hx
  · have hw := congrArg Semidirect.snd
      (h (Semidirect.inl l r x) (Semidirect.inl l r y) (Semidirect.inr l r w))
    simpa [semidirect_cyclicAssoc_inl_inl_inr] using hw
  · have h_aab (x y : A) (c : V) :
        cyclicAssoc (Semidirect.inl l r x) (Semidirect.inl l r y) (Semidirect.inr l r c) = 0 := by
      rw [semidirect_cyclicAssoc_inl_inl_inr]
      simpa using congrArg (Semidirect.inr l r) (hRep x y c)
    rw [← Semidirect.inl_fst_add_inr_snd u, ← Semidirect.inl_fst_add_inr_snd v,
      ← Semidirect.inl_fst_add_inr_snd w]
    apply cyclicAssoc_add₃_eq_zero
    · rw [semidirect_cyclicAssoc_inl_inl_inl, hA u.fst v.fst w.fst, map_zero]
    · exact h_aab _ _ _
    · exact (cyclicAssoc_cycle₂ _ _ _).trans (h_aab _ _ _)
    · exact (cyclicAssoc_cycle _ _ _).trans (h_aab _ _ _)
    · exact semidirect_cyclicAssoc_inl_inr_inr _ _ _
    · exact (cyclicAssoc_cycle _ _ _).trans (semidirect_cyclicAssoc_inl_inr_inr _ _ _)
    · exact (cyclicAssoc_cycle₂ _ _ _).trans (semidirect_cyclicAssoc_inl_inr_inr _ _ _)
    · exact semidirect_cyclicAssoc_inr_inr_inr _ _ _

/-- **Semi-direct product characterization**: for an $A_3$-associative `R`-algebra `A`,
`(l, r)` is a representation of `A` on `V` iff `Semidirect l r` is $A_3$-associative. -/
theorem isRepresentation_iff_isA3Associative_semidirect [IsA3Associative A]
    {l r : A →ₗ[R] Module.End R V} : IsRepresentation l r ↔ IsA3Associative (Semidirect l r) := by
  rw [isA3Associative_semidirect_iff]; exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

/-- Automatic `IsA3Associative` instance on `Semidirect l r` when `[IsA3Associative A]` and
`[Fact (IsRepresentation l r)]` are available. -/
instance Semidirect.instIsA3Associative {l r : A →ₗ[R] Module.End R V} [IsA3Associative A]
    [hRep : Fact (IsRepresentation l r)] : IsA3Associative (Semidirect l r) :=
  isRepresentation_iff_isA3Associative_semidirect.mp hRep.out

end SemidirectCarrier

section AdjointCoadjointSemidirect
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The adjoint semi-direct product `Semidirect (leftMul R A) (rightMul R A)` is
$A_3$-associative whenever `A` is $A_3$-associative. -/
theorem IsA3Associative.semidirect_adjoint [IsA3Associative A] :
    IsA3Associative (Semidirect (leftMul R A) (rightMul R A)) :=
  isRepresentation_iff_isA3Associative_semidirect.mp (isRepresentation_adjoint R A)

/-- The coadjoint semi-direct product
`Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))` is $A_3$-associative
whenever `A` is admissible $A_3$-associative. -/
theorem IsA3Associative.semidirect_coadjoint [IsA3Associative A] [IsAntiFlexible A] :
    IsA3Associative (Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))) :=
  isRepresentation_iff_isA3Associative_semidirect.mp
    ((isRepresentation_adjoint R A).isRepresentation_dual (isAdmissibleRep_adjoint R A))

/-- The adjoint semi-direct product `Semidirect (leftMul R A) (rightMul R A)` is anti-flexible
whenever `A` is anti-flexible. -/
instance IsAntiFlexible.semidirect_adjoint [IsAntiFlexible A] :
    IsAntiFlexible (Semidirect (leftMul R A) (rightMul R A)) := by
  refine ⟨fun u v z ↦ ?_⟩; ext
  · exact IsAntiFlexible.anti_flexible u.fst v.fst z.fst
  · simp only [associator_apply, Semidirect.mul_snd, Semidirect.mul_fst, Semidirect.sub_snd,
      Semidirect.neg_snd, map_add, leftMul_apply, rightMul_apply]
    have h1 := IsAntiFlexible.anti_flexible u.fst v.snd z.fst
    have h2 := IsAntiFlexible.anti_flexible u.snd v.fst z.fst
    have h3 := IsAntiFlexible.anti_flexible u.fst v.fst z.snd
    simp only [associator_apply, neg_sub] at h1 h2 h3
    apply eq_of_sub_eq_zero
    have heq :
        ((u.fst * z.fst) * v.snd + (u.fst * z.snd * v.fst + u.snd * z.fst * v.fst) -
            (u.fst * (z.fst * v.snd) + u.fst * (z.snd * v.fst) + u.snd * (z.fst * v.fst))) -
          (-((v.fst * z.fst) * u.snd + (v.fst * z.snd * u.fst + v.snd * z.fst * u.fst) -
            (v.fst * (z.fst * u.snd) + v.fst * (z.snd * u.fst) + v.snd * (z.fst * u.fst)))) =
          ((u.fst * z.fst) * v.snd - u.fst * (z.fst * v.snd) -
              (v.snd * (z.fst * u.fst) - (v.snd * z.fst) * u.fst)) +
            ((u.snd * z.fst) * v.fst - u.snd * (z.fst * v.fst) -
              (v.fst * (z.fst * u.snd) - (v.fst * z.fst) * u.snd)) +
            ((u.fst * z.snd) * v.fst - u.fst * (z.snd * v.fst) -
              (v.fst * (z.snd * u.fst) - (v.fst * z.snd) * u.fst)) := by abel
    rw [heq, h1, h2, h3]; abel

/-- The coadjoint semi-direct product
`Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))` is anti-flexible whenever
`A` is anti-flexible. -/
instance IsAntiFlexible.semidirect_coadjoint [IsAntiFlexible A] :
    IsAntiFlexible (Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))) := by
  refine ⟨fun u v z ↦ Semidirect.ext ?_ (LinearMap.ext fun w ↦ ?_)⟩
  · exact IsAntiFlexible.anti_flexible u.fst v.fst z.fst
  · simp only [associator_apply, Semidirect.mul_snd, Semidirect.mul_fst, Semidirect.sub_snd,
      Semidirect.neg_snd, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply,
      dualAction_apply, leftMul_apply, rightMul_apply, map_add]
    have h1 := congrArg v.snd (IsAntiFlexible.anti_flexible w z.fst u.fst)
    have h2 := congrArg u.snd (IsAntiFlexible.anti_flexible w z.fst v.fst)
    have h3 := congrArg z.snd (IsAntiFlexible.anti_flexible v.fst u.fst w)
    simp only [associator_apply, map_sub, map_neg] at h1 h2 h3
    apply eq_of_sub_eq_zero
    have heq :
        ((v.snd (w * (u.fst * z.fst)) +
            (z.snd ((v.fst * w) * u.fst) + u.snd (z.fst * (v.fst * w)))) -
            (v.snd ((w * u.fst) * z.fst) + z.snd (v.fst * (w * u.fst)) +
              u.snd ((z.fst * v.fst) * w))) -
          (-((u.snd (w * (v.fst * z.fst)) +
            (z.snd ((u.fst * w) * v.fst) + v.snd (z.fst * (u.fst * w)))) -
            (u.snd ((w * v.fst) * z.fst) + z.snd (u.fst * (w * v.fst)) +
              v.snd ((z.fst * u.fst) * w)))) =
          -(v.snd ((w * u.fst) * z.fst) - v.snd (w * (u.fst * z.fst)) +
              (v.snd ((z.fst * u.fst) * w) - v.snd (z.fst * (u.fst * w)))) -
            (u.snd ((w * v.fst) * z.fst) - u.snd (w * (v.fst * z.fst)) +
              (u.snd ((z.fst * v.fst) * w) - u.snd (z.fst * (v.fst * w)))) +
            (z.snd ((v.fst * w) * u.fst) - z.snd (v.fst * (w * u.fst)) +
              (z.snd ((u.fst * w) * v.fst) - z.snd (u.fst * (w * v.fst)))) := by abel
    rw [heq, h1, h2, h3]; abel

end AdjointCoadjointSemidirect

/-! ### 4. Matched Pairs and Bicrossed Products `Bicrossed lA rA lB rB` -/

section MatchedPair
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Two `R`-algebras `A` and `B` with `lA, rA : A →ₗ[R] Module.End R B` and
`lB, rB : B →ₗ[R] Module.End R A` form a *matched pair of $A_3$-associative algebras* if
`(lA, rA)` and `(lB, rB)` are representations satisfying the two coupled compatibility
identities. -/
@[expose]
def IsMatchedPair (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) : Prop :=
  IsRepresentation lA rA ∧ IsRepresentation lB rB ∧
  (∀ (a : B) (x y : A), (rB a - lB a) (x * y) =
    x * (rB a y) - (rB a y) * x + y * (lB a x) - (lB a x) * y +
      (rB (lA y a) - lB (lA y a)) x + (rB (rA x a) - lB (rA x a)) y) ∧
  (∀ (x : A) (a b : B), (rA x - lA x) (a * b) =
    a * (rA x b) - (rA x b) * a + b * (lA x a) - (lA x a) * b +
      (rA (lB b x) - lA (lB b x)) a + (rA (rB a x) - lA (rB a x)) b)

/-- Definitional formula for `A3Associative.IsMatchedPair`. -/
theorem isMatchedPair_def (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPair lA rA lB rB = (IsRepresentation lA rA ∧ IsRepresentation lB rB ∧
      (∀ (a : B) (x y : A), (rB a - lB a) (x * y) =
        x * (rB a y) - (rB a y) * x + y * (lB a x) - (lB a x) * y +
          (rB (lA y a) - lB (lA y a)) x + (rB (rA x a) - lB (rA x a)) y) ∧
      (∀ (x : A) (a b : B), (rA x - lA x) (a * b) =
        a * (rA x b) - (rA x b) * a + b * (lA x a) - (lA x a) * b +
          (rA (lB b x) - lA (lB b x)) a + (rA (rB a x) - lA (rB a x)) b)) := rfl

@[grind =] theorem isMatchedPair_iff {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} :
    IsMatchedPair lA rA lB rB ↔ IsRepresentation lA rA ∧ IsRepresentation lB rB ∧
      (∀ (a : B) (x y : A), (rB a - lB a) (x * y) =
        x * (rB a y) - (rB a y) * x + y * (lB a x) - (lB a x) * y +
          (rB (lA y a) - lB (lA y a)) x + (rB (rA x a) - lB (rA x a)) y) ∧
      (∀ (x : A) (a b : B), (rA x - lA x) (a * b) =
        a * (rA x b) - (rA x b) * a + b * (lA x a) - (lA x a) * b +
          (rA (lB b x) - lA (lB b x)) a + (rA (rB a x) - lA (rB a x)) b) := Iff.rfl

/-- First matched-pair compatibility identity. -/
theorem IsMatchedPair.mpA {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (h : IsMatchedPair lA rA lB rB) (a : B) (x y : A) :
    (rB a - lB a) (x * y) =
      x * (rB a y) - (rB a y) * x + y * (lB a x) - (lB a x) * y +
        (rB (lA y a) - lB (lA y a)) x + (rB (rA x a) - lB (rA x a)) y := h.2.2.1 a x y

/-- Second matched-pair compatibility identity. -/
theorem IsMatchedPair.mpB {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (h : IsMatchedPair lA rA lB rB) (x : A) (a b : B) :
    (rA x - lA x) (a * b) =
      a * (rA x b) - (rA x b) * a + b * (lA x a) - (lA x a) * b +
        (rA (lB b x) - lA (lB b x)) a + (rA (rB a x) - lA (rB a x)) b := h.2.2.2 x a b

/-- Symmetry of `IsMatchedPair` swapping `(A, lA, rA)` and `(B, lB, rB)`. -/
theorem IsMatchedPair.symm {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (h : IsMatchedPair lA rA lB rB) :
    IsMatchedPair lB rB lA rA := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- The trivial zero maps form a matched pair (direct product). -/
theorem isMatchedPair_zero :
    IsMatchedPair (0 : A →ₗ[R] Module.End R B) 0 (0 : B →ₗ[R] Module.End R A) 0 :=
  ⟨isRepresentation_zero, isRepresentation_zero, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Bundled bicrossed product `A ⋈ B` associated to `lA, rA : A →ₗ[R] Module.End R B` and
`lB, rB : B →ₗ[R] Module.End R A`, with multiplication
`(x, a) * (y, b) = (x * y + lB a y + rB b x, a * b + lA x b + rA y a)`. -/
@[ext]
structure Bicrossed (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) where
  /-- First component in `A`. -/
  fst : A
  /-- Second component in `B`. -/
  snd : B

namespace Bicrossed
variable {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
local notation "B₀" => Bicrossed lA rA lB rB

/-- Zero element of `Bicrossed lA rA lB rB`. -/
instance instZero : Zero B₀ := ⟨⟨0, 0⟩⟩

/-- Inhabited witness `0` on `Bicrossed lA rA lB rB`. -/
instance instInhabited : Inhabited B₀ := ⟨0⟩

/-- Addition on `Bicrossed lA rA lB rB`. -/
instance instAdd : Add B₀ := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Negation on `Bicrossed lA rA lB rB`. -/
instance instNeg : Neg B₀ := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Subtraction on `Bicrossed lA rA lB rB`. -/
instance instSub : Sub B₀ := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

/-- Natural-number scalar multiplication on `Bicrossed lA rA lB rB`. -/
instance instSMulNat : SMul ℕ B₀ := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩

/-- Integer scalar multiplication on `Bicrossed lA rA lB rB`. -/
instance instSMulInt : SMul ℤ B₀ := ⟨fun z u ↦ ⟨z • u.fst, z • u.snd⟩⟩

/-- `R`-scalar multiplication on `Bicrossed lA rA lB rB`. -/
instance instSMul : SMul R B₀ := ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩

/-- Bicrossed multiplication on `Bicrossed lA rA lB rB`. -/
instance instMul : Mul B₀ :=
  ⟨fun u v ↦ ⟨u.fst * v.fst + lB u.snd v.fst + rB v.snd u.fst,
    u.snd * v.snd + lA u.fst v.snd + rA v.fst u.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : B₀).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : B₀).snd = 0 := rfl

@[simp, grind =] theorem add_fst (u v : B₀) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem add_snd (u v : B₀) : (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem neg_fst (u : B₀) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem neg_snd (u : B₀) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem sub_fst (u v : B₀) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem sub_snd (u v : B₀) : (u - v).snd = u.snd - v.snd := rfl

@[simp] theorem nsmul_fst (n : ℕ) (u : B₀) : (n • u).fst = n • u.fst := rfl

@[simp] theorem nsmul_snd (n : ℕ) (u : B₀) : (n • u).snd = n • u.snd := rfl

@[simp] theorem zsmul_fst (z : ℤ) (u : B₀) : (z • u).fst = z • u.fst := rfl

@[simp] theorem zsmul_snd (z : ℤ) (u : B₀) : (z • u).snd = z • u.snd := rfl

@[simp, grind =] theorem smul_fst (c : R) (u : B₀) : (c • u).fst = c • u.fst := rfl

@[simp, grind =] theorem smul_snd (c : R) (u : B₀) : (c • u).snd = c • u.snd := rfl

@[simp, grind =] theorem mul_fst (u v : B₀) :
    (u * v).fst = u.fst * v.fst + lB u.snd v.fst + rB v.snd u.fst := rfl

@[simp, grind =] theorem mul_snd (u v : B₀) :
    (u * v).snd = u.snd * v.snd + lA u.fst v.snd + rA v.fst u.snd := rfl

/-- Equality in `Bicrossed` from equality of underlying pairs in `A × B`. -/
theorem ext_of_prod {u v : B₀} (h : (u.fst, u.snd) = (v.fst, v.snd)) : u = v :=
  Bicrossed.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Additive commutative group structure on `Bicrossed lA rA lB rB`. -/
instance instAddCommGroup : AddCommGroup B₀ :=
  Function.Injective.addCommGroup (fun u ↦ (u.fst, u.snd)) (fun _ _ ↦ ext_of_prod)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `Bicrossed lA rA lB rB`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing B₀ where
  __ := instAddCommGroup
  left_distrib u v w := by
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd, mul_add, map_add,
      LinearMap.add_apply] <;> abel
  right_distrib u v w := by
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd, add_mul, map_add,
      LinearMap.add_apply] <;> abel
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp

/-- `R`-module structure on `Bicrossed lA rA lB rB`. -/
instance instModule : Module R B₀ :=
  Function.Injective.module R
    { toFun := fun u ↦ (u.fst, u.snd), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ext_of_prod) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `Bicrossed lA rA lB rB`. -/
instance instIsScalarTower [IsScalarTower R A A] [IsScalarTower R B B] :
    IsScalarTower R B₀ B₀ where
  smul_assoc c u v := by
    change (c • u) * v = c • (u * v)
    ext <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, smul_mul_assoc, map_smul,
      LinearMap.smul_apply, smul_add]

/-- Right scalar commutativity on `Bicrossed lA rA lB rB`. -/
instance instSMulCommClass [SMulCommClass R A A] [SMulCommClass R B B] :
    SMulCommClass R B₀ B₀ where
  smul_comm c u v := by
    change c • (u * v) = u * (c • v)
    ext <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, mul_smul_comm, map_smul,
      LinearMap.smul_apply, smul_add]

variable (lA rA lB rB) in
/-- Canonical `R`-linear equivalence `Bicrossed lA rA lB rB ≃ₗ[R] A × B`. -/
@[expose] def toProdEquiv : B₀ ≃ₗ[R] A × B :=
  { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toProdEquiv_apply (u : B₀) :
    toProdEquiv lA rA lB rB u = (u.fst, u.snd) := rfl

@[simp, grind =] theorem toProdEquiv_symm_fst (p : A × B) :
    ((toProdEquiv lA rA lB rB).symm p).fst = p.1 := rfl

@[simp, grind =] theorem toProdEquiv_symm_snd (p : A × B) :
    ((toProdEquiv lA rA lB rB).symm p).snd = p.2 := rfl

variable (lA rA lB rB) in
/-- Canonical left `R`-linear inclusion `x ↦ (x, 0)` of `A` into `Bicrossed lA rA lB rB`. -/
@[expose] def inl : A →ₗ[R] B₀ :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inl_fst (x : A) : (inl lA rA lB rB x).fst = x := rfl

@[simp, grind =] theorem inl_snd (x : A) : (inl lA rA lB rB x).snd = 0 := rfl

variable (lA rA lB rB) in
/-- Canonical right `R`-linear inclusion `a ↦ (0, a)` of `B` into `Bicrossed lA rA lB rB`. -/
@[expose] def inr : B →ₗ[R] B₀ :=
  { toFun := fun a ↦ ⟨0, a⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inr_fst (a : B) : (inr lA rA lB rB a).fst = 0 := rfl

@[simp, grind =] theorem inr_snd (a : B) : (inr lA rA lB rB a).snd = a := rfl

variable (lA rA lB rB) in
/-- Canonical left inclusion `A →ₙₐ[R] Bicrossed lA rA lB rB` as a non-unital `R`-algebra hom. -/
@[expose] def inlHom : A →ₙₐ[R] B₀ :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_zero' := by ext <;> simp,
    map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp,
    map_mul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inlHom_apply (x : A) : inlHom lA rA lB rB x = inl lA rA lB rB x := rfl

variable (lA rA lB rB) in
/-- Canonical right inclusion `B →ₙₐ[R] Bicrossed lA rA lB rB` as a non-unital `R`-algebra hom.
-/
@[expose] def inrHom : B →ₙₐ[R] B₀ :=
  { toFun := fun a ↦ ⟨0, a⟩, map_zero' := by ext <;> simp,
    map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp,
    map_mul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inrHom_apply (a : B) : inrHom lA rA lB rB a = inr lA rA lB rB a := rfl

/-- Decomposition `u = inl u.fst + inr u.snd` in `Bicrossed lA rA lB rB`. -/
theorem inl_fst_add_inr_snd (u : B₀) :
    inl lA rA lB rB u.fst + inr lA rA lB rB u.snd = u := by ext <;> simp

@[simp, grind =] theorem inl_mul_inr (x : A) (a : B) :
    inl lA rA lB rB x * inr lA rA lB rB a = ⟨rB a x, lA x a⟩ := by ext <;> simp

@[simp, grind =] theorem inr_mul_inl (a : B) (x : A) :
    inr lA rA lB rB a * inl lA rA lB rB x = ⟨lB a x, rA x a⟩ := by ext <;> simp

/-- `LinearMap.range inl` and `LinearMap.range inr` are complementary `R`-submodules of
`Bicrossed lA rA lB rB`. -/
theorem isCompl_range_inl_range_inr :
    IsCompl (LinearMap.range (inl lA rA lB rB)) (LinearMap.range (inr lA rA lB rB)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext u; simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨⟨x, hx⟩, ⟨a, ha⟩⟩ ↦ ?_, fun hu ↦ ⟨⟨0, by simp [hu]⟩, ⟨0, by simp [hu]⟩⟩⟩
    ext <;> [rw [← ha]; rw [← hx]] <;> simp
  · ext u; simp only [Submodule.mem_top, iff_true]
    exact inl_fst_add_inr_snd u ▸ Submodule.add_mem_sup ⟨u.fst, rfl⟩ ⟨u.snd, rfl⟩

/-- `Bicrossed lA rA lB rB` is a free `R`-module whenever `A` and `B` are free `R`-modules. -/
instance instModuleFree [Module.Free R A] [Module.Free R B] : Module.Free R B₀ :=
  Module.Free.of_equiv (toProdEquiv lA rA lB rB).symm

/-- `Bicrossed lA rA lB rB` is a finitely generated `R`-module whenever `A` and `B` are finitely
generated `R`-modules. -/
instance instModuleFinite [Module.Finite R A] [Module.Finite R B] : Module.Finite R B₀ :=
  Module.Finite.equiv (toProdEquiv lA rA lB rB).symm

end Bicrossed

private lemma bicrossed_cyclicAssoc_inl_inl_inl {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (x y z : A) :
    cyclicAssoc (Bicrossed.inl lA rA lB rB x) (Bicrossed.inl lA rA lB rB y)
        (Bicrossed.inl lA rA lB rB z) = Bicrossed.inl lA rA lB rB (cyclicAssoc x y z) := by
  ext <;> simp [cyclicAssoc, associator_apply]

private lemma bicrossed_cyclicAssoc_inr_inr_inr {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (a b c : B) :
    cyclicAssoc (Bicrossed.inr lA rA lB rB a) (Bicrossed.inr lA rA lB rB b)
        (Bicrossed.inr lA rA lB rB c) = Bicrossed.inr lA rA lB rB (cyclicAssoc a b c) := by
  ext <;> simp [cyclicAssoc, associator_apply]

private lemma bicrossed_cyclicAssoc_inl_inl_inr {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (x y : A) (a : B) :
    cyclicAssoc (Bicrossed.inl lA rA lB rB x) (Bicrossed.inl lA rA lB rB y)
        (Bicrossed.inr lA rA lB rB a) =
      ⟨(rB a - lB a) (x * y) -
          (x * (rB a y) - (rB a y) * x + y * (lB a x) - (lB a x) * y +
            (rB (lA y a) - lB (lA y a)) x + (rB (rA x a) - lB (rA x a)) y),
       (lA (x * y) - rA (x * y) + rA x ∘ₗ lA y - lA x ∘ₗ lA y +
          rA y ∘ₗ rA x - lA y ∘ₗ rA x) a⟩ := by
  ext <;> simp [cyclicAssoc, associator_apply] <;> abel

private lemma bicrossed_cyclicAssoc_inr_inr_inl {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} (a b : B) (x : A) :
    cyclicAssoc (Bicrossed.inr lA rA lB rB a) (Bicrossed.inr lA rA lB rB b)
        (Bicrossed.inl lA rA lB rB x) =
      ⟨(lB (a * b) - rB (a * b) + rB a ∘ₗ lB b - lB a ∘ₗ lB b +
          rB b ∘ₗ rB a - lB b ∘ₗ rB a) x,
       (rA x - lA x) (a * b) -
          (a * (rA x b) - (rA x b) * a + b * (lA x a) - (lA x a) * b +
            (rA (lB b x) - lA (lB b x)) a + (rA (rB a x) - lA (rB a x)) b)⟩ := by
  ext <;> simp [cyclicAssoc, associator_apply] <;> abel

/-- Unconditional characterization of $A_3$-associativity of `Bicrossed lA rA lB rB`. -/
theorem isA3Associative_bicrossed_iff {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} :
    IsA3Associative (Bicrossed lA rA lB rB) ↔
      IsA3Associative A ∧ IsA3Associative B ∧ IsMatchedPair lA rA lB rB := by
  rw [isA3Associative_iff_cyclicAssoc, isA3Associative_iff_cyclicAssoc,
    isA3Associative_iff_cyclicAssoc, isMatchedPair_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hRepA, hRepB, hmpA, hmpB⟩ u v w ↦ ?_⟩
  · refine ⟨fun x y z ↦ ?_, fun a b c ↦ ?_,
      isRepresentation_iff_apply.mpr fun x y a ↦ ?_,
      isRepresentation_iff_apply.mpr fun a b x ↦ ?_,
      fun a x y ↦ sub_eq_zero.mp ?_, fun x a b ↦ sub_eq_zero.mp ?_⟩
    · have h0 := congrArg Bicrossed.fst (h (Bicrossed.inl lA rA lB rB x)
        (Bicrossed.inl lA rA lB rB y) (Bicrossed.inl lA rA lB rB z))
      rwa [bicrossed_cyclicAssoc_inl_inl_inl] at h0
    · have h0 := congrArg Bicrossed.snd (h (Bicrossed.inr lA rA lB rB a)
        (Bicrossed.inr lA rA lB rB b) (Bicrossed.inr lA rA lB rB c))
      rwa [bicrossed_cyclicAssoc_inr_inr_inr] at h0
    · have h0 := congrArg Bicrossed.snd (h (Bicrossed.inl lA rA lB rB x)
        (Bicrossed.inl lA rA lB rB y) (Bicrossed.inr lA rA lB rB a))
      simpa [bicrossed_cyclicAssoc_inl_inl_inr] using h0
    · have h0 := congrArg Bicrossed.fst (h (Bicrossed.inr lA rA lB rB a)
        (Bicrossed.inr lA rA lB rB b) (Bicrossed.inl lA rA lB rB x))
      simpa [bicrossed_cyclicAssoc_inr_inr_inl] using h0
    · have h0 := congrArg Bicrossed.fst (h (Bicrossed.inl lA rA lB rB x)
        (Bicrossed.inl lA rA lB rB y) (Bicrossed.inr lA rA lB rB a))
      simpa [bicrossed_cyclicAssoc_inl_inl_inr] using h0
    · have h0 := congrArg Bicrossed.snd (h (Bicrossed.inr lA rA lB rB a)
        (Bicrossed.inr lA rA lB rB b) (Bicrossed.inl lA rA lB rB x))
      simpa [bicrossed_cyclicAssoc_inr_inr_inl] using h0
  · have haab (x y : A) (a : B) :
        cyclicAssoc (Bicrossed.inl lA rA lB rB x) (Bicrossed.inl lA rA lB rB y)
          (Bicrossed.inr lA rA lB rB a) = 0 := by
      rw [bicrossed_cyclicAssoc_inl_inl_inr, sub_eq_zero.mpr (hmpA a x y), hRepA x y,
        LinearMap.zero_apply]; rfl
    have hbba (a b : B) (x : A) :
        cyclicAssoc (Bicrossed.inr lA rA lB rB a) (Bicrossed.inr lA rA lB rB b)
          (Bicrossed.inl lA rA lB rB x) = 0 := by
      rw [bicrossed_cyclicAssoc_inr_inr_inl, sub_eq_zero.mpr (hmpB x a b), hRepB a b,
        LinearMap.zero_apply]; rfl
    rw [← Bicrossed.inl_fst_add_inr_snd u, ← Bicrossed.inl_fst_add_inr_snd v,
      ← Bicrossed.inl_fst_add_inr_snd w]
    apply cyclicAssoc_add₃_eq_zero
    · rw [bicrossed_cyclicAssoc_inl_inl_inl, hA u.fst v.fst w.fst, map_zero]
    · exact haab _ _ _
    · exact (cyclicAssoc_cycle₂ _ _ _).trans (haab _ _ _)
    · exact (cyclicAssoc_cycle _ _ _).trans (haab _ _ _)
    · exact (cyclicAssoc_cycle _ _ _).trans (hbba _ _ _)
    · exact (cyclicAssoc_cycle₂ _ _ _).trans (hbba _ _ _)
    · exact hbba _ _ _
    · rw [bicrossed_cyclicAssoc_inr_inr_inr, hB u.snd v.snd w.snd, map_zero]

/-- **Matched pair characterization**: for $A_3$-associative `R`-algebras `A` and `B`,
`(lA, rA, lB, rB)` is a matched pair iff `Bicrossed lA rA lB rB` is $A_3$-associative. -/
theorem isMatchedPair_iff_isA3Associative_bicrossed [IsA3Associative A] [IsA3Associative B]
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A} :
    IsMatchedPair lA rA lB rB ↔ IsA3Associative (Bicrossed lA rA lB rB) := by
  rw [isA3Associative_bicrossed_iff]
  exact ⟨fun h ↦ ⟨inferInstance, inferInstance, h⟩, fun h ↦ h.2.2⟩

/-- Automatic `IsA3Associative` instance on `Bicrossed lA rA lB rB` when `[IsA3Associative A]`,
`[IsA3Associative B]`, and `[Fact (IsMatchedPair lA rA lB rB)]` are available. -/
instance Bicrossed.instIsA3Associative {lA rA : A →ₗ[R] Module.End R B}
    {lB rB : B →ₗ[R] Module.End R A} [IsA3Associative A] [IsA3Associative B]
    [hMP : Fact (IsMatchedPair lA rA lB rB)] : IsA3Associative (Bicrossed lA rA lB rB) :=
  isMatchedPair_iff_isA3Associative_bicrossed.mp hMP.out

end MatchedPair

/-! ### 5. Positive and Negative Witnesses on `AdmissibleEx213 ℚ` and `NonAbelianLie2D ℚ` -/

section Witnesses

private def lie2dCoordOne : Module.Dual ℚ (NonAbelianLie2D ℚ) :=
  { toFun := fun x ↦ x.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem leftMul_nonAbelianLie2D_ne_zero : leftMul ℚ (NonAbelianLie2D ℚ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : NonAbelianLie2D ℚ ↦ x.val 1)
    (DFunLike.congr_fun (DFunLike.congr_fun h NonAbelianLie2D.e₀) NonAbelianLie2D.e₁)
  simp [leftMul_apply] at h1

private theorem rightMul_nonAbelianLie2D_ne_zero : rightMul ℚ (NonAbelianLie2D ℚ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : NonAbelianLie2D ℚ ↦ x.val 1)
    (DFunLike.congr_fun (DFunLike.congr_fun h NonAbelianLie2D.e₁) NonAbelianLie2D.e₀)
  simp [rightMul_apply] at h1

private theorem leftMul_admissibleEx213_ne_zero : leftMul ℚ (AdmissibleEx213 ℚ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : AdmissibleEx213 ℚ ↦ x.val 1)
    (DFunLike.congr_fun (DFunLike.congr_fun h AdmissibleEx213.e₁) AdmissibleEx213.e₁)
  simp [leftMul_apply] at h1

private theorem rightMul_admissibleEx213_ne_zero :
    rightMul ℚ (AdmissibleEx213 ℚ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : AdmissibleEx213 ℚ ↦ x.val 1)
    (DFunLike.congr_fun (DFunLike.congr_fun h AdmissibleEx213.e₁) AdmissibleEx213.e₁)
  simp [rightMul_apply] at h1

/-- Positive witness for `IsRepresentation` and `IsAdmissibleRep`: the adjoint representation of
`AdmissibleEx213 ℚ` has both action maps nonzero and is an admissible representation. -/
theorem admissibleEx213_adjoint_rep :
    leftMul ℚ (AdmissibleEx213 ℚ) ≠ 0 ∧ rightMul ℚ (AdmissibleEx213 ℚ) ≠ 0 ∧
      IsRepresentation (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ)) ∧
      IsAdmissibleRep (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ)) :=
  ⟨leftMul_admissibleEx213_ne_zero, rightMul_admissibleEx213_ne_zero,
   isRepresentation_adjoint ℚ (AdmissibleEx213 ℚ), isAdmissibleRep_adjoint ℚ (AdmissibleEx213 ℚ)⟩

/-- Positive witness for coadjoint `IsRepresentation` and `IsAdmissibleRep` on `NonAbelianLie2D ℚ`:
both dual action maps are nonzero and satisfy `IsRepresentation` and `IsAdmissibleRep`. -/
theorem nonAbelianLie2D_coadjoint_rep :
    dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)) ≠ 0 ∧
      dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ)) ≠ 0 ∧
      IsRepresentation (dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)))
        (dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ))) ∧
      IsAdmissibleRep (dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)))
        (dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ))) := by
  have hr : dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)) ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h NonAbelianLie2D.e₁)
      lie2dCoordOne) NonAbelianLie2D.e₀
    simp [lie2dCoordOne, dualAction_apply, rightMul_apply] at h1
  have hl : dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ)) ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h NonAbelianLie2D.e₀)
      lie2dCoordOne) NonAbelianLie2D.e₁
    simp [lie2dCoordOne, dualAction_apply, leftMul_apply] at h1
  have hDual := (isAdmissibleRep_adjoint ℚ (NonAbelianLie2D ℚ)).dual
    (isRepresentation_adjoint ℚ (NonAbelianLie2D ℚ))
  exact ⟨hr, hl, hDual.1, hDual.2⟩

/-- Positive witness for `IsA3Associative` and `IsAntiFlexible` of the coadjoint semi-direct
products over `NonAbelianLie2D ℚ` and `AdmissibleEx213 ℚ`. -/
private theorem coadjoint_semidirect_admissible_witnesses :
    (IsA3Associative (Semidirect (dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)))
        (dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ)))) ∧
      IsAntiFlexible (Semidirect (dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)))
        (dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ))))) ∧
    (IsA3Associative (Semidirect (dualAction (rightMul ℚ (A := AdmissibleEx213 ℚ)))
        (dualAction (leftMul ℚ (A := AdmissibleEx213 ℚ)))) ∧
      IsAntiFlexible (Semidirect (dualAction (rightMul ℚ (A := AdmissibleEx213 ℚ)))
        (dualAction (leftMul ℚ (A := AdmissibleEx213 ℚ))))) :=
  ⟨⟨IsA3Associative.semidirect_coadjoint ℚ (NonAbelianLie2D ℚ), inferInstance⟩,
   ⟨IsA3Associative.semidirect_coadjoint ℚ (AdmissibleEx213 ℚ), inferInstance⟩⟩

/-- Positive witness for `IsMatchedPair`: two copies of `AdmissibleEx213 ℚ` equipped with their
adjoint representations form a matched pair with all four action maps nonzero, whose bicrossed
product is $A_3$-associative. -/
theorem admissibleEx213_adjoint_isMatchedPair :
    leftMul ℚ (AdmissibleEx213 ℚ) ≠ 0 ∧ rightMul ℚ (AdmissibleEx213 ℚ) ≠ 0 ∧
      IsMatchedPair (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ))
        (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ)) ∧
      IsA3Associative (Bicrossed (leftMul ℚ (AdmissibleEx213 ℚ))
        (rightMul ℚ (AdmissibleEx213 ℚ)) (leftMul ℚ (AdmissibleEx213 ℚ))
        (rightMul ℚ (AdmissibleEx213 ℚ))) := by
  have hcomm (x y : AdmissibleEx213 ℚ) : x * y = y * x := IsMulCommutative.is_comm.comm x y
  have hrl : rightMul ℚ (AdmissibleEx213 ℚ) = leftMul ℚ (AdmissibleEx213 ℚ) := by
    ext x y i; simp [leftMul_apply, rightMul_apply, hcomm y x]
  have hMP : IsMatchedPair (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ))
      (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ)) := by
    refine ⟨isRepresentation_adjoint ℚ (AdmissibleEx213 ℚ),
      isRepresentation_adjoint ℚ (AdmissibleEx213 ℚ), fun a x y ↦ ?_, fun x a b ↦ ?_⟩
    · simp only [hrl, sub_self, LinearMap.zero_apply, add_zero, leftMul_apply]
      rw [hcomm x (a * y), sub_self, zero_add, hcomm y (a * x), sub_self]
    · simp only [hrl, sub_self, LinearMap.zero_apply, add_zero, leftMul_apply]
      rw [hcomm a (x * b), sub_self, zero_add, hcomm b (x * a), sub_self]
  exact ⟨leftMul_admissibleEx213_ne_zero, rightMul_admissibleEx213_ne_zero, hMP,
    isMatchedPair_iff_isA3Associative_bicrossed.mp hMP⟩

/-- Negative representation witness on `NonAbelianLie2D ℚ`:
`(dualAction (rightMul ℚ) - dualAction (leftMul ℚ), dualAction (leftMul ℚ))` is not a
representation of `NonAbelianLie2D ℚ`. -/
theorem nonAbelianLie2D_diff_dualAction_not_isRepresentation :
    ¬ IsRepresentation
        (dualAction (rightMul ℚ (A := NonAbelianLie2D ℚ)) -
          dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ)))
        (dualAction (leftMul ℚ (A := NonAbelianLie2D ℚ))) := by
  intro h
  have h0 := DFunLike.congr_fun
    (h.rep_apply NonAbelianLie2D.e₀ NonAbelianLie2D.e₀ lie2dCoordOne) NonAbelianLie2D.e₁
  simp [lie2dCoordOne, dualAction_apply, leftMul_apply, rightMul_apply] at h0
  norm_num at h0

/-- Negative `IsMatchedPair` witness on `NonAbelianLie2D ℚ`: the adjoint representation
`(leftMul ℚ, rightMul ℚ)` satisfies `IsRepresentation` on both factors, yet
`(leftMul ℚ, rightMul ℚ, leftMul ℚ, rightMul ℚ)` fails `IsMatchedPair`. -/
theorem nonAbelianLie2D_adjoint_not_isMatchedPair :
    leftMul ℚ (NonAbelianLie2D ℚ) ≠ 0 ∧ rightMul ℚ (NonAbelianLie2D ℚ) ≠ 0 ∧
      IsRepresentation (leftMul ℚ (NonAbelianLie2D ℚ)) (rightMul ℚ (NonAbelianLie2D ℚ)) ∧
      ¬ IsMatchedPair (leftMul ℚ (NonAbelianLie2D ℚ)) (rightMul ℚ (NonAbelianLie2D ℚ))
        (leftMul ℚ (NonAbelianLie2D ℚ)) (rightMul ℚ (NonAbelianLie2D ℚ)) := by
  refine ⟨leftMul_nonAbelianLie2D_ne_zero, rightMul_nonAbelianLie2D_ne_zero,
    isRepresentation_adjoint ℚ (NonAbelianLie2D ℚ), fun hMP ↦ ?_⟩
  have h0 := congrArg (fun x : NonAbelianLie2D ℚ ↦ x.val 1)
    (hMP.mpA NonAbelianLie2D.e₀ NonAbelianLie2D.e₀ NonAbelianLie2D.e₁)
  simp [leftMul_apply, rightMul_apply] at h0

end Witnesses

end PaperLib.A3Associative
