/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Division

/-!
# Local Derivations and Local Automorphisms of Nonassociative Algebras

Foundational theory of local derivations and local automorphisms of nonassociative algebras over a
commutative ring `R`, built on `TauCeti.derivationLieAlgebra` and `NonUnitalAlgEquiv`.

1. **Linearization of non-unital algebra equivalences** (`NonUnitalAlgEquiv`):
   `NonUnitalAlgEquiv.toLinearMap` and its `@[simp, grind =]` evaluation, identity, and
   composition lemmas extending `NonUnitalAlgEquiv.toLinearEquiv`.
2. **Local and proper local derivations** (`NonAssocAlg`):
   `NonAssocAlg.IsLocalDerivation`, `NonAssocAlg.IsProperLocalDerivation`, closure under `R`-linear
   operations and translation by global derivations, the submodule
   `NonAssocAlg.localDerivationSubmodule`, transport along `A ≃ₙₐ[R] B`, and rigidity on
   zero-product algebras.
3. **Local and proper local automorphisms** (`NonAssocAlg`):
   `NonAssocAlg.IsLocalAutomorphism`, `NonAssocAlg.IsProperLocalAutomorphism`, invariance under
   left and right composition with global automorphisms `A ≃ₙₐ[R] A`, injectivity, transport along
   `A ≃ₙₐ[R] B`, bijectivity and surjectivity in finite dimensions over a field, and rigidity on
   finite-dimensional zero-product algebras over a field.
4. **Direct-product witnesses** (`NonAssocAlg`):
   `NonAssocAlg.prodSwapNonUnitalAlgEquiv` and non-existence of proper local derivations on `R × R`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `NonUnitalAlgEquiv.toLinearMap`: underlying `R`-linear map of a non-unital algebra equivalence
  `A ≃ₙₐ[R] B`.
* `NonAssocAlg.IsLocalDerivation`, `NonAssocAlg.IsProperLocalDerivation`: predicates for local and
  proper local derivations on a nonassociative `R`-algebra.
* `NonAssocAlg.localDerivationSubmodule`: the `R`-submodule of local derivations of `A`.
* `NonAssocAlg.IsLocalAutomorphism`, `NonAssocAlg.IsProperLocalAutomorphism`: predicates for local
  and proper local non-unital `R`-algebra automorphisms.
* `NonAssocAlg.prodSwapNonUnitalAlgEquiv`: the coordinate-swap automorphism on `R × R`.

## Main results

* `NonAssocAlg.IsLocalDerivation.add`, `NonAssocAlg.IsLocalDerivation.smul`,
  `NonAssocAlg.IsProperLocalDerivation.sub_derivation`,
  `NonAssocAlg.isProperLocalDerivation_sub_derivation_iff`,
  `NonAssocAlg.isLocalDerivation_conj_iff`, `NonAssocAlg.isProperLocalDerivation_conj_iff`:
  linear structure, translation invariance, and isomorphism transport for local and proper local
  derivations.
* `NonAssocAlg.IsLocalAutomorphism.comp_nonUnitalAlgEquiv`,
  `NonAssocAlg.IsLocalAutomorphism.nonUnitalAlgEquiv_comp`,
  `NonAssocAlg.IsLocalAutomorphism.injective`, `NonAssocAlg.IsLocalAutomorphism.bijective`,
  `NonAssocAlg.isLocalAutomorphism_conj_iff`, `NonAssocAlg.isProperLocalAutomorphism_conj_iff`:
  group-action invariance, injectivity, finite-dimensional bijectivity, and isomorphism transport
  for local automorphisms.
* `NonAssocAlg.not_isProperLocalDerivation_of_mul_eq_zero`,
  `NonAssocAlg.not_isProperLocalAutomorphism_of_mul_eq_zero`,
  `NonAssocAlg.not_isProperLocalDerivation_prod`, `NonAssocAlg.not_isLocalAutomorphism_zero`:
  zero-product and direct-product rigidity theorems.

## References

* R. V. Kadison, *Local derivations*, *J. Algebra* **130** (1990), no. 2, 494–509.
* D. R. Larson and A. R. Sourour, *Local derivations and local automorphisms of* `ℬ(X)`, in
  *Operator Theory: Operator Algebras and Applications, Part 2* (Durham, NH, 1988),
  Proc. Sympos. Pure Math. **51**, Amer. Math. Soc., Providence, RI, 1990, pp. 187–194.
* Sh. A. Ayupov and K. K. Kudaybergenov, *Local derivations on finite-dimensional Lie algebras*,
  *Linear Algebra Appl.* **493** (2016), 381–398.

## Tags

nonassociative algebra, local derivation, local automorphism, rigidity
-/

public section

open scoped NonUnitalAlgEquiv

/-! ### 1. Underlying `R`-linear maps of non-unital algebra equivalences -/

namespace NonUnitalAlgEquiv

section ToLinearMap

variable {R A B C : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
  [Mul A] [Mul B] [Mul C] [Module R A] [Module R B] [Module R C]

/-- Underlying `R`-linear map of a non-unital `R`-algebra equivalence. -/
@[expose] def toLinearMap (e : A ≃ₙₐ[R] B) : A →ₗ[R] B :=
  e.toLinearEquiv.toLinearMap

/-- Definitional unfolding of `NonUnitalAlgEquiv.toLinearMap`. -/
theorem toLinearMap_def (e : A ≃ₙₐ[R] B) : e.toLinearMap = e.toLinearEquiv.toLinearMap := rfl

/-- Evaluating `e.toLinearMap` at `x` agrees with `e x`. -/
@[simp, grind =]
theorem toLinearMap_apply (e : A ≃ₙₐ[R] B) (x : A) : e.toLinearMap x = e x := rfl

/-- The underlying linear map of `NonUnitalAlgEquiv.refl R A` is the identity linear map. -/
@[simp, grind =]
theorem toLinearMap_refl : (NonUnitalAlgEquiv.refl R A).toLinearMap = LinearMap.id := rfl

/-- The underlying linear map of a composition `e₁.trans e₂` is
`e₂.toLinearMap.comp e₁.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMap_trans (e₁ : A ≃ₙₐ[R] B) (e₂ : B ≃ₙₐ[R] C) :
    (e₁.trans e₂).toLinearMap = e₂.toLinearMap.comp e₁.toLinearMap := rfl

/-- The underlying linear map of `(1 : A ≃ₙₐ[R] A)` is the identity linear map. -/
@[simp, grind =]
theorem toLinearMap_one : (1 : A ≃ₙₐ[R] A).toLinearMap = LinearMap.id := rfl

/-- The underlying linear map of `φ * ψ` in `A ≃ₙₐ[R] A` is `φ.toLinearMap.comp ψ.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMap_mul (φ ψ : A ≃ₙₐ[R] A) :
    (φ * ψ).toLinearMap = φ.toLinearMap.comp ψ.toLinearMap := rfl

end ToLinearMap

end NonUnitalAlgEquiv

/-! ### 2. Local and proper local derivations of nonassociative algebras -/

namespace NonAssocAlg

private lemma linearEquiv_symm_conj_conj {R A B : Type*} [CommSemiring R] [AddCommMonoid A]
    [AddCommMonoid B] [Mul A] [Mul B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) (f : Module.End R A) :
    e.symm.toLinearEquiv.conj (e.toLinearEquiv.conj f) = f := by
  ext x
  change e.symm (e (f (e.symm (e x)))) = f x
  rw [e.symm_apply_apply, e.symm_apply_apply]

section LocalDerivation

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- An `R`-linear endomorphism `Δ : A →ₗ[R] A` is a *local derivation* if at every element `x : A`
it agrees with some global derivation `D : TauCeti.derivationLieAlgebra R A`. -/
@[expose] def IsLocalDerivation (Δ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ D : TauCeti.derivationLieAlgebra R A, Δ x = (D : A →ₗ[R] A) x

/-- An `R`-linear endomorphism `Δ : A →ₗ[R] A` is a *proper local derivation* if it is a local
derivation that is not equal to the underlying linear map of any global derivation. -/
@[expose] def IsProperLocalDerivation (Δ : A →ₗ[R] A) : Prop :=
  IsLocalDerivation Δ ∧ ¬ ∃ D : TauCeti.derivationLieAlgebra R A, (D : A →ₗ[R] A) = Δ

/-- Function-level unfolding of `NonAssocAlg.IsLocalDerivation`. -/
theorem isLocalDerivation_def :
    (IsLocalDerivation : (A →ₗ[R] A) → Prop) =
      fun Δ ↦ ∀ x : A, ∃ D : TauCeti.derivationLieAlgebra R A, Δ x = (D : A →ₗ[R] A) x := rfl

/-- Pointwise characterization of `NonAssocAlg.IsLocalDerivation`. -/
theorem isLocalDerivation_iff {Δ : A →ₗ[R] A} :
    IsLocalDerivation Δ ↔
      ∀ x : A, ∃ D : TauCeti.derivationLieAlgebra R A, Δ x = (D : A →ₗ[R] A) x :=
  Iff.rfl

/-- Function-level unfolding of `NonAssocAlg.IsProperLocalDerivation`. -/
theorem isProperLocalDerivation_def :
    (IsProperLocalDerivation : (A →ₗ[R] A) → Prop) =
      fun Δ ↦ IsLocalDerivation Δ ∧
        ¬ ∃ D : TauCeti.derivationLieAlgebra R A, (D : A →ₗ[R] A) = Δ :=
  rfl

/-- Characterization of `NonAssocAlg.IsProperLocalDerivation`. -/
theorem isProperLocalDerivation_iff {Δ : A →ₗ[R] A} :
    IsProperLocalDerivation Δ ↔
      IsLocalDerivation Δ ∧ ¬ ∃ D : TauCeti.derivationLieAlgebra R A, (D : A →ₗ[R] A) = Δ :=
  Iff.rfl

/-- Every global derivation is a local derivation. -/
theorem isLocalDerivation_toLinearMap (D : TauCeti.derivationLieAlgebra R A) :
    IsLocalDerivation (D : A →ₗ[R] A) :=
  fun _ ↦ ⟨D, rfl⟩

/-- No global derivation is a proper local derivation. -/
theorem not_isProperLocalDerivation_toLinearMap (D : TauCeti.derivationLieAlgebra R A) :
    ¬ IsProperLocalDerivation (D : A →ₗ[R] A) :=
  fun h ↦ h.2 ⟨D, rfl⟩

/-- The zero `R`-linear endomorphism is a local derivation. -/
theorem isLocalDerivation_zero : IsLocalDerivation (0 : A →ₗ[R] A) :=
  fun _ ↦ ⟨0, rfl⟩

/-- The sum of two local derivations is a local derivation. -/
theorem IsLocalDerivation.add {Δ₁ Δ₂ : A →ₗ[R] A}
    (h₁ : IsLocalDerivation Δ₁) (h₂ : IsLocalDerivation Δ₂) :
    IsLocalDerivation (Δ₁ + Δ₂) := fun x ↦ by
  obtain ⟨D₁, hD₁⟩ := h₁ x
  obtain ⟨D₂, hD₂⟩ := h₂ x
  refine ⟨D₁ + D₂, ?_⟩
  change Δ₁ x + Δ₂ x = ((D₁ : Module.End R A) + (D₂ : Module.End R A)) x
  rw [LinearMap.add_apply, hD₁, hD₂]

/-- The negation of a local derivation is a local derivation. -/
theorem IsLocalDerivation.neg {Δ : A →ₗ[R] A} (h : IsLocalDerivation Δ) :
    IsLocalDerivation (-Δ) := fun x ↦ by
  obtain ⟨D, hD⟩ := h x
  refine ⟨-D, ?_⟩
  change -Δ x = (-(D : Module.End R A)) x
  rw [LinearMap.neg_apply, hD]

/-- The difference of two local derivations is a local derivation. -/
theorem IsLocalDerivation.sub {Δ₁ Δ₂ : A →ₗ[R] A}
    (h₁ : IsLocalDerivation Δ₁) (h₂ : IsLocalDerivation Δ₂) :
    IsLocalDerivation (Δ₁ - Δ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Any `R`-scalar multiple of a local derivation is a local derivation. -/
theorem IsLocalDerivation.smul (r : R) {Δ : A →ₗ[R] A} (h : IsLocalDerivation Δ) :
    IsLocalDerivation (r • Δ) := fun x ↦ by
  obtain ⟨D, hD⟩ := h x
  refine ⟨r • D, ?_⟩
  change r • Δ x = (r • (D : Module.End R A)) x
  rw [LinearMap.smul_apply, hD]

/-- Subtracting a global derivation from a local derivation yields a local derivation. -/
theorem IsLocalDerivation.sub_derivation {Δ : A →ₗ[R] A} (h : IsLocalDerivation Δ)
    (D : TauCeti.derivationLieAlgebra R A) : IsLocalDerivation (Δ - (D : A →ₗ[R] A)) :=
  h.sub (isLocalDerivation_toLinearMap D)

/-- Subtracting a global derivation from a proper local derivation preserves properness. -/
theorem IsProperLocalDerivation.sub_derivation {Δ : A →ₗ[R] A} (h : IsProperLocalDerivation Δ)
    (D : TauCeti.derivationLieAlgebra R A) : IsProperLocalDerivation (Δ - (D : A →ₗ[R] A)) := by
  refine ⟨h.1.sub_derivation D, fun ⟨D', hD'⟩ ↦ h.2 ⟨D' + D, ?_⟩⟩
  ext x
  have hx := LinearMap.congr_fun hD' x
  change (D' : Module.End R A) x = Δ x - (D : Module.End R A) x at hx
  change ((D' : Module.End R A) + (D : Module.End R A)) x = Δ x
  rw [LinearMap.add_apply, hx, sub_add_cancel]

/-- Subtracting a global derivation preserves the property of being a proper local derivation. -/
theorem isProperLocalDerivation_sub_derivation_iff {Δ : A →ₗ[R] A}
    (D : TauCeti.derivationLieAlgebra R A) :
    IsProperLocalDerivation (Δ - (D : A →ₗ[R] A)) ↔ IsProperLocalDerivation Δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.sub_derivation D⟩
  have h' := h.sub_derivation (-D)
  have heq : (Δ - (D : A →ₗ[R] A)) - ((-D : TauCeti.derivationLieAlgebra R A) : A →ₗ[R] A) =
      Δ := by
    ext x
    change Δ x - (D : Module.End R A) x - (-(D : Module.End R A)) x = Δ x
    rw [LinearMap.neg_apply, sub_neg_eq_add, sub_add_cancel]
  rwa [heq] at h'

variable (R A) in
/-- The `R`-submodule of all local derivations of a nonassociative `R`-algebra `A`. -/
@[expose] def localDerivationSubmodule : Submodule R (A →ₗ[R] A) where
  carrier := {Δ : A →ₗ[R] A | IsLocalDerivation Δ}
  zero_mem' := isLocalDerivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ h := h.smul r

/-- Carrier set definition of `NonAssocAlg.localDerivationSubmodule`. -/
theorem localDerivationSubmodule_def :
    (localDerivationSubmodule R A : Set (A →ₗ[R] A)) = {Δ : A →ₗ[R] A | IsLocalDerivation Δ} :=
  rfl

/-- Membership characterization for `NonAssocAlg.localDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_localDerivationSubmodule_iff {Δ : A →ₗ[R] A} :
    Δ ∈ localDerivationSubmodule R A ↔ IsLocalDerivation Δ :=
  Iff.rfl

/-- On a zero-product nonassociative algebra `A`, every `R`-linear endomorphism is a global
derivation. -/
theorem exists_derivation_eq_of_mul_eq_zero (hmul : ∀ x y : A, x * y = 0) (T : A →ₗ[R] A) :
    ∃ D : TauCeti.derivationLieAlgebra R A, (D : A →ₗ[R] A) = T :=
  ⟨⟨T, TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by simp [hmul]⟩, rfl⟩

/-- On a zero-product nonassociative algebra `A`, every `R`-linear endomorphism is a local
derivation. -/
theorem isLocalDerivation_of_mul_eq_zero (hmul : ∀ x y : A, x * y = 0) (T : A →ₗ[R] A) :
    IsLocalDerivation T := by
  obtain ⟨D, rfl⟩ := exists_derivation_eq_of_mul_eq_zero hmul T
  exact isLocalDerivation_toLinearMap D

/-- A zero-product nonassociative algebra admits no proper local derivations. -/
theorem not_isProperLocalDerivation_of_mul_eq_zero (hmul : ∀ x y : A, x * y = 0)
    (Δ : A →ₗ[R] A) : ¬ IsProperLocalDerivation Δ :=
  fun h ↦ h.2 (exists_derivation_eq_of_mul_eq_zero hmul Δ)

end LocalDerivation

section LocalDerivationTransport

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

omit [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B] [IsScalarTower R B B] in
private lemma toLinearEquiv_map_mul (e : A ≃ₙₐ[R] B) (x y : A) :
    e.toLinearEquiv (x * y) = e.toLinearEquiv x * e.toLinearEquiv y := by
  simp [map_mul]

private lemma isLocalDerivation_conj_of_isLocalDerivation (e : A ≃ₙₐ[R] B) {Δ : A →ₗ[R] A}
    (hΔ : IsLocalDerivation Δ) : IsLocalDerivation (e.toLinearEquiv.conj Δ) := fun y ↦ by
  obtain ⟨D, hD⟩ := hΔ (e.symm y)
  refine ⟨TauCeti.derivationLieAlgebraCongr e.toLinearEquiv (toLinearEquiv_map_mul e) D, ?_⟩
  rw [TauCeti.derivationLieAlgebraCongr_apply]
  change e (Δ (e.symm y)) = e ((D : A →ₗ[R] A) (e.symm y))
  rw [hD]

/-- Transport of `NonAssocAlg.IsLocalDerivation` along a non-unital `R`-algebra isomorphism
`e : A ≃ₙₐ[R] B`. -/
theorem isLocalDerivation_conj_iff (e : A ≃ₙₐ[R] B) (Δ : A →ₗ[R] A) :
    IsLocalDerivation (e.toLinearEquiv.conj Δ) ↔ IsLocalDerivation Δ := by
  refine ⟨fun h ↦ ?_, isLocalDerivation_conj_of_isLocalDerivation e⟩
  have h' := isLocalDerivation_conj_of_isLocalDerivation e.symm h
  rwa [linearEquiv_symm_conj_conj e Δ] at h'

/-- Transport of `NonAssocAlg.IsProperLocalDerivation` along a non-unital `R`-algebra isomorphism
`e : A ≃ₙₐ[R] B`. -/
theorem isProperLocalDerivation_conj_iff (e : A ≃ₙₐ[R] B) (Δ : A →ₗ[R] A) :
    IsProperLocalDerivation (e.toLinearEquiv.conj Δ) ↔ IsProperLocalDerivation Δ := by
  rw [isProperLocalDerivation_iff, isProperLocalDerivation_iff, isLocalDerivation_conj_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨D', hD'⟩
    refine ⟨TauCeti.derivationLieAlgebraCongr e.symm.toLinearEquiv
      (toLinearEquiv_map_mul e.symm) D', ?_⟩
    ext x
    have hx : (D' : B →ₗ[R] B) (e x) = e (Δ (e.symm (e x))) := LinearMap.congr_fun hD' (e x)
    rw [TauCeti.derivationLieAlgebraCongr_apply]
    change e.symm ((D' : B →ₗ[R] B) (e x)) = Δ x
    rw [hx, e.symm_apply_apply, e.symm_apply_apply]
  · rintro ⟨D, hD⟩
    refine ⟨TauCeti.derivationLieAlgebraCongr e.toLinearEquiv (toLinearEquiv_map_mul e) D, ?_⟩
    ext y
    have hy : (D : A →ₗ[R] A) (e.symm y) = Δ (e.symm y) := LinearMap.congr_fun hD (e.symm y)
    rw [TauCeti.derivationLieAlgebraCongr_apply]
    change e ((D : A →ₗ[R] A) (e.symm y)) = e (Δ (e.symm y))
    rw [hy]

end LocalDerivationTransport

/-! ### 3. Local and proper local automorphisms of nonassociative algebras -/

section LocalAutomorphism

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- An `R`-linear endomorphism `Φ : A →ₗ[R] A` is a *local automorphism* if at every element
`x : A` it agrees with some global automorphism `φ : A ≃ₙₐ[R] A`. -/
@[expose] def IsLocalAutomorphism (Φ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ φ : A ≃ₙₐ[R] A, Φ x = φ x

/-- An `R`-linear endomorphism `Φ : A →ₗ[R] A` is a *proper local automorphism* if it is a local
automorphism that does not agree everywhere with any global automorphism `φ : A ≃ₙₐ[R] A`. -/
@[expose] def IsProperLocalAutomorphism (Φ : A →ₗ[R] A) : Prop :=
  IsLocalAutomorphism Φ ∧ ¬ ∃ φ : A ≃ₙₐ[R] A, ∀ x : A, φ x = Φ x

/-- Function-level unfolding of `NonAssocAlg.IsLocalAutomorphism`. -/
theorem isLocalAutomorphism_def :
    (IsLocalAutomorphism : (A →ₗ[R] A) → Prop) =
      fun Φ ↦ ∀ x : A, ∃ φ : A ≃ₙₐ[R] A, Φ x = φ x := rfl

/-- Pointwise characterization of `NonAssocAlg.IsLocalAutomorphism`. -/
theorem isLocalAutomorphism_iff {Φ : A →ₗ[R] A} :
    IsLocalAutomorphism Φ ↔ ∀ x : A, ∃ φ : A ≃ₙₐ[R] A, Φ x = φ x :=
  Iff.rfl

/-- Function-level unfolding of `NonAssocAlg.IsProperLocalAutomorphism`. -/
theorem isProperLocalAutomorphism_def :
    (IsProperLocalAutomorphism : (A →ₗ[R] A) → Prop) =
      fun Φ ↦ IsLocalAutomorphism Φ ∧ ¬ ∃ φ : A ≃ₙₐ[R] A, ∀ x : A, φ x = Φ x := rfl

/-- Characterization of `NonAssocAlg.IsProperLocalAutomorphism`. -/
theorem isProperLocalAutomorphism_iff {Φ : A →ₗ[R] A} :
    IsProperLocalAutomorphism Φ ↔
      IsLocalAutomorphism Φ ∧ ¬ ∃ φ : A ≃ₙₐ[R] A, ∀ x : A, φ x = Φ x :=
  Iff.rfl

/-- Characterization of `NonAssocAlg.IsProperLocalAutomorphism` using
`NonUnitalAlgEquiv.toLinearMap`. -/
theorem isProperLocalAutomorphism_iff_toLinearMap {Φ : A →ₗ[R] A} :
    IsProperLocalAutomorphism Φ ↔
      IsLocalAutomorphism Φ ∧ ¬ ∃ φ : A ≃ₙₐ[R] A, φ.toLinearMap = Φ := by
  simp only [isProperLocalAutomorphism_iff, LinearMap.ext_iff, NonUnitalAlgEquiv.toLinearMap_apply]

/-- Every global non-unital algebra automorphism is a local automorphism. -/
theorem isLocalAutomorphism_toLinearMap (φ : A ≃ₙₐ[R] A) :
    IsLocalAutomorphism φ.toLinearMap :=
  fun _ ↦ ⟨φ, rfl⟩

/-- No global non-unital algebra automorphism is a proper local automorphism. -/
theorem not_isProperLocalAutomorphism_toLinearMap (φ : A ≃ₙₐ[R] A) :
    ¬ IsProperLocalAutomorphism φ.toLinearMap :=
  fun h ↦ h.2 ⟨φ, fun _ ↦ rfl⟩

/-- The identity linear map is a local automorphism. -/
theorem isLocalAutomorphism_id : IsLocalAutomorphism (LinearMap.id : A →ₗ[R] A) :=
  fun _ ↦ ⟨NonUnitalAlgEquiv.refl R A, rfl⟩

/-- Right composition of a local automorphism with a global automorphism is a local automorphism. -/
theorem IsLocalAutomorphism.comp_nonUnitalAlgEquiv {Φ : A →ₗ[R] A} (hΦ : IsLocalAutomorphism Φ)
    (ψ : A ≃ₙₐ[R] A) : IsLocalAutomorphism (Φ.comp ψ.toLinearMap) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := hΦ (ψ x)
  exact ⟨ψ.trans φ, by simpa using hφ⟩

/-- Left composition of a local automorphism with a global automorphism is a local automorphism. -/
theorem IsLocalAutomorphism.nonUnitalAlgEquiv_comp {Φ : A →ₗ[R] A} (hΦ : IsLocalAutomorphism Φ)
    (ψ : A ≃ₙₐ[R] A) : IsLocalAutomorphism (ψ.toLinearMap.comp Φ) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := hΦ x
  exact ⟨φ.trans ψ, by simpa using congrArg ψ hφ⟩

/-- Right composition of a proper local automorphism with a global automorphism remains proper. -/
theorem IsProperLocalAutomorphism.comp_nonUnitalAlgEquiv {Φ : A →ₗ[R] A}
    (hΦ : IsProperLocalAutomorphism Φ) (ψ : A ≃ₙₐ[R] A) :
    IsProperLocalAutomorphism (Φ.comp ψ.toLinearMap) := by
  refine ⟨hΦ.1.comp_nonUnitalAlgEquiv ψ, fun ⟨φ, hφ⟩ ↦ hΦ.2 ⟨ψ.symm.trans φ, fun x ↦ ?_⟩⟩
  simpa using hφ (ψ.symm x)

/-- Left composition of a proper local automorphism with a global automorphism remains proper. -/
theorem IsProperLocalAutomorphism.nonUnitalAlgEquiv_comp {Φ : A →ₗ[R] A}
    (hΦ : IsProperLocalAutomorphism Φ) (ψ : A ≃ₙₐ[R] A) :
    IsProperLocalAutomorphism (ψ.toLinearMap.comp Φ) := by
  refine ⟨hΦ.1.nonUnitalAlgEquiv_comp ψ, fun ⟨φ, hφ⟩ ↦ hΦ.2 ⟨φ.trans ψ.symm, fun x ↦ ?_⟩⟩
  simpa using congrArg ψ.symm (hφ x)

/-- Every local automorphism is injective. -/
theorem IsLocalAutomorphism.injective {Φ : A →ₗ[R] A} (hΦ : IsLocalAutomorphism Φ) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, hφ⟩ := hΦ x
  exact φ.injective (show φ x = φ 0 by rw [← hφ, hx, map_zero])

/-- On a nontrivial nonassociative algebra, the zero linear map is not a local automorphism. -/
theorem not_isLocalAutomorphism_zero [Nontrivial A] :
    ¬ IsLocalAutomorphism (0 : A →ₗ[R] A) := by
  intro h0
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact hxy (h0.injective (show (0 : A →ₗ[R] A) x = (0 : A →ₗ[R] A) y by
    simp only [LinearMap.zero_apply]))

end LocalAutomorphism

section LocalAutomorphismTransport

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

private lemma isLocalAutomorphism_conj_of_isLocalAutomorphism (e : A ≃ₙₐ[R] B) {Φ : A →ₗ[R] A}
    (hΦ : IsLocalAutomorphism Φ) : IsLocalAutomorphism (e.toLinearEquiv.conj Φ) := fun y ↦ by
  obtain ⟨φ, hφ⟩ := hΦ (e.symm y)
  refine ⟨e.symm.trans (φ.trans e), ?_⟩
  rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply]
  change e (Φ (e.symm y)) = e (φ (e.symm y))
  rw [hφ]

/-- Transport of `NonAssocAlg.IsLocalAutomorphism` along a non-unital `R`-algebra isomorphism
`e : A ≃ₙₐ[R] B`. -/
theorem isLocalAutomorphism_conj_iff (e : A ≃ₙₐ[R] B) (Φ : A →ₗ[R] A) :
    IsLocalAutomorphism (e.toLinearEquiv.conj Φ) ↔ IsLocalAutomorphism Φ := by
  refine ⟨fun h ↦ ?_, isLocalAutomorphism_conj_of_isLocalAutomorphism e⟩
  have h' := isLocalAutomorphism_conj_of_isLocalAutomorphism e.symm h
  rwa [linearEquiv_symm_conj_conj e Φ] at h'

/-- Transport of `NonAssocAlg.IsProperLocalAutomorphism` along a non-unital `R`-algebra isomorphism
`e : A ≃ₙₐ[R] B`. -/
theorem isProperLocalAutomorphism_conj_iff (e : A ≃ₙₐ[R] B) (Φ : A →ₗ[R] A) :
    IsProperLocalAutomorphism (e.toLinearEquiv.conj Φ) ↔ IsProperLocalAutomorphism Φ := by
  rw [isProperLocalAutomorphism_iff, isProperLocalAutomorphism_iff, isLocalAutomorphism_conj_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨φ', hφ'⟩
    refine ⟨e.trans (φ'.trans e.symm), fun x ↦ ?_⟩
    have hx := hφ' (e x)
    rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply]
    change e.symm (φ' (e x)) = Φ x
    rw [hx]
    change e.symm (e (Φ (e.symm (e x)))) = Φ x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · rintro ⟨φ, hφ⟩
    refine ⟨e.symm.trans (φ.trans e), fun y ↦ ?_⟩
    rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply]
    change e (φ (e.symm y)) = e (Φ (e.symm y))
    rw [hφ (e.symm y)]

end LocalAutomorphismTransport

section FiniteDimensionalLocalAutomorphism

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]

/-- Every local automorphism of a finite-dimensional nonassociative algebra over a field is
bijective. -/
theorem IsLocalAutomorphism.bijective {Φ : A →ₗ[K] A} (hΦ : IsLocalAutomorphism Φ) :
    Function.Bijective Φ :=
  ⟨hΦ.injective, LinearMap.injective_iff_surjective.mp hΦ.injective⟩

/-- Every local automorphism of a finite-dimensional nonassociative algebra over a field is
surjective. -/
theorem IsLocalAutomorphism.surjective {Φ : A →ₗ[K] A} (hΦ : IsLocalAutomorphism Φ) :
    Function.Surjective Φ :=
  hΦ.bijective.2

/-- Every local automorphism of a finite-dimensional zero-product algebra over a field agrees
everywhere with a global non-unital algebra automorphism. -/
theorem IsLocalAutomorphism.exists_nonUnitalAlgEquiv_of_mul_eq_zero
    (hmul : ∀ x y : A, x * y = 0) {Φ : A →ₗ[K] A} (hΦ : IsLocalAutomorphism Φ) :
    ∃ φ : A ≃ₙₐ[K] A, φ.toLinearMap = Φ := by
  let e : A ≃ₗ[K] A := LinearEquiv.ofBijective Φ hΦ.bijective
  refine ⟨{ e.toEquiv with
    map_mul' := fun x y ↦ by simp [hmul]
    map_add' := e.map_add
    map_smul' := e.map_smul }, ?_⟩
  ext x
  rfl

/-- A finite-dimensional zero-product algebra over a field admits no proper local automorphisms. -/
theorem not_isProperLocalAutomorphism_of_mul_eq_zero (hmul : ∀ x y : A, x * y = 0)
    (Φ : A →ₗ[K] A) : ¬ IsProperLocalAutomorphism Φ := by
  intro h
  obtain ⟨φ, hφ⟩ :=
    (isProperLocalAutomorphism_iff_toLinearMap.mp h).1.exists_nonUnitalAlgEquiv_of_mul_eq_zero hmul
  exact h.2 ⟨φ, fun x ↦ LinearMap.congr_fun hφ x⟩

end FiniteDimensionalLocalAutomorphism

/-! ### 4. Direct-product witnesses -/

section Witnesses

/-- Coordinate swap on `R × R` as a non-unital `R`-algebra automorphism. -/
@[expose] def prodSwapNonUnitalAlgEquiv (R : Type*) [Semiring R] : (R × R) ≃ₙₐ[R] (R × R) where
  __ := (RingEquiv.prodComm : R × R ≃+* R × R)
  map_smul' _ _ := rfl

/-- Evaluating `prodSwapNonUnitalAlgEquiv R` swaps the coordinates `(a, b)` to `(b, a)`. -/
@[simp, grind =]
theorem prodSwapNonUnitalAlgEquiv_apply {R : Type*} [Semiring R] (x : R × R) :
    prodSwapNonUnitalAlgEquiv R x = (x.2, x.1) := rfl

/-- Evaluating `(prodSwapNonUnitalAlgEquiv R).symm` swaps the coordinates `(a, b)` to `(b, a)`. -/
@[simp, grind =]
theorem prodSwapNonUnitalAlgEquiv_symm_apply {R : Type*} [Semiring R] (x : R × R) :
    (prodSwapNonUnitalAlgEquiv R).symm x = (x.2, x.1) := rfl

private lemma derivation_prod_off_diag {R : Type*} [CommRing R]
    (D : TauCeti.derivationLieAlgebra R (R × R)) :
    ((D : (R × R) →ₗ[R] (R × R)) ((0 : R), (1 : R))).1 = 0 ∧
      ((D : (R × R) →ₗ[R] (R × R)) ((1 : R), (0 : R))).2 = 0 := by
  have hmul : ((1 : R), (0 : R)) * ((0 : R), (1 : R)) = (0, 0) := by ext <;> simp
  have hleib := TauCeti.derivationLieAlgebra.leibniz D ((1 : R), (0 : R)) ((0 : R), (1 : R))
  have hzero : (D : Module.End R (R × R)) (0, 0) = 0 := map_zero (D : Module.End R (R × R))
  rw [hmul, hzero] at hleib
  exact ⟨by simpa using (congrArg Prod.fst hleib).symm,
    by simpa using (congrArg Prod.snd hleib).symm⟩

/-- Every local derivation of `R × R` is a global derivation, so `R × R` admits no proper local
derivations. -/
theorem not_isProperLocalDerivation_prod {R : Type*} [CommRing R]
    (Δ : (R × R) →ₗ[R] (R × R)) : ¬ IsProperLocalDerivation Δ := by
  intro hΔ
  -- Step 1: evaluate `Δ` at the idempotents `(1, 0)`, `(0, 1)`, and their sum `(1, 1)`.
  obtain ⟨D₁, hD₁⟩ := hΔ.1 ((1 : R), (0 : R))
  obtain ⟨D₂, hD₂⟩ := hΔ.1 ((0 : R), (1 : R))
  obtain ⟨D₃, hD₃⟩ := hΔ.1 ((1 : R), (1 : R))
  have hΔ10_snd : (Δ ((1 : R), (0 : R))).2 = 0 := by
    rw [hD₁]; exact (derivation_prod_off_diag D₁).2
  have hΔ01_fst : (Δ ((0 : R), (1 : R))).1 = 0 := by
    rw [hD₂]; exact (derivation_prod_off_diag D₂).1
  -- Step 2: match `Δ` and `D₃` on `(1, 0)` and `(0, 1)` using off-diagonal vanishing.
  have hsum : Δ ((1 : R), (0 : R)) + Δ ((0 : R), (1 : R)) =
      (D₃ : (R × R) →ₗ[R] (R × R)) ((1 : R), (0 : R)) +
        (D₃ : (R × R) →ₗ[R] (R × R)) ((0 : R), (1 : R)) := by
    rw [← map_add, ← map_add]
    have h11 : ((1 : R), (0 : R)) + ((0 : R), (1 : R)) = ((1 : R), (1 : R)) := by ext <;> simp
    rw [h11]
    exact hD₃
  have h10_eq : (D₃ : (R × R) →ₗ[R] (R × R)) ((1 : R), (0 : R)) = Δ ((1 : R), (0 : R)) := by
    ext
    · have hfst := congrArg Prod.fst hsum
      simp only [Prod.fst_add, hΔ01_fst, (derivation_prod_off_diag D₃).1, add_zero] at hfst
      exact hfst.symm
    · rw [hΔ10_snd]; exact (derivation_prod_off_diag D₃).2
  have h01_eq : (D₃ : (R × R) →ₗ[R] (R × R)) ((0 : R), (1 : R)) = Δ ((0 : R), (1 : R)) := by
    ext
    · rw [hΔ01_fst]; exact (derivation_prod_off_diag D₃).1
    · have hsnd := congrArg Prod.snd hsum
      simp only [Prod.snd_add, hΔ10_snd, (derivation_prod_off_diag D₃).2, zero_add] at hsnd
      exact hsnd.symm
  -- Step 3: deduce `D₃ = Δ` globally by `R`-linearity on `(x.1, 0) + (0, x.2)`.
  refine hΔ.2 ⟨D₃, LinearMap.ext fun x ↦ ?_⟩
  have hx : x = x.1 • ((1 : R), (0 : R)) + x.2 • ((0 : R), (1 : R)) := by ext <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h10_eq, h01_eq]
  conv_rhs => rw [hx, map_add, map_smul, map_smul]

/-- The coordinate swap on `R × R` is a local `R`-algebra automorphism. -/
theorem isLocalAutomorphism_prodSwap {R : Type*} [CommRing R] :
    IsLocalAutomorphism (prodSwapNonUnitalAlgEquiv R).toLinearMap :=
  isLocalAutomorphism_toLinearMap (prodSwapNonUnitalAlgEquiv R)

/-- The coordinate swap on `R × R` is not a proper local `R`-algebra automorphism. -/
theorem not_isProperLocalAutomorphism_prodSwap {R : Type*} [CommRing R] :
    ¬ IsProperLocalAutomorphism (prodSwapNonUnitalAlgEquiv R).toLinearMap :=
  not_isProperLocalAutomorphism_toLinearMap (prodSwapNonUnitalAlgEquiv R)

/-- On `R × R` over a nontrivial commutative ring `R`, the zero linear map is not a local
automorphism. -/
theorem not_isLocalAutomorphism_zero_prod {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsLocalAutomorphism (0 : (R × R) →ₗ[R] (R × R)) :=
  not_isLocalAutomorphism_zero

end Witnesses

end NonAssocAlg

end
