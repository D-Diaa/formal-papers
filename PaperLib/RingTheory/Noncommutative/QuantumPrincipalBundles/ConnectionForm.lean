/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.StrongConnection
public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.TrivialBundle
public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.UniversalCalculus

/-!
# Connection One-Forms, Horizontal–Vertical Splittings, and Group-Algebra Bundles

Over a commutative ring `R`, a right `H`-comodule algebra `A` over an `R`-Hopf algebra `H` carries
a natural right `H`-comodule structure on the augmentation submodule `H⁺` via
`TauCeti.Comodule.augmentationRightAdjoint` and on the unital universal one-forms `unitalOneForms`
via `unitalOneFormsComodule`. A **connection one-form** is an `R`-linear map
`ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A` satisfying the vertical
normalization `verticalMap R H A (ω h) = 1 ⊗ₜ[R] h` and right-adjoint equivariance with respect to
`TauCeti.Comodule.tensorCoact`.

Without any flatness assumption on `A` or `H`, this module (in namespace
`PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`, proved unconditionally under standard
Lean axioms) develops the theory of connection one-forms, constructs their left `A`-linear vertical
sections `A ⊗[R] H⁺ →ₗ[A] unitalOneForms R A` splitting `verticalMap R H A` and yielding the
horizontal–vertical direct-sum decomposition
`unitalOneForms R A = ker(verticalMap R H A) ⊕ range(ω.verticalSection)` (hence
`horizontalOneForms R H A ⊕ range(ω.verticalSection)` on balanced Hopf–Galois extensions), restricts
every strong connection `ℓ` on a Hopf algebra with bijective antipode to an induced connection
one-form, specializes the universal exact sequence and strong-connection machinery to trivial
bundles `B₀ ⊗[R] H`, and contrasts group-algebra quantum principal bundles over `MonoidAlgebra R G`
with non-principal trivial coactions.

## Main definitions

* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.IsConnectionOneForm`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`: predicate and
  bundled structure for right-adjoint equivariant connection one-forms
  `Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A`, together with
  `ConnectionOneForm.toComoduleHom` and `ConnectionOneForm.ofIsConnectionOneForm`.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm.verticalSection`:
  the left `A`-linear vertical section `a ⊗ₜ[R] h ↦ a • ω h` splitting `verticalMap R H A`.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.StrongConnection.toConnectionOneForm`:
  restriction of a strong connection `ℓ` (over a Hopf algebra with bijective antipode) to
  `Comodule.augmentationSubmodule R H` landing in `unitalOneForms R A`.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.trivialStrongConnection`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.trivialConnectionOneForm`: canonical
  strong connection and connection one-form on the trivial bundle `B₀ ⊗[R] H` when the antipode
  of `H` is bijective.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.monoidAlgebraStrongConnection`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.trivialBundleMonoidAlgebraStrongConnection`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.monoidAlgebraConnectionOneForm`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.trivialBundleMonoidAlgebraConnectionOneForm`:
  canonical strong connections and connection one-forms on group-algebra bundles over
  `MonoidAlgebra R G`.

## Main results

* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.isConnectionOneForm_iff_unitalOneFormsCoact`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`
  `.unitalOneFormsCoact_apply`:
  equivalence between ambient diagonal right-adjoint equivariance and intrinsic
  `unitalOneFormsCoact`-colinearity without flatness assumptions.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`
  `.verticalMap_comp_verticalSection`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`
  `.surjective_verticalMap`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`
  `.hasSurjectiveCanonicalMap`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`
  `.isCompl_ker_verticalMap_range_verticalSection`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.ConnectionOneForm`
  `.isCompl_horizontalOneForms_range_verticalSection`:
  splitting of `verticalMap R H A`, surjectivity of the vertical and total canonical maps, and the
  horizontal–vertical direct-sum decomposition of `unitalOneForms R A`.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.surjective_verticalMap_trivialBundle`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.ker_verticalMap_trivialBundle_eq_horizontalOneForms`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.exact_subtype_verticalMap_trivialBundle`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.isStrongConnection_trivialConnectionMap`:
  short exactness of the universal first-order sequence on `B₀ ⊗[R] H` without flatness or
  bijective-antipode hypotheses, and strong-connection verification for `trivialConnectionMap`.
* `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.maurerCartanMap_monoidAlgebra_single`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.monoidAlgebraConnectionOneForm_single_sub_one_ne_zero`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.not_surjective_verticalMap_trivial_monoidAlgebra`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.isEmpty_strongConnection_trivial_monoidAlgebra`,
  `PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles`
  `.isEmpty_connectionOneForm_trivial_monoidAlgebra`:
  explicit Maurer–Cartan evaluation, non-degeneracy on `single g 1 - 1` (`g ≠ 1`), and
  obstructions to strong connections and connection one-forms for the trivial coaction on `R` over
  nontrivial `R` and `G`.

## References

* T. Brzeziński and S. Majid, *Quantum group gauge theory on quantum spaces*, Comm. Math. Phys.
  (1993).
* P. M. Hajac, *Strong connections on quantum principal bundles*, Comm. Math. Phys. (1996).
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, American Mathematical Society (1993), ISBN 978-0-8218-0738-5,
  doi:10.1090/cbms/082.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics **155**,
  Springer-Verlag, New York, ISBN 0-387-94370-6, MR1321145, doi:10.1007/978-1-4612-0783-2.
* E. J. Beggs and S. Majid, *Quantum Riemannian Geometry*, Springer (2020).

## Tags

quantum principal bundle, Hopf–Galois extension, connection one-form, strong connection,
Maurer–Cartan form, universal differential calculus
-/

public section

open scoped TensorProduct Coalgebra
open TauCeti TauCeti.ComoduleAlgebra

namespace PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles

/-! ### Connection one-forms and horizontal-vertical direct-sum splittings -/

section ConnectionOneForm

variable (R H A : Type*) [CommRing R] [Ring H] [HopfAlgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- Predicate asserting that an `R`-linear map
`ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A` is a **connection one-form** on a
right `H`-comodule algebra `A`: it splits `verticalMap R H A` along `1 ⊗ₜ[R] ·` and intertwines
`Comodule.augmentationRightAdjointCoact R H` with the ambient diagonal right `H`-coaction
`Comodule.tensorCoact` on `A ⊗[R] A`. -/
def IsConnectionOneForm
    (ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A) : Prop :=
  (∀ h : Comodule.augmentationSubmodule R H, verticalMap R H A (ω h) = 1 ⊗ₜ[R] h) ∧
    (∀ h : Comodule.augmentationSubmodule R H,
      Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) (ω h).1 =
        (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ ω).rTensor H
          (Comodule.augmentationRightAdjointCoact R H h))

variable {R H A} in
/-- Definitional unfolding of `IsConnectionOneForm`. -/
theorem isConnectionOneForm_def
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A} :
    IsConnectionOneForm R H A ω =
      ((∀ h : Comodule.augmentationSubmodule R H, verticalMap R H A (ω h) = 1 ⊗ₜ[R] h) ∧
        (∀ h : Comodule.augmentationSubmodule R H,
          Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) (ω h).1 =
            (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ ω).rTensor H
              (Comodule.augmentationRightAdjointCoact R H h))) := by
  rfl

variable {R H A} in
/-- Characterization of `IsConnectionOneForm` by vertical normalization and ambient right-adjoint
equivariance. -/
theorem isConnectionOneForm_iff
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A} :
    IsConnectionOneForm R H A ω ↔
      (∀ h : Comodule.augmentationSubmodule R H, verticalMap R H A (ω h) = 1 ⊗ₜ[R] h) ∧
        (∀ h : Comodule.augmentationSubmodule R H,
          Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) (ω h).1 =
            (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ ω).rTensor H
              (Comodule.augmentationRightAdjointCoact R H h)) :=
  Iff.rfl

variable {R H A} in
/-- Because `((unitalOneForms R A).restrictScalars R).subtype.rTensor H` is split injective without
any flatness hypothesis, ambient right-adjoint equivariance in `IsConnectionOneForm` is equivalent
to intrinsic equivariance with respect to `unitalOneFormsCoact R H A`. -/
theorem isConnectionOneForm_iff_unitalOneFormsCoact
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A} :
    IsConnectionOneForm R H A ω ↔
      (∀ h : Comodule.augmentationSubmodule R H, verticalMap R H A (ω h) = 1 ⊗ₜ[R] h) ∧
        (∀ h : Comodule.augmentationSubmodule R H,
          unitalOneFormsCoact R H A (ω h) =
            ω.rTensor H (Comodule.augmentationRightAdjointCoact R H h)) := by
  rw [isConnectionOneForm_iff]
  have hcomp (w : Comodule.augmentationSubmodule R H ⊗[R] H) :
      ((unitalOneForms R A).restrictScalars R).subtype.rTensor H (ω.rTensor H w) =
        (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ ω).rTensor H w :=
    LinearMap.congr_fun
      (show ((unitalOneForms R A).restrictScalars R).subtype.rTensor H ∘ₗ ω.rTensor H =
          (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ ω).rTensor H from
        TensorProduct.ext' fun _ _ ↦ rfl) w
  refine and_congr_right' ⟨fun hcoact h ↦ ?_, fun hcoact h ↦ ?_⟩
  · apply injective_rTensor_subtype_unitalOneForms
    rw [rTensor_subtype_unitalOneFormsCoact, hcomp]
    exact hcoact h
  · rw [← rTensor_subtype_unitalOneFormsCoact, hcoact h, hcomp]

/-- A **connection one-form** on a right `H`-comodule algebra `A` over an `R`-Hopf algebra `H`: an
`R`-linear map `Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A` satisfying
`verticalMap R H A (ω h) = 1 ⊗ₜ[R] h` and right `Comodule.augmentationRightAdjointCoact`-colinearity
into `(A ⊗[R] A) ⊗[R] H`. -/
structure ConnectionOneForm extends
    Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A where
  /-- Vertical normalization: `verticalMap R H A (toLinearMap h) = 1 ⊗ₜ[R] h`. -/
  verticalMap_apply' (h : Comodule.augmentationSubmodule R H) :
    verticalMap R H A (toLinearMap h) = 1 ⊗ₜ[R] h
  /-- Ambient right-adjoint equivariance inside `(A ⊗[R] A) ⊗[R] H`. -/
  tensorCoact_coe' (h : Comodule.augmentationSubmodule R H) :
    Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) (toLinearMap h).1 =
      (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ toLinearMap).rTensor H
        (Comodule.augmentationRightAdjointCoact R H h)

namespace ConnectionOneForm

variable {R H A}

/-- `FunLike` instance coercing a connection one-form to a function
`Comodule.augmentationSubmodule R H → unitalOneForms R A`. -/
instance instFunLike :
    FunLike (ConnectionOneForm R H A)
      (Comodule.augmentationSubmodule R H) (unitalOneForms R A) where
  coe ω := ω.toLinearMap
  coe_injective ω₁ ω₂ h := by
    have hlin : ω₁.toLinearMap = ω₂.toLinearMap := LinearMap.ext (congrFun h)
    cases ω₁; cases ω₂; cases hlin; rfl

/-- `LinearMapClass` instance making every connection one-form an `R`-linear map. -/
instance instLinearMapClass :
    LinearMapClass (ConnectionOneForm R H A) R
      (Comodule.augmentationSubmodule R H) (unitalOneForms R A) where
  map_add ω := ω.toLinearMap.map_add
  map_smulₛₗ ω := ω.toLinearMap.map_smul

/-- Two connection one-forms are equal when they agree pointwise on
`Comodule.augmentationSubmodule R H`. -/
@[ext]
theorem ext {ω₁ ω₂ : ConnectionOneForm R H A}
    (h : ∀ x : Comodule.augmentationSubmodule R H, ω₁ x = ω₂ x) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

/-- A connection one-form is uniquely determined by its underlying `R`-linear map. -/
theorem toLinearMap_injective :
    Function.Injective (ConnectionOneForm.toLinearMap :
      ConnectionOneForm R H A →
        Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A) := by
  intro ω₁ ω₂ h; exact ConnectionOneForm.ext (LinearMap.congr_fun h)

/-- Function coercion of `ω.toLinearMap` agrees with function coercion of `ω`. -/
@[simp]
theorem coe_toLinearMap (ω : ConnectionOneForm R H A) : ⇑ω.toLinearMap = ω := rfl

/-- Coercing a `ConnectionOneForm` via `LinearMapClass` recovers its underlying `toLinearMap`. -/
@[simp]
theorem ofClass_eq_toLinearMap (ω : ConnectionOneForm R H A) :
    (ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A) = ω.toLinearMap := rfl

/-- Vertical normalization of a connection one-form: `verticalMap R H A (ω h) = 1 ⊗ₜ[R] h`. -/
@[simp, grind =]
theorem verticalMap_apply (ω : ConnectionOneForm R H A)
    (h : Comodule.augmentationSubmodule R H) :
    verticalMap R H A (ω h) = 1 ⊗ₜ[R] h :=
  ω.verticalMap_apply' h

/-- Ambient right-adjoint equivariance of `ω` inside `(A ⊗[R] A) ⊗[R] H`. -/
theorem tensorCoact_coe (ω : ConnectionOneForm R H A)
    (h : Comodule.augmentationSubmodule R H) :
    Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) (ω h).1 =
      (((unitalOneForms R A).restrictScalars R).subtype ∘ₗ ω.toLinearMap).rTensor H
        (Comodule.augmentationRightAdjointCoact R H h) :=
  ω.tensorCoact_coe' h

/-- The underlying linear map of any bundled `ConnectionOneForm` satisfies
`IsConnectionOneForm`. -/
theorem isConnectionOneForm (ω : ConnectionOneForm R H A) :
    IsConnectionOneForm R H A ω.toLinearMap :=
  ⟨ω.verticalMap_apply', ω.tensorCoact_coe'⟩

/-- Intrinsic right-adjoint equivariance of a connection one-form with respect to
`unitalOneFormsCoact R H A`. -/
@[simp]
theorem unitalOneFormsCoact_apply (ω : ConnectionOneForm R H A)
    (h : Comodule.augmentationSubmodule R H) :
    unitalOneFormsCoact R H A (ω h) =
      ω.toLinearMap.rTensor H (Comodule.augmentationRightAdjointCoact R H h) :=
  (isConnectionOneForm_iff_unitalOneFormsCoact.mp ω.isConnectionOneForm).2 h

/-- Bundle an `R`-linear map satisfying `IsConnectionOneForm` into a `ConnectionOneForm`. -/
def ofIsConnectionOneForm
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A}
    (hω : IsConnectionOneForm R H A ω) : ConnectionOneForm R H A :=
  ⟨ω, hω.1, hω.2⟩

/-- Definitional unfolding of `ConnectionOneForm.ofIsConnectionOneForm`. -/
theorem ofIsConnectionOneForm_def
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A}
    {hω : IsConnectionOneForm R H A ω} :
    ofIsConnectionOneForm hω =
      ⟨ω, (isConnectionOneForm_iff.mp hω).1, (isConnectionOneForm_iff.mp hω).2⟩ := by
  rfl

/-- The underlying linear map of `ofIsConnectionOneForm hω` is `ω`. -/
@[simp]
theorem toLinearMap_ofIsConnectionOneForm
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A}
    {hω : IsConnectionOneForm R H A ω} :
    (ofIsConnectionOneForm hω).toLinearMap = ω := by
  rfl

/-- Pointwise evaluation of `ofIsConnectionOneForm hω` agrees with `ω`. -/
@[simp, grind =]
theorem ofIsConnectionOneForm_apply
    {ω : Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A}
    {hω : IsConnectionOneForm R H A ω}
    (h : Comodule.augmentationSubmodule R H) :
    ofIsConnectionOneForm hω h = ω h := by
  rfl

/-- A connection one-form `ω` bundled as a morphism of right `H`-comodules from
`(Comodule.augmentationSubmodule R H, Comodule.augmentationRightAdjoint R H)` to
`(unitalOneForms R A, unitalOneFormsComodule R H A)`. -/
noncomputable def toComoduleHom (ω : ConnectionOneForm R H A) :
    let : Comodule R H (Comodule.augmentationSubmodule R H) := Comodule.augmentationRightAdjoint R H
    let : Comodule R H (unitalOneForms R A) := unitalOneFormsComodule R H A
    Comodule.Hom R H (Comodule.augmentationSubmodule R H) (unitalOneForms R A) :=
  let : Comodule R H (Comodule.augmentationSubmodule R H) := Comodule.augmentationRightAdjoint R H
  let : Comodule R H (unitalOneForms R A) := unitalOneFormsComodule R H A
  { toLinearMap := ω.toLinearMap
    map_coact := LinearMap.ext fun h ↦ by
      simp only [LinearMap.comp_apply, Comodule.augmentationRightAdjoint_coact,
        unitalOneFormsComodule_coact]
      exact (ω.unitalOneFormsCoact_apply h).symm }

/-- Definitional underlying linear map of `ConnectionOneForm.toComoduleHom`. -/
theorem toComoduleHom_def (ω : ConnectionOneForm R H A) :
    (let : Comodule R H (Comodule.augmentationSubmodule R H) :=
        Comodule.augmentationRightAdjoint R H;
      let : Comodule R H (unitalOneForms R A) := unitalOneFormsComodule R H A;
      ω.toComoduleHom.toLinearMap) = ω.toLinearMap := by
  rfl

/-- Pointwise evaluation of `ω.toComoduleHom` agrees with `ω`. -/
@[simp, grind =]
theorem toComoduleHom_apply (ω : ConnectionOneForm R H A)
    (h : Comodule.augmentationSubmodule R H) :
    (let : Comodule R H (Comodule.augmentationSubmodule R H) :=
        Comodule.augmentationRightAdjoint R H;
      let : Comodule R H (unitalOneForms R A) := unitalOneFormsComodule R H A;
      ω.toComoduleHom h) = ω h := by
  rfl

/-- The left `A`-linear **vertical section**
`A ⊗[R] Comodule.augmentationSubmodule R H →ₗ[A] unitalOneForms R A` induced by a connection
one-form `ω`, sending `a ⊗ₜ[R] h` to `a • ω h`. -/
noncomputable def verticalSection (ω : ConnectionOneForm R H A) :
    A ⊗[R] Comodule.augmentationSubmodule R H →ₗ[A] unitalOneForms R A :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A
      (Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A) ω.toLinearMap)

/-- Definitional unfolding of `ConnectionOneForm.verticalSection`. -/
theorem verticalSection_def (ω : ConnectionOneForm R H A) :
    ω.verticalSection =
      TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton A
          (Comodule.augmentationSubmodule R H →ₗ[R] unitalOneForms R A) ω.toLinearMap) := by
  rfl

/-- On pure tensors `a ⊗ₜ[R] h`, `ω.verticalSection` returns `a • ω h`. -/
@[simp, grind =]
theorem verticalSection_tmul (ω : ConnectionOneForm R H A)
    (a : A) (h : Comodule.augmentationSubmodule R H) :
    ω.verticalSection (a ⊗ₜ[R] h) = a • ω h := by
  rfl

/-- `ω.verticalSection` is a right inverse to `verticalMap R H A` as a left `A`-linear map. -/
@[simp]
theorem verticalMap_comp_verticalSection (ω : ConnectionOneForm R H A) :
    verticalMap R H A ∘ₗ ω.verticalSection = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.ext fun a h ↦ by simp [TensorProduct.smul_tmul']

/-- Pointwise right-inverse identity `verticalMap R H A (ω.verticalSection v) = v`. -/
@[simp, grind =]
theorem verticalMap_verticalSection (ω : ConnectionOneForm R H A)
    (v : A ⊗[R] Comodule.augmentationSubmodule R H) :
    verticalMap R H A (ω.verticalSection v) = v :=
  LinearMap.congr_fun ω.verticalMap_comp_verticalSection v

/-- The left `A`-linear vertical section `ω.verticalSection` is injective. -/
theorem injective_verticalSection (ω : ConnectionOneForm R H A) :
    Function.Injective ω.verticalSection :=
  Function.LeftInverse.injective ω.verticalMap_verticalSection

/-- Every connection one-form on `A` witnesses surjectivity of `verticalMap R H A`. -/
theorem surjective_verticalMap (ω : ConnectionOneForm R H A) :
    Function.Surjective (verticalMap R H A) :=
  Function.RightInverse.surjective ω.verticalMap_verticalSection

/-- Every connection one-form on `A` witnesses `HasSurjectiveCanonicalMap R H A`. -/
theorem hasSurjectiveCanonicalMap (ω : ConnectionOneForm R H A) :
    HasSurjectiveCanonicalMap R H A :=
  surjective_verticalMap_iff_hasSurjectiveCanonicalMap.mp ω.surjective_verticalMap

/-- **Horizontal-vertical direct-sum decomposition**: for any connection one-form `ω`, the left
`A`-module `unitalOneForms R A` decomposes as the internal direct sum of `ker(verticalMap R H A)`
and `range(ω.verticalSection)` via `η = (η - ω.verticalSection (verticalMap R H A η)) +
ω.verticalSection (verticalMap R H A η)`. -/
theorem isCompl_ker_verticalMap_range_verticalSection (ω : ConnectionOneForm R H A) :
    IsCompl (LinearMap.ker (verticalMap R H A)) (LinearMap.range ω.verticalSection) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro η ⟨hker, v, rfl⟩
    have hv : verticalMap R H A (ω.verticalSection v) = 0 := LinearMap.mem_ker.mp hker
    rw [ω.verticalMap_verticalSection] at hv
    rw [hv, map_zero]
    exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]
    intro η _
    have hmem_ker : η - ω.verticalSection (verticalMap R H A η) ∈
        LinearMap.ker (verticalMap R H A) := by
      rw [LinearMap.mem_ker, map_sub, ω.verticalMap_verticalSection, sub_self]
    have hmem_range : ω.verticalSection (verticalMap R H A η) ∈
        LinearMap.range ω.verticalSection :=
      ⟨verticalMap R H A η, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hmem_ker hmem_range

/-- On any balanced Hopf-Galois extension `A`, a connection one-form `ω` splits `unitalOneForms R A`
as the internal direct sum of `horizontalOneForms R H A` and `range(ω.verticalSection)`. -/
theorem isCompl_horizontalOneForms_range_verticalSection (ω : ConnectionOneForm R H A)
    [IsBalancedHopfGalois R H A] :
    IsCompl (horizontalOneForms R H A) (LinearMap.range ω.verticalSection) := by
  have hker : LinearMap.ker (verticalMap R H A) = horizontalOneForms R H A :=
    (isBalancedHopfGalois_iff_universal_exact (R := R) (H := H) (A := A)).mp inferInstance |>.2
  rw [← hker]
  exact ω.isCompl_ker_verticalMap_range_verticalSection

end ConnectionOneForm

end ConnectionOneForm

/-! ### Restriction of strong connections to connection one-forms -/

section StrongConnectionToOneForm

variable {R H A : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]
  {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}

namespace StrongConnection

/-- Restricting a strong connection to `Comodule.augmentationSubmodule R H` lands in
`unitalOneForms R A`. -/
theorem comp_subtype_mem_unitalOneForms
    (ℓ : StrongConnection R H A hS) (h : Comodule.augmentationSubmodule R H) :
    (ℓ.toLinearMap ∘ₗ (Comodule.augmentationSubmodule R H).subtype) h ∈ unitalOneForms R A := by
  rw [LinearMap.comp_apply, Submodule.subtype_apply, mem_unitalOneForms]
  exact ℓ.mul_apply_eq_zero_of_mem_augmentationSubmodule h.2

/-- Restricting a strong connection `ℓ` to `Comodule.augmentationSubmodule R H` produces a right
`Comodule.augmentationRightAdjoint`-equivariant connection one-form `H⁺ →ₗ[R] unitalOneForms R A`.
-/
noncomputable def toConnectionOneForm (ℓ : StrongConnection R H A hS) :
    ConnectionOneForm R H A where
  toLinearMap :=
    (ℓ.toLinearMap ∘ₗ (Comodule.augmentationSubmodule R H).subtype).codRestrict
      ((unitalOneForms R A).restrictScalars R)
      (comp_subtype_mem_unitalOneForms ℓ)
  verticalMap_apply' h := by
    apply Comodule.injective_includeAugmentationRight
    rw [includeAugmentationRight_verticalMap, Comodule.includeAugmentationRight_tmul]
    exact totalCanonicalMap_strongConnection ℓ h.1
  tensorCoact_coe' h := by
    have hcomp :
        ((unitalOneForms R A).restrictScalars R).subtype ∘ₗ
            ((ℓ.toLinearMap ∘ₗ (Comodule.augmentationSubmodule R H).subtype).codRestrict
              ((unitalOneForms R A).restrictScalars R)
              (comp_subtype_mem_unitalOneForms ℓ)) =
          ℓ.toLinearMap ∘ₗ (Comodule.augmentationSubmodule R H).subtype :=
      LinearMap.ext fun _ ↦ rfl
    rw [hcomp, LinearMap.rTensor_comp_apply, Comodule.rTensor_subtype_augmentationRightAdjointCoact]
    exact ℓ.tensorCoact_apply h.1

/-- Definitional underlying linear map of `StrongConnection.toConnectionOneForm`. -/
theorem toConnectionOneForm_def (ℓ : StrongConnection R H A hS) :
    (toConnectionOneForm ℓ).toLinearMap =
      (ℓ.toLinearMap ∘ₗ (Comodule.augmentationSubmodule R H).subtype).codRestrict
        ((unitalOneForms R A).restrictScalars R)
        (comp_subtype_mem_unitalOneForms ℓ) := by
  rfl

/-- Coercing `StrongConnection.toConnectionOneForm ℓ h` back to `A ⊗[R] A` recovers `ℓ h.1`. -/
@[simp, grind =]
theorem coe_toConnectionOneForm_apply (ℓ : StrongConnection R H A hS)
    (h : Comodule.augmentationSubmodule R H) :
    (toConnectionOneForm ℓ h : A ⊗[R] A) = ℓ h.1 := by
  rfl

end StrongConnection

end StrongConnectionToOneForm

/-! ### Trivial bundle universal exact sequence, strong connections, and connection one-forms -/

section TrivialBundleUniversalExact

variable (R H B₀ : Type*) [CommRing R] [Ring H] [HopfAlgebra R H] [Ring B₀] [Algebra R B₀]

/-- Over any Hopf algebra `H` over a commutative ring `R` and any unital `R`-algebra `B₀` (with
zero flatness or bijective-antipode hypotheses), `verticalMap` on `trivialBundle R H B₀` is
surjective. -/
theorem surjective_verticalMap_trivialBundle :
    let _ := trivialBundle R H B₀
    Function.Surjective (verticalMap R H (B₀ ⊗[R] H)) := by
  let _ := trivialBundle R H B₀
  exact ((isBalancedHopfGalois_iff_universal_exact
    (R := R) (H := H) (A := B₀ ⊗[R] H)).mp isBalancedHopfGalois_trivialBundle).1

/-- Over any Hopf algebra `H` over a commutative ring `R` and any unital `R`-algebra `B₀`, the
kernel of `verticalMap` on `trivialBundle R H B₀` equals `horizontalOneForms R H (B₀ ⊗[R] H)`. -/
theorem ker_verticalMap_trivialBundle_eq_horizontalOneForms :
    (let _ := trivialBundle R H B₀;
      LinearMap.ker (verticalMap R H (B₀ ⊗[R] H))) =
      (let _ := trivialBundle R H B₀;
        horizontalOneForms R H (B₀ ⊗[R] H)) := by
  let _ := trivialBundle R H B₀
  exact ((isBalancedHopfGalois_iff_universal_exact
    (R := R) (H := H) (A := B₀ ⊗[R] H)).mp isBalancedHopfGalois_trivialBundle).2

/-- Over any Hopf algebra `H` over a commutative ring `R` and any unital `R`-algebra `B₀`, the
universal first-order sequence `0 → Ω¹_hor(B₀ ⊗[R] H) → Ω¹_u(B₀ ⊗[R] H) → (B₀ ⊗[R] H) ⊗[R] H⁺ → 0`
is exact at `unitalOneForms R (B₀ ⊗[R] H)`. -/
theorem exact_subtype_verticalMap_trivialBundle :
    let _ := trivialBundle R H B₀
    Function.Exact (horizontalOneForms R H (B₀ ⊗[R] H)).subtype (verticalMap R H (B₀ ⊗[R] H)) := by
  let _ := trivialBundle R H B₀
  exact ((isBalancedHopfGalois_iff_surjective_and_exact_verticalMap
    (R := R) (H := H) (A := B₀ ⊗[R] H)).mp isBalancedHopfGalois_trivialBundle).2

end TrivialBundleUniversalExact

section TrivialBundleStrongConnection

variable (R H B₀ : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring B₀]
  [Algebra R B₀]

/-- When `H` has bijective antipode `hS`, pushing `maurerCartanStrongConnection R H hS` forward
along `Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H` equips `trivialBundle R H B₀` with
its canonical strong connection. -/
noncomputable def trivialStrongConnection
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    let _ := trivialBundle R H B₀
    StrongConnection R H (B₀ ⊗[R] H) hS :=
  let _ := trivialBundle R H B₀
  (maurerCartanStrongConnection R H hS).mapAlgHom
    (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H)
    (coact_includeRight_trivialBundle (R := R) (H := H) (B₀ := B₀))

/-- Definitional characterization of `trivialStrongConnection` via `StrongConnection.mapAlgHom`. -/
theorem trivialStrongConnection_def
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} :
    (let _ := trivialBundle R H B₀; trivialStrongConnection R H B₀ hS) =
      (let _ := trivialBundle R H B₀;
        (maurerCartanStrongConnection R H hS).mapAlgHom
          (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H)
          (coact_includeRight_trivialBundle (R := R) (H := H) (B₀ := B₀))) := by
  rfl

variable {R H B₀} in
/-- Pointwise evaluation of `trivialStrongConnection R H B₀ hS` agrees with
`trivialConnectionMap R H B₀`. -/
@[simp, grind =]
theorem trivialStrongConnection_apply
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} (h : H) :
    (let _ := trivialBundle R H B₀; trivialStrongConnection R H B₀ hS h) =
      trivialConnectionMap R H B₀ h := by
  dsimp only
  let _ := trivialBundle R H B₀
  rw [trivialStrongConnection_def, StrongConnection.mapAlgHom_apply,
    maurerCartanStrongConnection_apply, maurerCartanMap_apply, trivialConnectionMap_apply]

variable {R H B₀} in
/-- The underlying `R`-linear map of `trivialStrongConnection R H B₀ hS` is
`trivialConnectionMap R H B₀`. -/
@[simp]
theorem toLinearMap_trivialStrongConnection
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} :
    (let _ := trivialBundle R H B₀; (trivialStrongConnection R H B₀ hS).toLinearMap) =
      trivialConnectionMap R H B₀ := by
  dsimp only
  let _ := trivialBundle R H B₀
  exact LinearMap.ext fun h ↦ trivialStrongConnection_apply (hS := hS) h

/-- When `H` has bijective antipode `hS`, `trivialConnectionMap R H B₀` satisfies
`IsStrongConnection` on `trivialBundle R H B₀`. -/
theorem isStrongConnection_trivialConnectionMap
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    let _ := trivialBundle R H B₀
    IsStrongConnection R H (B₀ ⊗[R] H) hS (trivialConnectionMap R H B₀) := by
  dsimp only
  let _ := trivialBundle R H B₀
  rw [← toLinearMap_trivialStrongConnection (R := R) (H := H) (B₀ := B₀) (hS := hS)]
  exact (trivialStrongConnection R H B₀ hS).isStrongConnection

end TrivialBundleStrongConnection

section TrivialBundleConnectionOneForm

variable (R H B₀ : Type*) [CommRing R] [Ring H] [HopfAlgebra R H] [Ring B₀] [Algebra R B₀]

/-- The canonical connection one-form on `trivialBundle R H B₀` over a Hopf algebra `H` with
bijective antipode `hS`, obtained by restricting `trivialStrongConnection R H B₀ hS` to
`Comodule.augmentationSubmodule R H`. -/
noncomputable def trivialConnectionOneForm
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    let _ := trivialBundle R H B₀
    ConnectionOneForm R H (B₀ ⊗[R] H) :=
  let _ := trivialBundle R H B₀
  StrongConnection.toConnectionOneForm (trivialStrongConnection R H B₀ hS)

/-- Definitional characterization of `trivialConnectionOneForm`. -/
theorem trivialConnectionOneForm_def
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} :
    (let _ := trivialBundle R H B₀; trivialConnectionOneForm R H B₀ hS) =
      (let _ := trivialBundle R H B₀;
        StrongConnection.toConnectionOneForm (trivialStrongConnection R H B₀ hS)) := by
  rfl

variable {R H B₀} in
/-- Coercing `trivialConnectionOneForm R H B₀ hS h` to `(B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)` recovers
`trivialConnectionMap R H B₀ h.1`. -/
@[simp, grind =]
theorem coe_trivialConnectionOneForm_apply
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    (h : Comodule.augmentationSubmodule R H) :
    (let _ := trivialBundle R H B₀;
      (trivialConnectionOneForm R H B₀ hS h : (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H))) =
      trivialConnectionMap R H B₀ h.1 := by
  dsimp only
  let _ := trivialBundle R H B₀
  rw [trivialConnectionOneForm_def, StrongConnection.coe_toConnectionOneForm_apply]
  exact trivialStrongConnection_apply (hS := hS) h.1

end TrivialBundleConnectionOneForm

/-! ### Group-algebra quantum principal bundles vs. non-principal trivial coactions -/

section GroupAlgebraMaurerCartan

variable {R G : Type*} [CommSemiring R] [Group G]

/-- On the group Hopf algebra `MonoidAlgebra R G`, the Maurer–Cartan map sends a scaled basis
element `single g r` to `r • (single g⁻¹ 1 ⊗ₜ[R] single g 1)`. -/
@[scoped simp, scoped grind =]
theorem maurerCartanMap_monoidAlgebra_single (g : G) (r : R) :
    maurerCartanMap R (MonoidAlgebra R G) (MonoidAlgebra.single g r) =
      r • (MonoidAlgebra.single g⁻¹ (1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) := by
  have h1 : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, maurerCartanMap_apply, MonoidAlgebra.comul_single]
  simp

/-- Specialization of `maurerCartanMap_monoidAlgebra_single` at `r = 1`. -/
theorem maurerCartanMap_monoidAlgebra_single_one (g : G) :
    maurerCartanMap R (MonoidAlgebra R G) (MonoidAlgebra.single g (1 : R)) =
      MonoidAlgebra.single g⁻¹ (1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R) := by
  rw [maurerCartanMap_monoidAlgebra_single, one_smul]

variable (R G) in
/-- The Maurer–Cartan strong connection on the regular group Hopf bundle `MonoidAlgebra R G`,
whose antipode is involutive and therefore bijective for every group `G`. -/
noncomputable def monoidAlgebraStrongConnection :
    StrongConnection R (MonoidAlgebra R G) (MonoidAlgebra R G)
      (bijective_antipode_monoidAlgebra (R := R) (G := G)) :=
  maurerCartanStrongConnection R (MonoidAlgebra R G)
    (bijective_antipode_monoidAlgebra (R := R) (G := G))

/-- Definitional unfolding of `monoidAlgebraStrongConnection`. -/
theorem monoidAlgebraStrongConnection_def :
    monoidAlgebraStrongConnection R G =
      maurerCartanStrongConnection R (MonoidAlgebra R G)
        (bijective_antipode_monoidAlgebra (R := R) (G := G)) := by
  rfl

/-- Pointwise evaluation of `monoidAlgebraStrongConnection R G` agrees with
`maurerCartanMap R (MonoidAlgebra R G)`. -/
@[simp, grind =]
theorem monoidAlgebraStrongConnection_apply (x : MonoidAlgebra R G) :
    monoidAlgebraStrongConnection R G x = maurerCartanMap R (MonoidAlgebra R G) x := by
  rw [monoidAlgebraStrongConnection_def, maurerCartanStrongConnection_apply]

end GroupAlgebraMaurerCartan

section TrivialBundleGroupAlgebraStrongConnection

variable (R G B₀ : Type*) [CommSemiring R] [Group G] [Semiring B₀] [Algebra R B₀]

/-- Canonical strong connection on the trivial group-algebra bundle `B₀ ⊗[R] MonoidAlgebra R G`
over any unital `R`-algebra `B₀`. -/
noncomputable def trivialBundleMonoidAlgebraStrongConnection :
    let _ := trivialBundle R (MonoidAlgebra R G) B₀
    StrongConnection R (MonoidAlgebra R G) (B₀ ⊗[R] MonoidAlgebra R G)
      (bijective_antipode_monoidAlgebra (R := R) (G := G)) :=
  trivialStrongConnection R (MonoidAlgebra R G) B₀
    (bijective_antipode_monoidAlgebra (R := R) (G := G))

variable {R G B₀} in
/-- Definitional unfolding of `trivialBundleMonoidAlgebraStrongConnection`. -/
theorem trivialBundleMonoidAlgebraStrongConnection_def :
    (let _ := trivialBundle R (MonoidAlgebra R G) B₀;
      trivialBundleMonoidAlgebraStrongConnection R G B₀) =
      (let _ := trivialBundle R (MonoidAlgebra R G) B₀;
        trivialStrongConnection R (MonoidAlgebra R G) B₀
          (bijective_antipode_monoidAlgebra (R := R) (G := G))) := by
  rfl

variable {R G B₀} in
/-- Pointwise evaluation of `trivialBundleMonoidAlgebraStrongConnection R G B₀` agrees with
`trivialConnectionMap R (MonoidAlgebra R G) B₀`. -/
@[simp, grind =]
theorem trivialBundleMonoidAlgebraStrongConnection_apply (x : MonoidAlgebra R G) :
    (let _ := trivialBundle R (MonoidAlgebra R G) B₀;
      trivialBundleMonoidAlgebraStrongConnection R G B₀ x) =
      trivialConnectionMap R (MonoidAlgebra R G) B₀ x :=
  trivialStrongConnection_apply x

end TrivialBundleGroupAlgebraStrongConnection

section GroupAlgebraConnectionOneForms

variable {R G : Type*} [CommRing R] [Group G]

variable (R G) in
/-- Canonical connection one-form on the regular group Hopf bundle `MonoidAlgebra R G` over a
commutative ring `R`. -/
noncomputable def monoidAlgebraConnectionOneForm :
    ConnectionOneForm R (MonoidAlgebra R G) (MonoidAlgebra R G) :=
  StrongConnection.toConnectionOneForm (monoidAlgebraStrongConnection R G)

/-- Definitional unfolding of `monoidAlgebraConnectionOneForm`. -/
theorem monoidAlgebraConnectionOneForm_def :
    monoidAlgebraConnectionOneForm R G =
      StrongConnection.toConnectionOneForm (monoidAlgebraStrongConnection R G) := by
  rfl

/-- Coercing `monoidAlgebraConnectionOneForm R G h` to `MonoidAlgebra R G ⊗[R] MonoidAlgebra R G`
recovers `maurerCartanMap R (MonoidAlgebra R G) h.1`. -/
@[simp, grind =]
theorem coe_monoidAlgebraConnectionOneForm_apply
    (h : Comodule.augmentationSubmodule R (MonoidAlgebra R G)) :
    (monoidAlgebraConnectionOneForm R G h : MonoidAlgebra R G ⊗[R] MonoidAlgebra R G) =
      maurerCartanMap R (MonoidAlgebra R G) h.1 := by
  rw [monoidAlgebraConnectionOneForm_def, StrongConnection.coe_toConnectionOneForm_apply,
    monoidAlgebraStrongConnection_apply]

end GroupAlgebraConnectionOneForms

section GroupAlgebraConnectionOneFormsNontrivial

variable {R G : Type*} [CommRing R] [Nontrivial R] [Group G]

/-- Over a nontrivial commutative ring `R` and any group `G`, `monoidAlgebraConnectionOneForm R G`
is nonzero on the augmentation generator `single g 1 - 1` for every non-identity `g ≠ 1`. -/
theorem monoidAlgebraConnectionOneForm_single_sub_one_ne_zero {g : G} (hg : g ≠ 1) :
    monoidAlgebraConnectionOneForm R G
      ⟨MonoidAlgebra.single g (1 : R) - 1, single_sub_one_mem_augmentationSubmodule g⟩ ≠ 0 := by
  intro hzero
  have hv := congrArg (verticalMap R (MonoidAlgebra R G) (MonoidAlgebra R G)) hzero
  rw [ConnectionOneForm.verticalMap_apply, map_zero] at hv
  have hi := congrArg
    (Comodule.includeAugmentationRight (R := R) (H := MonoidAlgebra R G) (A := MonoidAlgebra R G))
    hv
  rw [Comodule.includeAugmentationRight_tmul, map_zero] at hi
  have hm := congrArg (LinearMap.mul' R (MonoidAlgebra R G)) hi
  rw [LinearMap.mul'_apply, one_mul, map_zero] at hm
  exact single_sub_one_ne_zero_of_ne_one hg hm

end GroupAlgebraConnectionOneFormsNontrivial

section TrivialBundleGroupAlgebraConnectionOneForm

variable (R G B₀ : Type*) [CommRing R] [Group G] [Ring B₀] [Algebra R B₀]

/-- Canonical connection one-form on the trivial group-algebra bundle `B₀ ⊗[R] MonoidAlgebra R G`
over any unital `R`-algebra `B₀` over a commutative ring `R`. -/
noncomputable def trivialBundleMonoidAlgebraConnectionOneForm :
    let _ := trivialBundle R (MonoidAlgebra R G) B₀
    ConnectionOneForm R (MonoidAlgebra R G) (B₀ ⊗[R] MonoidAlgebra R G) :=
  trivialConnectionOneForm R (MonoidAlgebra R G) B₀
    (bijective_antipode_monoidAlgebra (R := R) (G := G))

variable {R G B₀} in
/-- Definitional unfolding of `trivialBundleMonoidAlgebraConnectionOneForm`. -/
theorem trivialBundleMonoidAlgebraConnectionOneForm_def :
    (let _ := trivialBundle R (MonoidAlgebra R G) B₀;
      trivialBundleMonoidAlgebraConnectionOneForm R G B₀) =
      (let _ := trivialBundle R (MonoidAlgebra R G) B₀;
        trivialConnectionOneForm R (MonoidAlgebra R G) B₀
          (bijective_antipode_monoidAlgebra (R := R) (G := G))) := by
  rfl

variable {R G B₀} in
/-- Coercing `trivialBundleMonoidAlgebraConnectionOneForm R G B₀ h` to
`(B₀ ⊗[R] MonoidAlgebra R G) ⊗[R] (B₀ ⊗[R] MonoidAlgebra R G)` recovers
`trivialConnectionMap R (MonoidAlgebra R G) B₀ h.1`. -/
@[simp, grind =]
theorem coe_trivialBundleMonoidAlgebraConnectionOneForm_apply
    (h : Comodule.augmentationSubmodule R (MonoidAlgebra R G)) :
    (let _ := trivialBundle R (MonoidAlgebra R G) B₀;
      (trivialBundleMonoidAlgebraConnectionOneForm R G B₀ h :
        (B₀ ⊗[R] MonoidAlgebra R G) ⊗[R] (B₀ ⊗[R] MonoidAlgebra R G))) =
      trivialConnectionMap R (MonoidAlgebra R G) B₀ h.1 :=
  coe_trivialConnectionOneForm_apply h

end TrivialBundleGroupAlgebraConnectionOneForm

section NonPrincipalGroupAlgebraWitnesses

variable {R G : Type*} [CommRing R] [Nontrivial R] [Group G] [Nontrivial G]

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, equipping `R` with the
trivial right `MonoidAlgebra R G`-coaction fails surjectivity of `verticalMap`. -/
theorem not_surjective_verticalMap_trivial_monoidAlgebra :
    let _ := ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
    ¬ Function.Surjective (verticalMap R (MonoidAlgebra R G) R) := by
  dsimp only
  let _ := ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
  rw [surjective_verticalMap_iff_hasSurjectiveCanonicalMap]
  exact not_hasSurjectiveCanonicalMap_trivial_monoidAlgebra (R := R) (G := G)

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, `R` equipped with the
trivial right `MonoidAlgebra R G`-coaction admits no strong connection. -/
theorem isEmpty_strongConnection_trivial_monoidAlgebra :
    let _ := ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
    IsEmpty
      (StrongConnection R (MonoidAlgebra R G) R
        (bijective_antipode_monoidAlgebra (R := R) (G := G))) := by
  dsimp only
  let _ := ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
  exact ⟨fun ℓ ↦ not_hasSurjectiveCanonicalMap_trivial_monoidAlgebra (R := R) (G := G)
    ℓ.hasSurjectiveCanonicalMap⟩

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, `R` equipped with the
trivial right `MonoidAlgebra R G`-coaction admits no connection one-form. -/
theorem isEmpty_connectionOneForm_trivial_monoidAlgebra :
    let _ := ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
    IsEmpty (ConnectionOneForm R (MonoidAlgebra R G) R) := by
  dsimp only
  let _ := ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
  exact ⟨fun ω ↦ not_surjective_verticalMap_trivial_monoidAlgebra (R := R) (G := G)
    ω.surjective_verticalMap⟩

end NonPrincipalGroupAlgebraWitnesses

end PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles
