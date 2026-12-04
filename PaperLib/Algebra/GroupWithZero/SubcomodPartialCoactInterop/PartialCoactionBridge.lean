module

public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import PaperLib.Algebra.HopfAlgebra.PartialAction.Duality

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-!
# Interoperability Bridge: Subcomodule Pullbacks, Partial Coactions, Duality, and Group-With-Zero

This module connects `TauCeti.Subcomodule.comap` and `TauCeti.Comodule.Hom` with partial,
symmetric partial, and global right coactions of a bialgebra (`Bialgebra.IsPartialCoaction`,
`Bialgebra.IsSymmetricPartialCoaction`, `Bialgebra.IsGlobalCoaction`) and finite projective
action–coaction duality (`Bialgebra.partialActionOfCoaction`). All results are proved under
standard Lean axioms.

## Main declarations

1. **Global coactions as symmetric partial coactions & equivariant morphisms**:
   - `globalCoaction_isSymmetricPartialCoaction`, `globalCoaction_iff_partialCoaction_unital`:
     bridging global and symmetric partial coactions and unitality.
   - `IsCoactionEquivariant`, `comoduleHomOfEquivariant`: algebra homomorphisms equivariant with
     respect to candidate right coactions and their lift to `TauCeti.Comodule.Hom`.
2. **`TauCeti.Subcomodule.comap` Galois adjunction & Noetherian finiteness**:
   - `subcomodule_comap_galoisAdjunction_simp`, `subcomodule_comap_finite_of_noetherian`.
3. **Coaction-stable subalgebras & pullback stability**:
   - `IsCoactionStableSubalgebra`, `isCoactionStableSubalgebra_comap`: flatness-based pullback
     stability along equivariant algebra homomorphisms via `Module.Flat.rTensor_exact`.
   - `restrictPartialCoact`, `isPartialCoaction_restrict`, `isSymmetricPartialCoaction_restrict`,
     `isGlobalCoaction_restrict`, `isPartialCoaction_restrict_comap`,
     `isSymmetricPartialCoaction_restrict_comap`, `isGlobalCoaction_restrict_comap`,
     `isPartialAction_dual_restrict_comap`: restriction of partial/global coactions to stable
     subalgebras and pulled-back subalgebras, plus finite projective dual partial actions.
4. **Central group-like idempotent projections & pointed group-with-zero homomorphisms**:
   - `IsCentralGroupLikeIdempotent`, `zeroGroupLikeIdemp`, `groupLikeIdempProj`,
     `projectPartialCoact`, `isPartialCoaction_projectPartialCoact`,
     `isSymmetricPartialCoaction_projectPartialCoact`, `isGlobalCoaction_projectPartialCoact_iff`.
   - `groupWithZeroTwoElemHom`, `groupWithZeroTwoElemBialgHom`: canonical two-element
     group-with-zero projection and monoid-algebra bialgebra pushforward.
5. **Non-degenerate witnesses**:
   - `groupLikeTwoElem_partialCoact_witness`: over `ℚ` and `WithZero Unit`, explicit separation of
     symmetric partial coactions from global coactions and non-partial zero maps, finite dual
     partial action transfer, and nontrivial `Subalgebra.comap` restriction.

## Main sections

- Section 1 (global/partial coactions, equivariant lifts, comap adjunction):
  `\label{thm:spcb-global-comap}`.
- Section 2 (stable subalgebras, pullback restriction, dual transfer):
  `\label{thm:spcb-restrict-comap}`.
- Section 3 (central group-like idempotents, group-with-zero projection, witness):
  `\label{thm:spcb-idemp-witness}`.
-/

public section

open scoped Coalgebra TensorProduct

namespace Algebra.SubcomodBicrossedInterop

universe u v w x

section GlobalCoactions

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]

/-- Every global right coaction is a symmetric partial right coaction. -/
theorem globalCoaction_isSymmetricPartialCoaction {ρ : A →ₗ[k] A ⊗[k] H}
    (hρ : Bialgebra.IsGlobalCoaction ρ) :
    Bialgebra.IsSymmetricPartialCoaction ρ :=
  hρ.isSymmetricPartialCoaction

/-- A $k$-linear map is a global right coaction if and only if it is a partial right coaction
satisfying $\rho(1) = 1$. -/
theorem globalCoaction_iff_partialCoaction_unital (ρ : A →ₗ[k] A ⊗[k] H) :
    Bialgebra.IsGlobalCoaction ρ ↔ Bialgebra.IsPartialCoaction ρ ∧ ρ 1 = 1 :=
  Bialgebra.isGlobalCoaction_iff_isPartialCoaction_and_coact_one ρ

/-- A $k$-linear map is a global right coaction if and only if it is a symmetric partial right
coaction satisfying $\rho(1) = 1$. -/
theorem globalCoaction_iff_symmetricPartialCoaction_unital (ρ : A →ₗ[k] A ⊗[k] H) :
    Bialgebra.IsGlobalCoaction ρ ↔ Bialgebra.IsSymmetricPartialCoaction ρ ∧ ρ 1 = 1 :=
  ⟨fun h ↦ ⟨h.isSymmetricPartialCoaction, h.coact_one⟩,
    fun ⟨h, h1⟩ ↦ (Bialgebra.isGlobalCoaction_iff_isPartialCoaction_and_coact_one ρ).mpr
      ⟨h.toIsPartialCoaction, h1⟩⟩

end GlobalCoactions

section EquivariantMorphisms

section LinearEquiv

variable {k H A₁ A₂ : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
  [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂]

/-- An algebra homomorphism $f : A_1 \to_k A_2$ is **coaction-equivariant** between
$\rho_1 : A_1 \to_k A_1 \otimes_k H$ and $\rho_2 : A_2 \to_k A_2 \otimes_k H$ if
$(f \otimes \mathrm{id}_H) \circ \rho_1 = \rho_2 \circ f$. -/
def IsCoactionEquivariant
    (ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H) (ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H) (f : A₁ →ₐ[k] A₂) : Prop :=
  f.toLinearMap.rTensor H ∘ₗ ρ₁ = ρ₂ ∘ₗ f.toLinearMap

/-- Definitional unfolding of `IsCoactionEquivariant`. -/
theorem isCoactionEquivariant_def
    (ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H) (ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H) (f : A₁ →ₐ[k] A₂) :
    IsCoactionEquivariant ρ₁ ρ₂ f = (f.toLinearMap.rTensor H ∘ₗ ρ₁ = ρ₂ ∘ₗ f.toLinearMap) :=
  (rfl)

/-- Equivariance characterization of `IsCoactionEquivariant`. -/
@[grind =]
theorem isCoactionEquivariant_iff
    (ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H) (ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H) (f : A₁ →ₐ[k] A₂) :
    IsCoactionEquivariant ρ₁ ρ₂ f ↔ f.toLinearMap.rTensor H ∘ₗ ρ₁ = ρ₂ ∘ₗ f.toLinearMap :=
  Iff.rfl

/-- Pointwise equivariance identity for `IsCoactionEquivariant`. -/
theorem isCoactionEquivariant_apply
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H} {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) (a : A₁) :
    f.toLinearMap.rTensor H (ρ₁ a) = ρ₂ (f a) :=
  LinearMap.congr_fun hf a

/-- Tensor-map characterization of `IsCoactionEquivariant`. -/
theorem isCoactionEquivariant_iff_tensorProductMap
    (ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H) (ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H) (f : A₁ →ₐ[k] A₂) :
    IsCoactionEquivariant ρ₁ ρ₂ f ↔
      _root_.TensorProduct.map f.toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ ρ₁ =
        ρ₂ ∘ₗ f.toLinearMap := by
  rw [isCoactionEquivariant_iff, ← LinearMap.rTensor_def]

end LinearEquiv

/-- The identity algebra homomorphism is equivariant for any candidate coaction. -/
@[simp]
theorem isCoactionEquivariant_id {k H A : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
    [Semiring A] [Algebra k A] (ρ : A →ₗ[k] A ⊗[k] H) :
    IsCoactionEquivariant ρ ρ (AlgHom.id k A) := by
  rw [isCoactionEquivariant_iff, AlgHom.toLinearMap_id, LinearMap.rTensor_id,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Composition of coaction-equivariant algebra homomorphisms is equivariant. -/
theorem IsCoactionEquivariant.comp {k H A₁ A₂ A₃ : Type*} [CommSemiring k]
    [AddCommMonoid H] [Module k H]
    [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂] [Semiring A₃] [Algebra k A₃]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H} {ρ₃ : A₃ →ₗ[k] A₃ ⊗[k] H}
    {g : A₂ →ₐ[k] A₃} {f : A₁ →ₐ[k] A₂}
    (hg : IsCoactionEquivariant ρ₂ ρ₃ g) (hf : IsCoactionEquivariant ρ₁ ρ₂ f) :
    IsCoactionEquivariant ρ₁ ρ₃ (g.comp f) := by
  have hcomp : (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl
  rw [isCoactionEquivariant_iff] at hg hf ⊢
  rw [hcomp, LinearMap.rTensor_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg,
    LinearMap.comp_assoc]

/-- Every algebra homomorphism is equivariant with respect to trivial coactions. -/
theorem isCoactionEquivariant_trivialCoaction {k H A₁ A₂ : Type*} [CommSemiring k]
    [Semiring H] [Bialgebra k H] [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂]
    (f : A₁ →ₐ[k] A₂) :
    IsCoactionEquivariant (Bialgebra.trivialCoaction k H A₁)
      (Bialgebra.trivialCoaction k H A₂) f := by
  rw [isCoactionEquivariant_iff]
  ext a
  simp

section ComoduleLift

variable {k H A₁ A₂ : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂]

/-- Lift an equivariant algebra homomorphism between global coactions to a `TauCeti.Comodule.Hom`
between the induced `TauCeti.Comodule` structures. -/
noncomputable def comoduleHomOfEquivariant
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsGlobalCoaction ρ₁) (hρ₂ : Bialgebra.IsGlobalCoaction ρ₂)
    {f : A₁ →ₐ[k] A₂} (hf : IsCoactionEquivariant ρ₁ ρ₂ f) :
    @TauCeti.Comodule.Hom k H A₁ A₂ _ _ _ _ _ _ hρ₁.toComodule _ _ hρ₂.toComodule :=
  let inst₁ : TauCeti.Comodule k H A₁ := hρ₁.toComodule
  let inst₂ : TauCeti.Comodule k H A₂ := hρ₂.toComodule
  { toLinearMap := f.toLinearMap
    map_coact := by
      rw [hρ₁.toComodule_coact, hρ₂.toComodule_coact, ← LinearMap.rTensor_def]
      exact hf }

/-- The underlying linear map of `comoduleHomOfEquivariant` is `f.toLinearMap`. -/
@[simp]
theorem comoduleHomOfEquivariant_toLinearMap
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsGlobalCoaction ρ₁) (hρ₂ : Bialgebra.IsGlobalCoaction ρ₂)
    {f : A₁ →ₐ[k] A₂} (hf : IsCoactionEquivariant ρ₁ ρ₂ f) :
    @TauCeti.Comodule.Hom.toLinearMap k H A₁ A₂ _ _ _ _ _ _
      hρ₁.toComodule _ _ hρ₂.toComodule
      (comoduleHomOfEquivariant hρ₁ hρ₂ hf) = f.toLinearMap :=
  (rfl)

/-- Evaluating `comoduleHomOfEquivariant` agrees with `f`. -/
@[simp]
theorem comoduleHomOfEquivariant_apply
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsGlobalCoaction ρ₁) (hρ₂ : Bialgebra.IsGlobalCoaction ρ₂)
    {f : A₁ →ₐ[k] A₂} (hf : IsCoactionEquivariant ρ₁ ρ₂ f) (a : A₁) :
    comoduleHomOfEquivariant hρ₁ hρ₂ hf a = f a :=
  (rfl)

/-- Any algebra homomorphism that commutes with `ComoduleAlgebra` coactions is
coaction-equivariant. -/
theorem isCoactionEquivariant_of_comoduleAlgebraHom
    [TauCeti.ComoduleAlgebra k H A₁] [TauCeti.ComoduleAlgebra k H A₂] (f : A₁ →ₐ[k] A₂)
    (hmap : _root_.TensorProduct.map f.toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
      TauCeti.Comodule.coact (R := k) (C := H) (M := A₁) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := A₂) ∘ₗ f.toLinearMap) :
    IsCoactionEquivariant
      (TauCeti.Comodule.coact (R := k) (C := H) (M := A₁))
      (TauCeti.Comodule.coact (R := k) (C := H) (M := A₂)) f := by
  rw [isCoactionEquivariant_iff_tensorProductMap]
  exact hmap

end ComoduleLift

/-- Lifting the identity algebra homomorphism produces the identity comodule morphism. -/
theorem comoduleHomOfEquivariant_id {k H A : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] [Semiring A] [Algebra k A]
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    comoduleHomOfEquivariant hρ hρ (isCoactionEquivariant_id ρ) =
      @TauCeti.Comodule.Hom.id k H A _ _ _ _ _ _ hρ.toComodule := by
  let inst : TauCeti.Comodule k H A := hρ.toComodule
  ext a
  rfl

/-- Lifting a composition of equivariant algebra homomorphisms equals the composition of the
lifted comodule morphisms. -/
theorem comoduleHomOfEquivariant_comp {k H A₁ A₂ A₃ : Type*} [CommSemiring k]
    [Semiring H] [Bialgebra k H]
    [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂] [Semiring A₃] [Algebra k A₃]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H} {ρ₃ : A₃ →ₗ[k] A₃ ⊗[k] H}
    (hρ₁ : Bialgebra.IsGlobalCoaction ρ₁) (hρ₂ : Bialgebra.IsGlobalCoaction ρ₂)
    (hρ₃ : Bialgebra.IsGlobalCoaction ρ₃)
    {g : A₂ →ₐ[k] A₃} {f : A₁ →ₐ[k] A₂}
    (hg : IsCoactionEquivariant ρ₂ ρ₃ g) (hf : IsCoactionEquivariant ρ₁ ρ₂ f) :
    comoduleHomOfEquivariant hρ₁ hρ₃ (hg.comp hf) =
      @TauCeti.Comodule.Hom.comp k H A₁ A₂ _ _ _ _ _ _ hρ₁.toComodule _ _ hρ₂.toComodule
        A₃ _ _ hρ₃.toComodule
        (comoduleHomOfEquivariant hρ₂ hρ₃ hg) (comoduleHomOfEquivariant hρ₁ hρ₂ hf) := by
  let inst₁ : TauCeti.Comodule k H A₁ := hρ₁.toComodule
  let inst₂ : TauCeti.Comodule k H A₂ := hρ₂.toComodule
  let inst₃ : TauCeti.Comodule k H A₃ := hρ₃.toComodule
  ext a
  rfl

end EquivariantMorphisms

section SubcomoduleComapBridge

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]
variable [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]

/-- The Galois adjunction $A.\mathrm{map}\, f \le B \iff A \le B.\mathrm{comap}\, f$ for
subcomodules over a flat coalgebra. -/
@[scoped simp]
theorem subcomodule_comap_galoisAdjunction_simp
    (A : TauCeti.Subcomodule R C M) (B : TauCeti.Subcomodule R C N)
    (f : TauCeti.Comodule.Hom R C M N) :
    A.map f ≤ B ↔ A ≤ B.comap f :=
  TauCeti.Subcomodule.map_le_iff_le_comap

/-- The inverse image of a subcomodule into a Noetherian module is finitely generated over `R`. -/
theorem subcomodule_comap_finite_of_noetherian
    (B : TauCeti.Subcomodule R C N) (f : TauCeti.Comodule.Hom R C M N) [IsNoetherian R M] :
    Module.Finite R (B.comap f).toSubmodule :=
  TauCeti.Subcomodule.comap_finite B f

end SubcomoduleComapBridge

section StableSubalgebraRestriction

section StableDefs

variable {k H A : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
  [Semiring A] [Algebra k A]

/-- A $k$-subalgebra $S \subseteq A$ is **coaction-stable** under $\rho : A \to_k A \otimes_k H$
if $\rho(S) \subseteq \mathrm{im}(S \hookrightarrow A \otimes \mathrm{id}_H)$. -/
def IsCoactionStableSubalgebra (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) : Prop :=
  ∀ ⦃a : A⦄, a ∈ S → ρ a ∈ LinearMap.range (S.toSubmodule.subtype.rTensor H)

/-- Definitional unfolding of `IsCoactionStableSubalgebra`. -/
theorem isCoactionStableSubalgebra_def (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) :
    IsCoactionStableSubalgebra ρ S =
      (∀ ⦃a : A⦄, a ∈ S → ρ a ∈ LinearMap.range (S.toSubmodule.subtype.rTensor H)) :=
  (rfl)

/-- Characterization of `IsCoactionStableSubalgebra`. -/
@[grind =]
theorem isCoactionStableSubalgebra_iff (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) :
    IsCoactionStableSubalgebra ρ S ↔
      ∀ ⦃a : A⦄, a ∈ S → ρ a ∈ LinearMap.range (S.toSubmodule.subtype.rTensor H) :=
  Iff.rfl

/-- The full subalgebra `⊤` is stable under every candidate right coaction. -/
@[simp]
theorem isCoactionStableSubalgebra_top (ρ : A →ₗ[k] A ⊗[k] H) :
    IsCoactionStableSubalgebra ρ (⊤ : Subalgebra k A) := by
  intro a _
  suffices h : LinearMap.range ((⊤ : Subalgebra k A).toSubmodule.subtype.rTensor H) = ⊤ by
    rw [h]
    trivial
  rw [LinearMap.range_eq_top]
  intro z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b h => exact ⟨⟨b, trivial⟩ ⊗ₜ[k] h, rfl⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩

end StableDefs

/-- The minimal subalgebra `⊥` is stable under every global right coaction. -/
theorem isCoactionStableSubalgebra_bot_of_global {k H A : Type*} [CommSemiring k]
    [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    IsCoactionStableSubalgebra ρ (⊥ : Subalgebra k A) := by
  intro a ha
  rw [Algebra.mem_bot] at ha
  obtain ⟨r, rfl⟩ := ha
  refine ⟨⟨algebraMap k A r, Subalgebra.algebraMap_mem ⊥ r⟩ ⊗ₜ[k] (1 : H), ?_⟩
  rw [LinearMap.rTensor_tmul]
  change (algebraMap k A r) ⊗ₜ[k] (1 : H) = ρ (algebraMap k A r)
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ.coact_one, Algebra.TensorProduct.one_def,
    _root_.TensorProduct.smul_tmul']

/-- If $H$ is flat over the commutative ring $k$ and $f : A_1 \to_k A_2$ is coaction-equivariant
from $\rho_1$ to $\rho_2$, then the preimage $S.\mathrm{comap}\, f$ of any $\rho_2$-stable
subalgebra $S \subseteq A_2$ is $\rho_1$-stable. -/
theorem isCoactionStableSubalgebra_comap {k H A₁ A₂ : Type*} [CommRing k]
    [AddCommMonoid H] [Module k H] [Module.Flat k H]
    [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H} {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    IsCoactionStableSubalgebra ρ₁ (S.comap f) := by
  intro a ha
  let instH : AddCommGroup H := Module.addCommMonoidToAddCommGroup k (M := H)
  let instA₁ : AddCommGroup A₁ := Module.addCommMonoidToAddCommGroup k (M := A₁)
  let instA₂ : AddCommGroup A₂ := Module.addCommMonoidToAddCommGroup k (M := A₂)
  have hexact := Module.Flat.rTensor_exact H
    (LinearMap.exact_subtype_ker_map (S.toSubmodule.mkQ.comp f.toLinearMap))
  have hker : LinearMap.ker (S.toSubmodule.mkQ.comp f.toLinearMap) =
      S.toSubmodule.comap f.toLinearMap := by
    ext x
    simp [LinearMap.mem_ker]
  change ρ₁ a ∈ LinearMap.range ((S.toSubmodule.comap f.toLinearMap).subtype.rTensor H)
  rw [← hker, ← hexact.linearMap_ker_eq, LinearMap.mem_ker, LinearMap.rTensor_comp_apply,
    isCoactionEquivariant_apply hf a]
  rcases hS ha with ⟨t, ht⟩
  have ht' : LinearMap.rTensor H S.toSubmodule.subtype t = ρ₂ (f a) := ht
  rw [← ht']
  change LinearMap.rTensor H S.toSubmodule.mkQ
    (LinearMap.rTensor H S.toSubmodule.subtype t) = 0
  rw [← LinearMap.mem_ker, rTensor_mkQ]
  exact LinearMap.mem_range_self (LinearMap.rTensor H S.toSubmodule.subtype) t

section SubcomoduleConversion

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

/-- Convert a stable subalgebra under a global right coaction into a `TauCeti.Subcomodule` of the
induced `TauCeti.Comodule`. -/
noncomputable def subcomoduleOfStableSubalgebra
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsGlobalCoaction ρ)
    (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S) :
    @TauCeti.Subcomodule k H A _ _ _ _ _ _ hρ.toComodule :=
  let inst : TauCeti.Comodule k H A := hρ.toComodule
  TauCeti.Subcomodule.ofSubmodule S.toSubmodule fun a ha ↦ by
    rw [← LinearMap.rTensor_def, hρ.toComodule_coact]
    exact hS ha

/-- The underlying submodule of `subcomoduleOfStableSubalgebra` is `S.toSubmodule`. -/
@[simp]
theorem subcomoduleOfStableSubalgebra_toSubmodule
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsGlobalCoaction ρ)
    (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S) :
    @TauCeti.Subcomodule.toSubmodule k H A _ _ _ _ _ _ hρ.toComodule
      (subcomoduleOfStableSubalgebra hρ S hS) = S.toSubmodule :=
  (rfl)

end SubcomoduleConversion

section RestrictAPI

variable {k H A : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H] [Module.Flat k H]
  [Semiring A] [Algebra k A]

/-- Pull back a candidate right coaction $\rho : A \to_k A \otimes_k H$ to a $\rho$-stable
subalgebra $S \subseteq A$ along the flat injection $S.\mathrm{toSubmodule}.\mathrm{subtype}
\otimes \mathrm{id}_H$ via `LinearMap.codRestrictOfInjective`. -/
noncomputable def restrictPartialCoact
    (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S) :
    S →ₗ[k] S ⊗[k] H :=
  LinearMap.codRestrictOfInjective
    (ρ ∘ₗ S.toSubmodule.subtype)
    (S.toSubmodule.subtype.rTensor H)
    (Module.Flat.rTensor_preserves_injective_linearMap S.toSubmodule.subtype Subtype.val_injective)
    (fun x ↦ hS x.2)

/-- Definitional characterization of `restrictPartialCoact`. -/
theorem restrictPartialCoact_def
    (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S) :
    restrictPartialCoact ρ S hS =
      LinearMap.codRestrictOfInjective
        (ρ ∘ₗ S.toSubmodule.subtype)
        (S.toSubmodule.subtype.rTensor H)
        (Module.Flat.rTensor_preserves_injective_linearMap
          S.toSubmodule.subtype Subtype.val_injective)
        (fun x ↦ (isCoactionStableSubalgebra_iff ρ S).mp hS x.2) :=
  (rfl)

/-- Pointwise compatibility of `restrictPartialCoact` with `S.toSubmodule.subtype.rTensor H`. -/
theorem subtype_rTensor_restrictPartialCoact
    (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S)
    (x : S) :
    S.toSubmodule.subtype.rTensor H (restrictPartialCoact ρ S hS x) = ρ (x : A) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- Composition identity for `restrictPartialCoact` and `S.toSubmodule.subtype.rTensor H`. -/
theorem subtype_rTensor_comp_restrictPartialCoact
    (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S) :
    S.toSubmodule.subtype.rTensor H ∘ₗ restrictPartialCoact ρ S hS =
      ρ ∘ₗ S.toSubmodule.subtype :=
  LinearMap.codRestrictOfInjective_comp _ _ _ _

/-- The subalgebra inclusion `S.val : S →ₐ[k] A` is coaction-equivariant from
`restrictPartialCoact ρ S hS` to `ρ`. -/
theorem isCoactionEquivariant_val_restrictPartialCoact
    (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S) :
    IsCoactionEquivariant (restrictPartialCoact ρ S hS) ρ S.val := by
  rw [isCoactionEquivariant_iff]
  exact subtype_rTensor_comp_restrictPartialCoact ρ S hS

end RestrictAPI

section RestrictBialgebra

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

private noncomputable def subtypeRTensorAlgHom (S : Subalgebra k A) :
    (S ⊗[k] H) →ₐ[k] (A ⊗[k] H) :=
  Algebra.TensorProduct.map S.val (AlgHom.id k H)

private lemma subtypeRTensorAlgHom_toLinearMap (S : Subalgebra k A) :
    (subtypeRTensorAlgHom (H := H) S).toLinearMap = S.toSubmodule.subtype.rTensor H :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

private lemma subtypeRTensor_rTensor_assoc_comul (S : Subalgebra k A) (z : S ⊗[k] H) :
    (S.toSubmodule.subtype.rTensor H).rTensor H
        ((_root_.TensorProduct.assoc k S H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor S z)) =
      (_root_.TensorProduct.assoc k A H H).symm
        ((Coalgebra.comul (R := k) (A := H)).lTensor A
          (S.toSubmodule.subtype.rTensor H z)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul s h =>
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    generalize Coalgebra.comul (R := k) (A := H) h = w
    induction w using _root_.TensorProduct.inductionOn with
    | tmul h₁ h₂ => simp [_root_.TensorProduct.assoc_symm_tmul]
    | add w₁ w₂ hw₁ hw₂ => simp only [_root_.TensorProduct.tmul_add, map_add, hw₁, hw₂]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma rid_lTensor_counit_subtype (S : Subalgebra k A) (z : S ⊗[k] H) :
    S.val (_root_.TensorProduct.rid k S
        ((Coalgebra.counit (R := k) (A := H)).lTensor S z)) =
      _root_.TensorProduct.rid k A
        ((Coalgebra.counit (R := k) (A := H)).lTensor A
          (S.toSubmodule.subtype.rTensor H z)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul s h =>
    simp only [LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul,
      LinearMap.rTensor_tmul, Submodule.coe_subtype, map_smul, Subalgebra.coe_val]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma restrict_rTensor_rTensor_apply [Module.Flat k H]
    (ρ : A →ₗ[k] A ⊗[k] H) (S : Subalgebra k A) (hS : IsCoactionStableSubalgebra ρ S)
    (x : S) :
    (S.toSubmodule.subtype.rTensor H).rTensor H
        ((restrictPartialCoact ρ S hS).rTensor H (restrictPartialCoact ρ S hS x)) =
      ρ.rTensor H (ρ (x : A)) := by
  rw [← LinearMap.rTensor_comp_apply, subtype_rTensor_comp_restrictPartialCoact,
    LinearMap.rTensor_comp_apply, subtype_rTensor_restrictPartialCoact]

private lemma subtype_rTensor_rTensor_injective [Module.Flat k H] (S : Subalgebra k A) :
    Function.Injective ((S.toSubmodule.subtype.rTensor H).rTensor H) :=
  Module.Flat.rTensor_preserves_injective_linearMap _
    (Module.Flat.rTensor_preserves_injective_linearMap S.toSubmodule.subtype Subtype.val_injective)

private noncomputable def subtypeRTensor2AlgHom (S : Subalgebra k A) :
    ((S ⊗[k] H) ⊗[k] H) →ₐ[k] ((A ⊗[k] H) ⊗[k] H) :=
  Algebra.TensorProduct.map (subtypeRTensorAlgHom (H := H) S) (AlgHom.id k H)

private lemma subtypeRTensor2AlgHom_toLinearMap (S : Subalgebra k A) :
    (subtypeRTensor2AlgHom (H := H) S).toLinearMap =
      (S.toSubmodule.subtype.rTensor H).rTensor H :=
  _root_.TensorProduct.ext' fun u h ↦ by
    change subtypeRTensorAlgHom (H := H) S u ⊗ₜ[k] h = S.toSubmodule.subtype.rTensor H u ⊗ₜ[k] h
    rw [← AlgHom.toLinearMap_apply, subtypeRTensorAlgHom_toLinearMap]

/-- Restricting a partial right coaction to a stable subalgebra yields a partial right coaction. -/
theorem isPartialCoaction_restrict [Module.Flat k H]
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsPartialCoaction ρ)
    {S : Subalgebra k A} (hS : IsCoactionStableSubalgebra ρ S) :
    Bialgebra.IsPartialCoaction (restrictPartialCoact ρ S hS) := by
  let i : S ⊗[k] H →ₗ[k] A ⊗[k] H := S.toSubmodule.subtype.rTensor H
  have hi : Function.Injective i :=
    Module.Flat.rTensor_preserves_injective_linearMap S.toSubmodule.subtype Subtype.val_injective
  refine ⟨?_, ?_, ?_⟩
  · ext x
    apply (_root_.TensorProduct.rid k S).injective; apply Subtype.val_injective
    change S.val (_root_.TensorProduct.rid k S
      ((Coalgebra.counit (R := k) (A := H)).lTensor S (restrictPartialCoact ρ S hS x))) =
      S.val (_root_.TensorProduct.rid k S (x ⊗ₜ[k] (1 : k)))
    rw [rid_lTensor_counit_subtype S, subtype_rTensor_restrictPartialCoact,
      hρ.lTensor_counit_coact, _root_.TensorProduct.rid_tmul, one_smul,
      _root_.TensorProduct.rid_tmul, one_smul, Subalgebra.coe_val]
  · intro x y; apply hi
    change i (restrictPartialCoact ρ S hS (x * y)) =
      subtypeRTensorAlgHom (H := H) S
        (restrictPartialCoact ρ S hS x * restrictPartialCoact ρ S hS y)
    rw [map_mul (subtypeRTensorAlgHom (H := H) S)]
    change i (restrictPartialCoact ρ S hS (x * y)) =
      i (restrictPartialCoact ρ S hS x) * i (restrictPartialCoact ρ S hS y)
    rw [subtype_rTensor_restrictPartialCoact, subtype_rTensor_restrictPartialCoact,
      subtype_rTensor_restrictPartialCoact, Subalgebra.coe_mul, hρ.coact_mul]
  · intro x; apply subtype_rTensor_rTensor_injective S
    rw [restrict_rTensor_rTensor_apply, ← subtypeRTensor2AlgHom_toLinearMap]
    change _ = subtypeRTensor2AlgHom (H := H) S ((restrictPartialCoact ρ S hS 1 ⊗ₜ[k] (1 : H)) * _)
    rw [map_mul]
    change _ = i.rTensor H (restrictPartialCoact ρ S hS 1 ⊗ₜ[k] (1 : H)) * i.rTensor H _
    rw [hρ.coassoc_partial (x : A)]; congr 1
    · change ρ 1 ⊗ₜ[k] (1 : H) = i (restrictPartialCoact ρ S hS 1) ⊗ₜ[k] (1 : H)
      rw [subtype_rTensor_restrictPartialCoact, OneMemClass.coe_one]
    · rw [subtypeRTensor_rTensor_assoc_comul, subtype_rTensor_restrictPartialCoact]

/-- Restricting a symmetric partial right coaction to a stable subalgebra yields a symmetric
partial right coaction. -/
theorem isSymmetricPartialCoaction_restrict [Module.Flat k H]
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsSymmetricPartialCoaction ρ)
    {S : Subalgebra k A} (hS : IsCoactionStableSubalgebra ρ S) :
    Bialgebra.IsSymmetricPartialCoaction (restrictPartialCoact ρ S hS) := by
  let i : S ⊗[k] H →ₗ[k] A ⊗[k] H := S.toSubmodule.subtype.rTensor H
  refine ⟨isPartialCoaction_restrict hρ.toIsPartialCoaction hS, fun x ↦ ?_⟩
  apply subtype_rTensor_rTensor_injective S
  rw [restrict_rTensor_rTensor_apply, ← subtypeRTensor2AlgHom_toLinearMap]
  change _ = subtypeRTensor2AlgHom (H := H) S (_ * (restrictPartialCoact ρ S hS 1 ⊗ₜ[k] (1 : H)))
  rw [map_mul]
  change _ = i.rTensor H _ * i.rTensor H (restrictPartialCoact ρ S hS 1 ⊗ₜ[k] (1 : H))
  rw [hρ.coassoc_partial_symm (x : A)]; congr 1
  · rw [subtypeRTensor_rTensor_assoc_comul, subtype_rTensor_restrictPartialCoact]
  · change ρ 1 ⊗ₜ[k] (1 : H) = i (restrictPartialCoact ρ S hS 1) ⊗ₜ[k] (1 : H)
    rw [subtype_rTensor_restrictPartialCoact, OneMemClass.coe_one]

/-- Restricting a global right coaction to a stable subalgebra yields a global right coaction. -/
theorem isGlobalCoaction_restrict [Module.Flat k H]
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsGlobalCoaction ρ)
    {S : Subalgebra k A} (hS : IsCoactionStableSubalgebra ρ S) :
    Bialgebra.IsGlobalCoaction (restrictPartialCoact ρ S hS) := by
  rw [globalCoaction_iff_partialCoaction_unital]
  refine ⟨isPartialCoaction_restrict hρ.isSymmetricPartialCoaction.toIsPartialCoaction hS, ?_⟩
  apply Module.Flat.rTensor_preserves_injective_linearMap
    S.toSubmodule.subtype Subtype.val_injective (M := H)
  rw [subtype_rTensor_restrictPartialCoact, OneMemClass.coe_one, hρ.coact_one]
  change (subtypeRTensorAlgHom (H := H) S) 1 = 1
  exact map_one _

end RestrictBialgebra

section RestrictComap

variable {k H A₁ A₂ : Type*} [CommRing k] [Semiring H] [Bialgebra k H]
  [Semiring A₁] [Algebra k A₁] [Semiring A₂] [Algebra k A₂]

/-- Pulling back a partial right coaction to the preimage subalgebra `S.comap f` preserves
`Bialgebra.IsPartialCoaction`. -/
theorem isPartialCoaction_restrict_comap [Module.Flat k H]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsPartialCoaction ρ₁) {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    Bialgebra.IsPartialCoaction
      (restrictPartialCoact ρ₁ (S.comap f) (isCoactionStableSubalgebra_comap hf hS)) :=
  isPartialCoaction_restrict hρ₁ (isCoactionStableSubalgebra_comap hf hS)

/-- Pulling back a symmetric partial right coaction to the preimage subalgebra `S.comap f`
preserves `Bialgebra.IsSymmetricPartialCoaction`. -/
theorem isSymmetricPartialCoaction_restrict_comap [Module.Flat k H]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsSymmetricPartialCoaction ρ₁) {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    Bialgebra.IsSymmetricPartialCoaction
      (restrictPartialCoact ρ₁ (S.comap f) (isCoactionStableSubalgebra_comap hf hS)) :=
  isSymmetricPartialCoaction_restrict hρ₁ (isCoactionStableSubalgebra_comap hf hS)

/-- Pulling back a global right coaction to the preimage subalgebra `S.comap f` preserves
`Bialgebra.IsGlobalCoaction`. -/
theorem isGlobalCoaction_restrict_comap [Module.Flat k H]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsGlobalCoaction ρ₁) {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    Bialgebra.IsGlobalCoaction
      (restrictPartialCoact ρ₁ (S.comap f) (isCoactionStableSubalgebra_comap hf hS)) :=
  isGlobalCoaction_restrict hρ₁ (isCoactionStableSubalgebra_comap hf hS)

/-- Finite projective duality transfer: restricting a partial right $H$-coaction along
`S.comap f` induces a partial left $H^*$-action on `S.comap f`. -/
theorem isPartialAction_dual_restrict_comap [Module.Finite k H] [Module.Projective k H]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsPartialCoaction ρ₁) {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    Bialgebra.IsPartialAction
      (Bialgebra.partialActionOfCoaction
        (restrictPartialCoact ρ₁ (S.comap f) (isCoactionStableSubalgebra_comap hf hS))) :=
  (Bialgebra.isPartialCoaction_iff_isPartialAction_dual _).mp
    (isPartialCoaction_restrict_comap hρ₁ hf hS)

/-- Finite projective duality transfer for symmetric partial coactions restricted along
`S.comap f`. -/
theorem isSymmetricPartialAction_dual_restrict_comap [Module.Finite k H] [Module.Projective k H]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsSymmetricPartialCoaction ρ₁) {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    Bialgebra.IsSymmetricPartialAction
      (Bialgebra.partialActionOfCoaction
        (restrictPartialCoact ρ₁ (S.comap f) (isCoactionStableSubalgebra_comap hf hS))) :=
  (Bialgebra.isSymmetricPartialCoaction_iff_isSymmetricPartialAction_dual _).mp
    (isSymmetricPartialCoaction_restrict_comap hρ₁ hf hS)

/-- Finite projective duality transfer for global coactions restricted along `S.comap f`. -/
theorem isGlobalAction_dual_restrict_comap [Module.Finite k H] [Module.Projective k H]
    {ρ₁ : A₁ →ₗ[k] A₁ ⊗[k] H} {ρ₂ : A₂ →ₗ[k] A₂ ⊗[k] H}
    (hρ₁ : Bialgebra.IsGlobalCoaction ρ₁) {f : A₁ →ₐ[k] A₂}
    (hf : IsCoactionEquivariant ρ₁ ρ₂ f) {S : Subalgebra k A₂}
    (hS : IsCoactionStableSubalgebra ρ₂ S) :
    Bialgebra.IsGlobalAction
      (Bialgebra.partialActionOfCoaction
        (restrictPartialCoact ρ₁ (S.comap f) (isCoactionStableSubalgebra_comap hf hS))) :=
  (Bialgebra.isGlobalCoaction_iff_isGlobalAction_dual _).mp
    (isGlobalCoaction_restrict_comap hρ₁ hf hS)

end RestrictComap

end StableSubalgebraRestriction

section GroupLikeIdempotentProjection

section CentralGroupLikeIdempotentDef

/-- An element $e \in H$ of a $k$-bialgebra is a **central group-like idempotent** if $e$ is
group-like ($\varepsilon(e) = 1$, $\Delta(e) = e \otimes e$), idempotent ($e^2 = e$), and central
($ex = xe$ for all $x \in H$). -/
structure IsCentralGroupLikeIdempotent (k : Type*) {H : Type*} [CommSemiring k]
    [Semiring H] [Bialgebra k H] (e : H) : Prop where
  /-- Group-like property of `e`. -/
  isGroupLike : IsGroupLikeElem k e
  /-- Idempotence of `e`. -/
  isIdempotent : IsIdempotentElem e
  /-- Centrality of `e` in `H`. -/
  comm : ∀ x : H, e * x = x * e

/-- Propositional unfolding of `IsCentralGroupLikeIdempotent`. -/
theorem isCentralGroupLikeIdempotent_def {k H : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] (e : H) :
    IsCentralGroupLikeIdempotent k e =
      (IsGroupLikeElem k e ∧ IsIdempotentElem e ∧ ∀ x : H, e * x = x * e) :=
  propext ⟨fun h ↦ ⟨h.isGroupLike, h.isIdempotent, h.comm⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `IsCentralGroupLikeIdempotent`. -/
@[grind =]
theorem isCentralGroupLikeIdempotent_iff {k H : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] (e : H) :
    IsCentralGroupLikeIdempotent k e ↔
      IsGroupLikeElem k e ∧ IsIdempotentElem e ∧ ∀ x : H, e * x = x * e :=
  ⟨fun h ↦ ⟨h.isGroupLike, h.isIdempotent, h.comm⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- The unit $1 \in H$ is always a central group-like idempotent. -/
theorem isCentralGroupLikeIdempotent_one (k H : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] :
    IsCentralGroupLikeIdempotent k (1 : H) where
  isGroupLike := ⟨Bialgebra.counit_one, by simp [Bialgebra.comul_one,
    Algebra.TensorProduct.one_def]⟩
  isIdempotent := IsIdempotentElem.one
  comm x := by rw [one_mul, mul_one]

/-- The absorbing group-like element $\delta_0 \in k[M_0]$ associated to the zero element of a
monoid with zero $M_0$. -/
noncomputable def zeroGroupLikeIdemp (k M₀ : Type*) [CommSemiring k] [MonoidWithZero M₀] :
    MonoidAlgebra k M₀ :=
  MonoidAlgebra.single (0 : M₀) (1 : k)

/-- Definitional unfolding of `zeroGroupLikeIdemp`. -/
theorem zeroGroupLikeIdemp_def (k M₀ : Type*) [CommSemiring k] [MonoidWithZero M₀] :
    zeroGroupLikeIdemp k M₀ = MonoidAlgebra.single (0 : M₀) (1 : k) :=
  (rfl)

/-- In any monoid-with-zero bialgebra $k[M_0]$, the element `zeroGroupLikeIdemp k M₀` is a
central group-like idempotent. -/
theorem isCentralGroupLikeIdempotent_zeroGroupLikeIdemp (k M₀ : Type*)
    [CommSemiring k] [MonoidWithZero M₀] :
    IsCentralGroupLikeIdempotent k (zeroGroupLikeIdemp k M₀) where
  isGroupLike := MonoidAlgebra.isGroupLikeElem_single_one (0 : M₀)
  isIdempotent := by
    change zeroGroupLikeIdemp k M₀ * zeroGroupLikeIdemp k M₀ = zeroGroupLikeIdemp k M₀
    rw [zeroGroupLikeIdemp_def, MonoidAlgebra.single_mul_single, zero_mul, mul_one]
  comm x := by
    rw [zeroGroupLikeIdemp_def]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | single m c => simp [MonoidAlgebra.single_mul_single]

/-- Multiplying any element of $k[M_0]$ by `zeroGroupLikeIdemp k M₀` collapses it to
$\varepsilon(x)\,\delta_0$. -/
theorem zeroGroupLikeIdemp_mul_eq_single_counit {k M₀ : Type*} [CommSemiring k] [MonoidWithZero M₀]
    (x : MonoidAlgebra k M₀) :
    zeroGroupLikeIdemp k M₀ * x = MonoidAlgebra.single (0 : M₀) (Coalgebra.counit (R := k) x) := by
  rw [zeroGroupLikeIdemp_def]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, MonoidAlgebra.single_add, hx, hy]
  | single m c => simp [MonoidAlgebra.single_mul_single]

end CentralGroupLikeIdempotentDef

section ProjMaps

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- Coalgebra endomorphism $x \mapsto e x$ of a bialgebra $H$ induced by a central group-like
idempotent $e \in H$. -/
noncomputable def groupLikeIdempProj {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    H →ₗc[k] H where
  toLinearMap := LinearMap.mulLeft k e
  counit_comp := by
    ext x
    simp [he.isGroupLike.counit_eq_one]
  map_comp_comul := by
    ext x
    have hcom : Coalgebra.comul (R := k) (e * x) = (e ⊗ₜ[k] e) * Coalgebra.comul x := by
      rw [Bialgebra.comul_mul, he.isGroupLike.comul_eq_tmul_self]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hcom]
    generalize Coalgebra.comul (R := k) x = z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul h₁ h₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, mul_add, hz₁, hz₂]

/-- Evaluating `groupLikeIdempProj he` at `x` yields `e * x`. -/
@[simp]
theorem groupLikeIdempProj_apply {e : H} (he : IsCentralGroupLikeIdempotent k e) (x : H) :
    groupLikeIdempProj he x = e * x :=
  (rfl)

/-- Underlying linear map of `groupLikeIdempProj he`. -/
theorem groupLikeIdempProj_toLinearMap {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    (groupLikeIdempProj he).toLinearMap = LinearMap.mulLeft k e :=
  (rfl)

/-- `groupLikeIdempProj he` is an idempotent coalgebra endomorphism. -/
@[simp]
theorem groupLikeIdempProj_comp_self {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    (groupLikeIdempProj he).comp (groupLikeIdempProj he) = groupLikeIdempProj he := by
  ext x
  simp [← mul_assoc, he.isIdempotent.eq]

variable [Semiring A] [Algebra k A]

/-- Projecting a candidate right coaction $\rho : A \to_k A \otimes_k H$ along a central group-like
idempotent $e \in H$, defined by $(\mathrm{id}_A \otimes (e \cdot -)) \circ \rho$. -/
noncomputable def projectPartialCoact (ρ : A →ₗ[k] A ⊗[k] H)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) : A →ₗ[k] A ⊗[k] H :=
  (groupLikeIdempProj he).toLinearMap.lTensor A ∘ₗ ρ

/-- Definitional characterization of `projectPartialCoact`. -/
theorem projectPartialCoact_def (ρ : A →ₗ[k] A ⊗[k] H)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    projectPartialCoact ρ he = (groupLikeIdempProj he).toLinearMap.lTensor A ∘ₗ ρ :=
  (rfl)

/-- Pointwise evaluation of `projectPartialCoact`. -/
@[simp]
theorem projectPartialCoact_apply (ρ : A →ₗ[k] A ⊗[k] H)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) (a : A) :
    projectPartialCoact ρ he a = (groupLikeIdempProj he).toLinearMap.lTensor A (ρ a) :=
  (rfl)

/-- Projecting along $e = 1$ recovers the original linear map $\rho$. -/
theorem projectPartialCoact_one_eq (ρ : A →ₗ[k] A ⊗[k] H) :
    projectPartialCoact ρ (isCentralGroupLikeIdempotent_one k H) = ρ := by
  ext a
  rw [projectPartialCoact_apply]
  generalize ρ a = z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x h => simp
  | add u v hu hv => simp only [map_add, hu, hv]

private lemma groupLikeIdempProj_mul {e : H} (he : IsCentralGroupLikeIdempotent k e) (x y : H) :
    groupLikeIdempProj he (x * y) = groupLikeIdempProj he x * groupLikeIdempProj he y := by
  simp only [groupLikeIdempProj_apply]
  calc
    e * (x * y) = (e * e) * (x * y) := by rw [he.isIdempotent.eq]
    _ = e * ((e * x) * y) := by rw [mul_assoc, mul_assoc]
    _ = e * ((x * e) * y) := by rw [he.comm x]
    _ = (e * x) * (e * y) := by rw [mul_assoc, mul_assoc]

private lemma lTensor_groupLikeIdempProj_mul {e : H} (he : IsCentralGroupLikeIdempotent k e)
    (u v : A ⊗[k] H) :
    (groupLikeIdempProj he).toLinearMap.lTensor A (u * v) =
      (groupLikeIdempProj he).toLinearMap.lTensor A u *
        (groupLikeIdempProj he).toLinearMap.lTensor A v := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul a h₁ =>
    induction v using _root_.TensorProduct.inductionOn with
    | tmul b h₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul]
      change (a * b) ⊗ₜ[k] groupLikeIdempProj he (h₁ * h₂) =
        (a * b) ⊗ₜ[k] (groupLikeIdempProj he h₁ * groupLikeIdempProj he h₂)
      rw [groupLikeIdempProj_mul he h₁ h₂]
    | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]

private lemma projTriple_mul {e : H} (he : IsCentralGroupLikeIdempotent k e)
    (X Y : (A ⊗[k] H) ⊗[k] H) :
    _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap (X * Y) =
      _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap X *
      _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap Y := by
  induction X using _root_.TensorProduct.inductionOn with
  | tmul u₁ h₁ =>
    induction Y using _root_.TensorProduct.inductionOn with
    | tmul u₂ h₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.map_tmul]
      rw [lTensor_groupLikeIdempProj_mul he]
      change _ ⊗ₜ[k] groupLikeIdempProj he (h₁ * h₂) =
        _ ⊗ₜ[k] (groupLikeIdempProj he h₁ * groupLikeIdempProj he h₂)
      rw [groupLikeIdempProj_mul he h₁ h₂]
    | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]

private lemma projTriple_rTensor {e : H} (he : IsCentralGroupLikeIdempotent k e)
    (ρ : A →ₗ[k] A ⊗[k] H) (z : A ⊗[k] H) :
    _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap (ρ.rTensor H z) =
      (projectPartialCoact ρ he).rTensor H ((groupLikeIdempProj he).toLinearMap.lTensor A z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h => simp [projectPartialCoact_def]
  | add u v hu hv => simp only [map_add, hu, hv]

private lemma projTriple_assoc_comul {e : H} (he : IsCentralGroupLikeIdempotent k e)
    (z : A ⊗[k] H) :
    _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap
        ((_root_.TensorProduct.assoc k A H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor A z)) =
      (_root_.TensorProduct.assoc k A H H).symm
        ((Coalgebra.comul (R := k) (A := H)).lTensor A
          ((groupLikeIdempProj he).toLinearMap.lTensor A z)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    simp only [LinearMap.lTensor_tmul]
    have hcom : Coalgebra.comul (R := k) ((groupLikeIdempProj he).toLinearMap h) =
        _root_.TensorProduct.map (groupLikeIdempProj he).toLinearMap
          (groupLikeIdempProj he).toLinearMap (Coalgebra.comul h) :=
      (CoalgHomClass.map_comp_comul_apply (R := k) (groupLikeIdempProj he) h).symm
    rw [hcom]
    generalize Coalgebra.comul (R := k) h = w
    induction w using _root_.TensorProduct.inductionOn with
    | tmul h₁ h₂ => simp [_root_.TensorProduct.assoc_symm_tmul]
    | add w₁ w₂ hw₁ hw₂ => simp only [_root_.TensorProduct.tmul_add, map_add, hw₁, hw₂]
  | add u v hu hv => simp only [map_add, hu, hv]

private lemma projTriple_tmul_one_left {e : H} (he : IsCentralGroupLikeIdempotent k e)
    (w : A ⊗[k] H) (Z : (A ⊗[k] H) ⊗[k] H) :
    (w ⊗ₜ[k] (e * (1 : H))) *
        _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
          (groupLikeIdempProj he).toLinearMap Z =
      (w ⊗ₜ[k] (1 : H)) *
        _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
          (groupLikeIdempProj he).toLinearMap Z := by
  induction Z using _root_.TensorProduct.inductionOn with
  | tmul u h =>
    simp only [_root_.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    change _ ⊗ₜ[k] ((e * 1) * (e * h)) = _ ⊗ₜ[k] (1 * (e * h))
    rw [mul_one, one_mul, ← mul_assoc, he.isIdempotent.eq]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, mul_add, hz₁, hz₂]

private lemma projTriple_tmul_one_right {e : H} (he : IsCentralGroupLikeIdempotent k e)
    (w : A ⊗[k] H) (Z : (A ⊗[k] H) ⊗[k] H) :
    _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap Z * (w ⊗ₜ[k] (e * (1 : H))) =
      _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
        (groupLikeIdempProj he).toLinearMap Z * (w ⊗ₜ[k] (1 : H)) := by
  induction Z using _root_.TensorProduct.inductionOn with
  | tmul u h =>
    simp only [_root_.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    change _ ⊗ₜ[k] ((e * h) * (e * 1)) = _ ⊗ₜ[k] ((e * h) * 1)
    rw [mul_one, mul_one, mul_assoc, ← he.comm h, ← mul_assoc, he.isIdempotent.eq]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, add_mul, hz₁, hz₂]

/-- Projecting a partial right coaction along a central group-like idempotent preserves
`Bialgebra.IsPartialCoaction`. -/
theorem isPartialCoaction_projectPartialCoact
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsPartialCoaction ρ)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    Bialgebra.IsPartialCoaction (projectPartialCoact ρ he) where
  counit_coact := by
    have hc : Coalgebra.counit (R := k) (A := H) ∘ₗ (groupLikeIdempProj he).toLinearMap =
        Coalgebra.counit (R := k) (A := H) :=
      CoalgHomClass.counit_comp (R := k) (groupLikeIdempProj he)
    rw [projectPartialCoact_def, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hc,
      hρ.counit_coact]
  coact_mul a b := by
    simp only [projectPartialCoact_apply, hρ.coact_mul, lTensor_groupLikeIdempProj_mul he]
  coassoc_partial a := by
    let Φ := _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
      (groupLikeIdempProj he).toLinearMap
    have h := congrArg Φ (hρ.coassoc_partial a)
    dsimp only [Φ] at h
    have h1 : Φ (ρ 1 ⊗ₜ[k] (1 : H)) = projectPartialCoact ρ he 1 ⊗ₜ[k] (e * (1 : H)) := by
      simp [Φ, projectPartialCoact_apply]
    rw [projTriple_mul he, projTriple_rTensor he, h1, projTriple_tmul_one_left he,
      projTriple_assoc_comul he] at h
    exact h

/-- Projecting a symmetric partial right coaction along a central group-like idempotent preserves
`Bialgebra.IsSymmetricPartialCoaction`. -/
theorem isSymmetricPartialCoaction_projectPartialCoact
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsSymmetricPartialCoaction ρ)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    Bialgebra.IsSymmetricPartialCoaction (projectPartialCoact ρ he) where
  __ := isPartialCoaction_projectPartialCoact hρ.toIsPartialCoaction he
  coassoc_partial_symm a := by
    let Φ := _root_.TensorProduct.map ((groupLikeIdempProj he).toLinearMap.lTensor A)
      (groupLikeIdempProj he).toLinearMap
    have h := congrArg Φ (hρ.coassoc_partial_symm a)
    dsimp only [Φ] at h
    have h1 : Φ (ρ 1 ⊗ₜ[k] (1 : H)) = projectPartialCoact ρ he 1 ⊗ₜ[k] (e * (1 : H)) := by
      simp [Φ, projectPartialCoact_apply]
    rw [projTriple_mul he, projTriple_rTensor he, h1, projTriple_tmul_one_right he,
      projTriple_assoc_comul he] at h
    exact h

/-- A projected partial coaction is global if and only if `projectPartialCoact ρ he 1 = 1`. -/
theorem isGlobalCoaction_projectPartialCoact_iff
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsPartialCoaction ρ)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    Bialgebra.IsGlobalCoaction (projectPartialCoact ρ he) ↔ projectPartialCoact ρ he 1 = 1 := by
  rw [globalCoaction_iff_partialCoaction_unital]
  exact and_iff_right (isPartialCoaction_projectPartialCoact hρ he)

/-- For a global right coaction $\rho$, its projection along a central group-like idempotent $e$
is global if and only if $1_A \otimes e = 1_{A \otimes H}$. -/
theorem isGlobalCoaction_projectPartialCoact_of_global_iff
    {ρ : A →ₗ[k] A ⊗[k] H} (hρ : Bialgebra.IsGlobalCoaction ρ)
    {e : H} (he : IsCentralGroupLikeIdempotent k e) :
    Bialgebra.IsGlobalCoaction (projectPartialCoact ρ he) ↔ (1 : A) ⊗ₜ[k] e = 1 := by
  rw [isGlobalCoaction_projectPartialCoact_iff hρ.isSymmetricPartialCoaction.toIsPartialCoaction he,
    projectPartialCoact_apply, hρ.coact_one, Algebra.TensorProduct.one_def,
    LinearMap.lTensor_tmul]
  change (1 : A) ⊗ₜ[k] (e * 1) = (1 : A) ⊗ₜ[k] (1 : H) ↔ (1 : A) ⊗ₜ[k] e = 1
  rw [mul_one, Algebra.TensorProduct.one_def]

end ProjMaps

/-- Projecting any partial coaction into $k[M_0]$ along `zeroGroupLikeIdemp k M₀` collapses it to
the constant map $a \mapsto a \otimes \delta_0$. -/
theorem projectPartialCoact_zeroGroupLikeIdemp_eq {k M₀ A : Type*} [CommSemiring k]
    [MonoidWithZero M₀] [Semiring A] [Algebra k A]
    {ρ : A →ₗ[k] A ⊗[k] MonoidAlgebra k M₀} (hρ : Bialgebra.IsPartialCoaction ρ) (a : A) :
    projectPartialCoact ρ (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp k M₀) a =
      a ⊗ₜ[k] zeroGroupLikeIdemp k M₀ := by
  have hfac :
      (groupLikeIdempProj
        (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp k M₀)).toLinearMap =
      (MonoidAlgebra.lsingle (R := k) (0 : M₀)).comp
        (Coalgebra.counit (R := k) (A := MonoidAlgebra k M₀)) := by
    ext x
    simp [zeroGroupLikeIdemp_mul_eq_single_counit]
  rw [projectPartialCoact_apply, hfac, LinearMap.lTensor_comp_apply,
    hρ.lTensor_counit_coact a, LinearMap.lTensor_tmul, MonoidAlgebra.lsingle_apply,
    zeroGroupLikeIdemp_def]

section TwoElemGroupWithZero

/-- Canonical monoid-with-zero homomorphism $G_0 \to_0 \mathrm{WithZero}\ \mathrm{Unit}$ sending
$0 \mapsto 0$ and every nonzero element $x \ne 0$ to $1$. -/
noncomputable def groupWithZeroTwoElemHom (G₀ : Type*) [GroupWithZero G₀] :
    G₀ →*₀ WithZero Unit := by
  classical
  exact
    { toFun := fun x ↦ if x = 0 then 0 else 1
      map_zero' := by simp
      map_one' := by simp [one_ne_zero]
      map_mul' := fun x y ↦ by
        by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, mul_eq_zero] }

/-- Pointwise formula for `groupWithZeroTwoElemHom`. -/
theorem groupWithZeroTwoElemHom_apply {G₀ : Type*} [GroupWithZero G₀]
    [DecidablePred (· = (0 : G₀))] (x : G₀) :
    groupWithZeroTwoElemHom G₀ x = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [groupWithZeroTwoElemHom, hx]
  · simp [groupWithZeroTwoElemHom, hx]

/-- `groupWithZeroTwoElemHom` maps `0` to `0`. -/
@[simp]
theorem groupWithZeroTwoElemHom_zero (G₀ : Type*) [GroupWithZero G₀] :
    groupWithZeroTwoElemHom G₀ 0 = 0 :=
  map_zero (groupWithZeroTwoElemHom G₀)

/-- `groupWithZeroTwoElemHom` maps every nonzero element to `1`. -/
theorem groupWithZeroTwoElemHom_of_ne_zero {G₀ : Type*} [GroupWithZero G₀]
    {x : G₀} (hx : x ≠ 0) :
    groupWithZeroTwoElemHom G₀ x = 1 := by
  classical
  rw [groupWithZeroTwoElemHom_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- `groupWithZeroTwoElemHom G₀ x = 0` iff `x = 0`. -/
theorem groupWithZeroTwoElemHom_eq_zero_iff {G₀ : Type*} [GroupWithZero G₀] (x : G₀) :
    groupWithZeroTwoElemHom G₀ x = 0 ↔ x = 0 :=
  MonoidWithZeroHom.map_eq_zero_iff

/-- `groupWithZeroTwoElemHom G₀` is surjective onto `WithZero Unit`. -/
theorem groupWithZeroTwoElemHom_surjective (G₀ : Type*) [GroupWithZero G₀] :
    Function.Surjective (groupWithZeroTwoElemHom G₀) := by
  intro y
  induction y using WithZero.recZeroCoe with
  | zero => exact ⟨0, map_zero _⟩
  | coe u => exact ⟨1, map_one _⟩

/-- Canonical bialgebra homomorphism
$k[G_0] \to_{\mathrm{bialg}} k[\mathrm{WithZero}\ \mathrm{Unit}]$ induced by
`groupWithZeroTwoElemHom G₀`. -/
noncomputable def groupWithZeroTwoElemBialgHom (k G₀ : Type*) [CommSemiring k] [GroupWithZero G₀] :
    MonoidAlgebra k G₀ →ₐc[k] MonoidAlgebra k (WithZero Unit) :=
  MonoidAlgebra.mapDomainBialgHom k (groupWithZeroTwoElemHom G₀).toMonoidHom

/-- Definitional characterization of `groupWithZeroTwoElemBialgHom`. -/
theorem groupWithZeroTwoElemBialgHom_def (k G₀ : Type*) [CommSemiring k] [GroupWithZero G₀] :
    groupWithZeroTwoElemBialgHom k G₀ =
      MonoidAlgebra.mapDomainBialgHom k (groupWithZeroTwoElemHom G₀).toMonoidHom :=
  (rfl)

/-- Evaluation of `groupWithZeroTwoElemBialgHom` on basis monomials `single x r`. -/
@[simp]
theorem groupWithZeroTwoElemBialgHom_single {k G₀ : Type*} [CommSemiring k] [GroupWithZero G₀]
    [DecidablePred (· = (0 : G₀))] (x : G₀) (r : k) :
    groupWithZeroTwoElemBialgHom k G₀ (MonoidAlgebra.single x r) =
      MonoidAlgebra.single (if x = 0 then (0 : WithZero Unit) else 1) r := by
  rw [groupWithZeroTwoElemBialgHom_def, MonoidAlgebra.mapDomainBialgHom_single]
  congr 1
  exact groupWithZeroTwoElemHom_apply x

/-- `groupWithZeroTwoElemBialgHom` preserves the absorbing zero group-like idempotent. -/
@[simp]
theorem groupWithZeroTwoElemBialgHom_zeroGroupLikeIdemp {k G₀ : Type*} [CommSemiring k]
    [GroupWithZero G₀] :
    groupWithZeroTwoElemBialgHom k G₀ (zeroGroupLikeIdemp k G₀) =
      zeroGroupLikeIdemp k (WithZero Unit) := by
  classical
  rw [zeroGroupLikeIdemp_def, groupWithZeroTwoElemBialgHom_single,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zeroGroupLikeIdemp_def]

variable {k G₀ A : Type*} [CommSemiring k] [GroupWithZero G₀] [Semiring A] [Algebra k A]

/-- Pushforward of a partial right coaction along `groupWithZeroTwoElemBialgHom`. -/
theorem isPartialCoaction_comp_groupWithZeroTwoElemBialgHom
    {ρ : A →ₗ[k] A ⊗[k] MonoidAlgebra k G₀} (hρ : Bialgebra.IsPartialCoaction ρ) :
    Bialgebra.IsPartialCoaction
      (((groupWithZeroTwoElemBialgHom k G₀ :
        MonoidAlgebra k G₀ →ₐc[k] MonoidAlgebra k (WithZero Unit)) :
          MonoidAlgebra k G₀ →ₗ[k] MonoidAlgebra k (WithZero Unit)).lTensor A ∘ₗ ρ) :=
  hρ.compBialgHom (groupWithZeroTwoElemBialgHom k G₀)

/-- Pushforward of a symmetric partial right coaction along `groupWithZeroTwoElemBialgHom`. -/
theorem isSymmetricPartialCoaction_comp_groupWithZeroTwoElemBialgHom
    {ρ : A →ₗ[k] A ⊗[k] MonoidAlgebra k G₀} (hρ : Bialgebra.IsSymmetricPartialCoaction ρ) :
    Bialgebra.IsSymmetricPartialCoaction
      (((groupWithZeroTwoElemBialgHom k G₀ :
        MonoidAlgebra k G₀ →ₐc[k] MonoidAlgebra k (WithZero Unit)) :
          MonoidAlgebra k G₀ →ₗ[k] MonoidAlgebra k (WithZero Unit)).lTensor A ∘ₗ ρ) :=
  hρ.compBialgHom (groupWithZeroTwoElemBialgHom k G₀)

/-- Pushforward of a global right coaction along `groupWithZeroTwoElemBialgHom`. -/
theorem isGlobalCoaction_comp_groupWithZeroTwoElemBialgHom
    {ρ : A →ₗ[k] A ⊗[k] MonoidAlgebra k G₀} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    Bialgebra.IsGlobalCoaction
      (((groupWithZeroTwoElemBialgHom k G₀ :
        MonoidAlgebra k G₀ →ₐc[k] MonoidAlgebra k (WithZero Unit)) :
          MonoidAlgebra k G₀ →ₗ[k] MonoidAlgebra k (WithZero Unit)).lTensor A ∘ₗ ρ) :=
  hρ.compBialgHom (groupWithZeroTwoElemBialgHom k G₀)

/-- `groupWithZeroTwoElemBialgHom` commutes with projection along `zeroGroupLikeIdemp`. -/
theorem projectPartialCoact_comp_groupWithZeroTwoElemBialgHom
    (ρ : A →ₗ[k] A ⊗[k] MonoidAlgebra k G₀) :
    ((groupWithZeroTwoElemBialgHom k G₀ :
        MonoidAlgebra k G₀ →ₐc[k] MonoidAlgebra k (WithZero Unit)) :
          MonoidAlgebra k G₀ →ₗ[k] MonoidAlgebra k (WithZero Unit)).lTensor A ∘ₗ
      projectPartialCoact ρ (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp k G₀) =
    projectPartialCoact
      (((groupWithZeroTwoElemBialgHom k G₀ :
        MonoidAlgebra k G₀ →ₐc[k] MonoidAlgebra k (WithZero Unit)) :
          MonoidAlgebra k G₀ →ₗ[k] MonoidAlgebra k (WithZero Unit)).lTensor A ∘ₗ ρ)
      (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp k (WithZero Unit)) := by
  ext a
  rw [LinearMap.comp_apply, projectPartialCoact_apply, projectPartialCoact_apply,
    LinearMap.comp_apply]
  generalize ρ a = z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b x =>
    simp only [LinearMap.lTensor_tmul]
    change b ⊗ₜ[k] (groupWithZeroTwoElemBialgHom k G₀ (zeroGroupLikeIdemp k G₀ * x)) =
      b ⊗ₜ[k] (zeroGroupLikeIdemp k (WithZero Unit) * groupWithZeroTwoElemBialgHom k G₀ x)
    rw [map_mul, groupWithZeroTwoElemBialgHom_zeroGroupLikeIdemp]
  | add u v hu hv => simp only [map_add, hu, hv]

end TwoElemGroupWithZero

/-- The group-with-zero two-element projection equates unit monomials with their inverses over any
commutative semiring $k$. -/
theorem groupWithZeroTwoElemBialgHom_single_units_inv
    {k G₀ : Type*} [CommSemiring k] [GroupWithZero G₀] (u : G₀ˣ) (r : k) :
    groupWithZeroTwoElemBialgHom k G₀ (MonoidAlgebra.single ((u⁻¹ : G₀ˣ) : G₀) r) =
      groupWithZeroTwoElemBialgHom k G₀ (MonoidAlgebra.single (u : G₀) r) := by
  classical
  rw [groupWithZeroTwoElemBialgHom_single, groupWithZeroTwoElemBialgHom_single,
    ite_eq_right_iff.mpr fun hu ↦ absurd hu u⁻¹.ne_zero,
    ite_eq_right_iff.mpr fun hu ↦ absurd hu u.ne_zero]

end GroupLikeIdempotentProjection

section Witnesses

/-- Concrete symmetric partial coaction of $\mathbb{Q}[\mathrm{WithZero}\ \mathrm{Unit}]$ on
$\mathbb{Q}$ obtained by projecting the trivial coaction along `zeroGroupLikeIdemp`. -/
noncomputable def twoElemGroupWithZeroCoact :
    ℚ →ₗ[ℚ] ℚ ⊗[ℚ] MonoidAlgebra ℚ (WithZero Unit) :=
  projectPartialCoact
    (Bialgebra.trivialCoaction ℚ (MonoidAlgebra ℚ (WithZero Unit)) ℚ)
    (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp ℚ (WithZero Unit))

/-- Pointwise evaluation of `twoElemGroupWithZeroCoact`. -/
@[simp]
theorem twoElemGroupWithZeroCoact_apply (a : ℚ) :
    twoElemGroupWithZeroCoact a = a ⊗ₜ[ℚ] zeroGroupLikeIdemp ℚ (WithZero Unit) :=
  projectPartialCoact_zeroGroupLikeIdemp_eq
    Bialgebra.isGlobalCoaction_trivialCoaction.isSymmetricPartialCoaction.toIsPartialCoaction a

/-- `twoElemGroupWithZeroCoact` is a symmetric partial right coaction. -/
theorem isSymmetricPartialCoaction_twoElemGroupWithZeroCoact :
    Bialgebra.IsSymmetricPartialCoaction twoElemGroupWithZeroCoact :=
  isSymmetricPartialCoaction_projectPartialCoact
    Bialgebra.isGlobalCoaction_trivialCoaction.isSymmetricPartialCoaction
    (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp ℚ (WithZero Unit))

private lemma zeroGroupLikeIdemp_ne_one_withZeroUnit :
    zeroGroupLikeIdemp ℚ (WithZero Unit) ≠ (1 : MonoidAlgebra ℚ (WithZero Unit)) := by
  intro h
  rw [zeroGroupLikeIdemp_def, MonoidAlgebra.one_def] at h
  have hc := congrArg (fun p : MonoidAlgebra ℚ (WithZero Unit) ↦ p.coeff (0 : WithZero Unit)) h
  change Finsupp.single (0 : WithZero Unit) (1 : ℚ) 0 =
    Finsupp.single (1 : WithZero Unit) (1 : ℚ) 0 at hc
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne zero_ne_one] at hc
  exact one_ne_zero hc

/-- `twoElemGroupWithZeroCoact` is not a global right coaction. -/
theorem not_isGlobalCoaction_twoElemGroupWithZeroCoact :
    ¬ Bialgebra.IsGlobalCoaction twoElemGroupWithZeroCoact := fun h ↦ by
  have h1 : (1 : ℚ) ⊗ₜ[ℚ] zeroGroupLikeIdemp ℚ (WithZero Unit) = 1 :=
    (isGlobalCoaction_projectPartialCoact_of_global_iff
      Bialgebra.isGlobalCoaction_trivialCoaction
      (isCentralGroupLikeIdempotent_zeroGroupLikeIdemp ℚ (WithZero Unit))).mp h
  have h2 := congrArg (_root_.TensorProduct.lid ℚ (MonoidAlgebra ℚ (WithZero Unit))) h1
  rw [Algebra.TensorProduct.one_def, _root_.TensorProduct.lid_tmul,
    _root_.TensorProduct.lid_tmul, one_smul, one_smul] at h2
  exact zeroGroupLikeIdemp_ne_one_withZeroUnit h2

/-- The zero linear map on `ℚ` is not a partial coaction. -/
theorem not_isPartialCoaction_zero_twoElemGroupWithZero :
    ¬ Bialgebra.IsPartialCoaction
        (0 : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] MonoidAlgebra ℚ (WithZero Unit)) := fun h ↦ by
  have h1 := h.tensorComponent_counit 1
  simp at h1

/-- `WithZero Unit` is a finite two-element monoid with zero. -/
theorem withZeroUnit_finite : Finite (WithZero Unit) :=
  Finite.of_surjective (fun b : Bool ↦ if b then (0 : WithZero Unit) else 1) fun y ↦ by
    induction y using WithZero.recZeroCoe with
    | zero => exact ⟨true, rfl⟩
    | coe u => exact ⟨false, rfl⟩

/-- Finite projective dual transfer of `twoElemGroupWithZeroCoact` is a symmetric partial left
action that is not global. -/
theorem isSymmetricPartialAction_dual_twoElemGroupWithZeroCoact :
    let _instFin : Finite (WithZero Unit) := withZeroUnit_finite
    Bialgebra.IsSymmetricPartialAction
      (Bialgebra.partialActionOfCoaction twoElemGroupWithZeroCoact) ∧
    ¬ Bialgebra.IsGlobalAction
      (Bialgebra.partialActionOfCoaction twoElemGroupWithZeroCoact) := by
  let _instFin : Finite (WithZero Unit) := withZeroUnit_finite
  refine ⟨(Bialgebra.isSymmetricPartialCoaction_iff_isSymmetricPartialAction_dual
    twoElemGroupWithZeroCoact).mp isSymmetricPartialCoaction_twoElemGroupWithZeroCoact, fun hg ↦
    not_isGlobalCoaction_twoElemGroupWithZeroCoact
      ((Bialgebra.isGlobalCoaction_iff_isGlobalAction_dual twoElemGroupWithZeroCoact).mpr hg)⟩

/-- Combined non-degenerate witness over `ℚ` and `WithZero Unit`:
1. `twoElemGroupWithZeroCoact` is nontrivial, symmetric partial, and non-global;
2. `0` fails `IsPartialCoaction`;
3. dualizing `twoElemGroupWithZeroCoact` gives a symmetric partial, non-global left action;
4. pulling back the diagonal subalgebra `⊥ : Subalgebra ℚ (ℚ × ℚ)` along the equivariant
   projection `AlgHom.snd ℚ ℚ (ℚ × ℚ)` gives a proper nontrivial intermediate subalgebra whose
   restricted coaction is symmetric partial and non-global. -/
theorem groupLikeTwoElem_partialCoact_witness :
    (twoElemGroupWithZeroCoact ≠ 0) ∧
    Bialgebra.IsSymmetricPartialCoaction twoElemGroupWithZeroCoact ∧
    ¬ Bialgebra.IsGlobalCoaction twoElemGroupWithZeroCoact ∧
    ¬ Bialgebra.IsPartialCoaction
        (0 : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] MonoidAlgebra ℚ (WithZero Unit)) ∧
    (let _instFin : Finite (WithZero Unit) := withZeroUnit_finite
     Bialgebra.IsSymmetricPartialAction
       (Bialgebra.partialActionOfCoaction twoElemGroupWithZeroCoact) ∧
     ¬ Bialgebra.IsGlobalAction
       (Bialgebra.partialActionOfCoaction twoElemGroupWithZeroCoact)) ∧
    (let H₀ := MonoidAlgebra ℚ (WithZero Unit)
     let e₀ := isCentralGroupLikeIdempotent_zeroGroupLikeIdemp ℚ (WithZero Unit)
     let ρ₁ := projectPartialCoact (Bialgebra.trivialCoaction ℚ H₀ (ℚ × (ℚ × ℚ))) e₀
     let ρ₂ := projectPartialCoact (Bialgebra.trivialCoaction ℚ H₀ (ℚ × ℚ)) e₀
     let f : ℚ × (ℚ × ℚ) →ₐ[ℚ] ℚ × ℚ := AlgHom.snd ℚ ℚ (ℚ × ℚ)
     let S : Subalgebra ℚ (ℚ × ℚ) := ⊥
     IsCoactionEquivariant ρ₁ ρ₂ f ∧
     IsCoactionStableSubalgebra ρ₂ S ∧
     (⊥ : Subalgebra ℚ (ℚ × (ℚ × ℚ))) < S.comap f ∧
     S.comap f < ⊤ ∧
     ∃ hcomap : IsCoactionStableSubalgebra ρ₁ (S.comap f),
       Bialgebra.IsSymmetricPartialCoaction (restrictPartialCoact ρ₁ (S.comap f) hcomap) ∧
       ¬ Bialgebra.IsGlobalCoaction (restrictPartialCoact ρ₁ (S.comap f) hcomap)) := by
  have hne0 : twoElemGroupWithZeroCoact ≠ 0 := fun h0 ↦
    not_isPartialCoaction_zero_twoElemGroupWithZero
      (h0 ▸ isSymmetricPartialCoaction_twoElemGroupWithZeroCoact.toIsPartialCoaction)
  let H₀ := MonoidAlgebra ℚ (WithZero Unit)
  let e₀ := isCentralGroupLikeIdempotent_zeroGroupLikeIdemp ℚ (WithZero Unit)
  let ρ₁ := projectPartialCoact (Bialgebra.trivialCoaction ℚ H₀ (ℚ × (ℚ × ℚ))) e₀
  let ρ₂ := projectPartialCoact (Bialgebra.trivialCoaction ℚ H₀ (ℚ × ℚ)) e₀
  let f : ℚ × (ℚ × ℚ) →ₐ[ℚ] ℚ × ℚ := AlgHom.snd ℚ ℚ (ℚ × ℚ)
  let S : Subalgebra ℚ (ℚ × ℚ) := ⊥
  have hρ₁ : ∀ x, ρ₁ x = x ⊗ₜ[ℚ] zeroGroupLikeIdemp ℚ (WithZero Unit) :=
    projectPartialCoact_zeroGroupLikeIdemp_eq
      Bialgebra.isGlobalCoaction_trivialCoaction.isSymmetricPartialCoaction.toIsPartialCoaction
  have hρ₂ : ∀ x, ρ₂ x = x ⊗ₜ[ℚ] zeroGroupLikeIdemp ℚ (WithZero Unit) :=
    projectPartialCoact_zeroGroupLikeIdemp_eq
      Bialgebra.isGlobalCoaction_trivialCoaction.isSymmetricPartialCoaction.toIsPartialCoaction
  have hfg : IsCoactionEquivariant ρ₁ ρ₂ f := by
    rw [isCoactionEquivariant_iff]
    exact LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hρ₁, hρ₂, LinearMap.rTensor_tmul]
  have hS : IsCoactionStableSubalgebra ρ₂ S := fun a ha ↦
    ⟨⟨a, ha⟩ ⊗ₜ[ℚ] zeroGroupLikeIdemp ℚ (WithZero Unit), by
      rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, hρ₂]⟩
  have hbot : (⊥ : Subalgebra ℚ (ℚ × (ℚ × ℚ))) < S.comap f := by
    refine lt_of_le_not_ge bot_le fun hle ↦ ?_
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp
      (hle (show ((1 : ℚ), ((0 : ℚ), (0 : ℚ))) ∈ S.comap f from S.zero_mem))
    have h1 : q = 1 := congrArg Prod.fst hq
    have h2 : q = 0 := congrArg (fun p : ℚ × (ℚ × ℚ) ↦ p.2.1) hq
    norm_num [h1] at h2
  have htop : S.comap f < ⊤ := by
    refine lt_of_le_not_ge le_top fun hle ↦ ?_
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp
      (show ((1 : ℚ), (0 : ℚ)) ∈ S from hle (show ((0 : ℚ), ((1 : ℚ), (0 : ℚ))) ∈ ⊤ from trivial))
    have h1 : q = 1 := congrArg Prod.fst hq
    have h2 : q = 0 := congrArg Prod.snd hq
    norm_num [h1] at h2
  have hcomap : IsCoactionStableSubalgebra ρ₁ (S.comap f) := isCoactionStableSubalgebra_comap hfg hS
  have hsymmRes := isSymmetricPartialCoaction_restrict_comap
    (isSymmetricPartialCoaction_projectPartialCoact
      Bialgebra.isGlobalCoaction_trivialCoaction.isSymmetricPartialCoaction e₀) hfg hS
  have hnotGlobRes : ¬ Bialgebra.IsGlobalCoaction (restrictPartialCoact ρ₁ (S.comap f) hcomap) := by
    intro hg
    have hsub := congrArg (LinearMap.rTensor H₀ (S.comap f).toSubmodule.subtype) hg.coact_one
    rw [subtype_rTensor_restrictPartialCoact, OneMemClass.coe_one, hρ₁] at hsub
    have hid : ((S.comap f).toSubmodule.subtype.rTensor H₀) (1 : S.comap f ⊗[ℚ] H₀) =
        (1 : ℚ × (ℚ × ℚ)) ⊗ₜ[ℚ] (1 : H₀) := by
      change (subtypeRTensorAlgHom (H := H₀) (S.comap f)) 1 = 1
      rw [map_one, Algebra.TensorProduct.one_def]
    rw [hid] at hsub
    have hzero := congrArg (fun z : (ℚ × (ℚ × ℚ)) ⊗[ℚ] H₀ ↦
      _root_.TensorProduct.lid ℚ H₀ ((LinearMap.fst ℚ ℚ (ℚ × ℚ)).rTensor H₀ z)) hsub
    simp only [LinearMap.rTensor_tmul, LinearMap.fst_apply, Prod.fst_one,
      _root_.TensorProduct.lid_tmul, one_smul] at hzero
    exact zeroGroupLikeIdemp_ne_one_withZeroUnit hzero
  exact ⟨hne0, isSymmetricPartialCoaction_twoElemGroupWithZeroCoact,
    not_isGlobalCoaction_twoElemGroupWithZeroCoact,
    not_isPartialCoaction_zero_twoElemGroupWithZero,
    isSymmetricPartialAction_dual_twoElemGroupWithZeroCoact,
    ⟨hfg, hS, hbot, htop, hcomap, hsymmRes, hnotGlobRes⟩⟩

end Witnesses

end Algebra.SubcomodBicrossedInterop
