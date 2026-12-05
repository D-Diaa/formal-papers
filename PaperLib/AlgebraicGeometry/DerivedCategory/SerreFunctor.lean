module

public import PaperLib.CategoryTheory.Triangulated.SerreFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Localization
public import TauCeti.CategoryTheory.Linear.FullyFaithful

import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Bondal–Kapranov Serre Functors, Equivalence Commutation, and Canonical Invariance

Formalizes Bondal–Kapranov Serre pairings on `k`-linear endofunctors, their bridge to canonical
`CategoryTheory.SerreFunctor`, Yoneda uniqueness, equivalence/shift commutation, Serre dimension
and canonical twist order invariance, and `[Nontrivial]` witnesses on
`DerivedCategory.Bounded (FGModuleCat k)`.

## Main declarations

- `CategoryTheory.SerrePairing`, `CategoryTheory.SerrePairing.trace`,
  `CategoryTheory.SerreFunctor.toSerrePairing`, `CategoryTheory.SerreFunctor.ofEquivalencePairing`
- `CategoryTheory.SerrePairing.unique_intertwining_natTrans`,
  `CategoryTheory.SerrePairing.uniqueIso`
- `CategoryTheory.SerrePairing.transport`, `CategoryTheory.SerreFunctor.transport`,
  `CategoryTheory.SerreFunctor.commIso`, `CategoryTheory.SerreFunctor.iterCommIso`,
  `CategoryTheory.SerreFunctor.shiftCommIso`
- `CategoryTheory.Triangulated.serre_dim_eq_of_bounded_tAmplitude`,
  `CategoryTheory.Triangulated.canonicalTwistCommIso`,
  `CategoryTheory.Triangulated.nonempty_iter_iso_id_iff`
- `CategoryTheory.BoundedDerivedFGMod.serreFunctor`,
  `CategoryTheory.BoundedDerivedFGMod.serreFunctor_trace_single_ne_zero`,
  `CategoryTheory.BoundedDerivedFGMod.isEmpty_serrePairing_shift_nonzero`
-/

@[expose] public section

namespace CategoryTheory
open Limits Pretriangulated Triangulated
open PaperLib.CategoryTheory (shiftFunctorIterIso)
open PaperLib.CategoryTheory.Functor (iter)
universe w v u v₁ u₁ v₂ u₂

/-! ### Section 1: Serre pairings, trace functional, and automatic linearity -/

section SerrePairingSection
variable (k : Type u) [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
/-- A *Serre pairing* on `S : C ⥤ C` is a binatural family of `k`-linear isomorphisms
`equiv X Y : (Y ⟶ S.obj X) ≃ₗ[k] Module.Dual k (X ⟶ Y)`. -/
structure SerrePairing (S : C ⥤ C) where
  /-- The `k`-linear Hom-space duality isomorphism `(Y ⟶ S.obj X) ≃ₗ[k] (X ⟶ Y) →ₗ[k] k`. -/
  equiv (X Y : C) : (Y ⟶ S.obj X) ≃ₗ[k] Module.Dual k (X ⟶ Y)
  /-- Bilateral naturality of `equiv` in `X` and `Y`. -/
  naturality {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (φ : Y₂ ⟶ S.obj X₁) (ψ : X₂ ⟶ Y₁) :
    equiv X₂ Y₁ (g ≫ φ ≫ S.map f) ψ = equiv X₁ Y₂ φ (f ≫ ψ ≫ g)

namespace SerrePairing
variable {k} {S : C ⥤ C}
/-- Extensionality of Serre pairings by pointwise equality of the linear equivalences. -/
@[ext] theorem ext {P₁ P₂ : SerrePairing k S}
    (h : ∀ (X Y : C) (φ : Y ⟶ S.obj X) (ψ : X ⟶ Y), P₁.equiv X Y φ ψ = P₂.equiv X Y φ ψ) :
    P₁ = P₂ := by
  cases P₁; cases P₂; congr; funext X Y; ext φ ψ; exact h X Y φ ψ

/-- Naturality of `P.equiv` in the first object argument `X`. -/
theorem naturality_left (P : SerrePairing k S) {X₁ X₂ Y : C} (f : X₁ ⟶ X₂) (φ : Y ⟶ S.obj X₁)
    (ψ : X₂ ⟶ Y) : P.equiv X₂ Y (φ ≫ S.map f) ψ = P.equiv X₁ Y φ (f ≫ ψ) := by
  simpa only [Category.id_comp, Category.comp_id] using P.naturality f (𝟙 Y) φ ψ

/-- Naturality of `P.equiv` in the second object argument `Y`. -/
theorem naturality_right (P : SerrePairing k S) {X Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) (φ : Y₂ ⟶ S.obj X)
    (ψ : X ⟶ Y₁) : P.equiv X Y₁ (g ≫ φ) ψ = P.equiv X Y₂ φ (ψ ≫ g) := by
  simpa only [S.map_id, Category.comp_id, Category.id_comp] using P.naturality (𝟙 X) g φ ψ

/-- The *trace functional* `P.equiv X (S.obj X) (𝟙 (S.obj X))` at `X : C`. -/
def trace (P : SerrePairing k S) (X : C) : Module.Dual k (X ⟶ S.obj X) :=
  P.equiv X (S.obj X) (𝟙 (S.obj X))

/-- Definitional equality expanding `SerrePairing.trace`. -/
lemma trace_def (P : SerrePairing k S) (X : C) :
    P.trace X = P.equiv X (S.obj X) (𝟙 (S.obj X)) := rfl

/-- Every component of a Serre pairing factors through its trace functional via composition. -/
@[simp, grind =] theorem equiv_apply (P : SerrePairing k S) (X Y : C)
    (φ : Y ⟶ S.obj X) (ψ : X ⟶ Y) :
    P.equiv X Y φ ψ = P.trace X (ψ ≫ φ) := by
  rw [trace_def]; simpa only [Category.comp_id] using P.naturality_right φ (𝟙 (S.obj X)) ψ

/-- Cyclic trace commutation law `P.trace X₂ (g ≫ S.map f) = P.trace X₁ (f ≫ g)`. -/
theorem trace_map_comm (P : SerrePairing k S) {X₁ X₂ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ S.obj X₁) :
    P.trace X₂ (g ≫ S.map f) = P.trace X₁ (f ≫ g) := by
  simpa only [Category.id_comp, Category.comp_id, equiv_apply] using P.naturality_left f g (𝟙 X₂)

/-- Left nondegeneracy of the Serre trace: if `P.trace X (ψ ≫ φ) = 0` for all `ψ`, then `φ = 0`. -/
theorem eq_zero_of_forall_trace_comp_left (P : SerrePairing k S) {X Y : C} {φ : Y ⟶ S.obj X}
    (h : ∀ ψ : X ⟶ Y, P.trace X (ψ ≫ φ) = 0) : φ = 0 :=
  (P.equiv X Y).map_eq_zero_iff.mp (LinearMap.ext fun ψ ↦ by simp [h ψ])

/-- Extensionality of morphisms `Y ⟶ S.obj X` via the Serre trace pairing. -/
theorem hom_ext_left (P : SerrePairing k S) {X Y : C} {φ₁ φ₂ : Y ⟶ S.obj X}
    (h : ∀ ψ : X ⟶ Y, P.trace X (ψ ≫ φ₁) = P.trace X (ψ ≫ φ₂)) : φ₁ = φ₂ :=
  sub_eq_zero.mp <| P.eq_zero_of_forall_trace_comp_left fun ψ ↦ by
    rw [Preadditive.comp_sub, map_sub, h ψ, sub_self]

/-- Any endofunctor `S : C ⥤ C` admitting a `SerrePairing k S` is automatically additive. -/
theorem additive (P : SerrePairing k S) : S.Additive where
  map_add {X Y f₁ f₂} := P.hom_ext_left fun ψ ↦ by
    rw [P.trace_map_comm, Preadditive.add_comp, map_add, ← P.trace_map_comm f₁ ψ,
      ← P.trace_map_comm f₂ ψ, ← map_add, ← Preadditive.comp_add]

/-- Any endofunctor `S : C ⥤ C` admitting a `SerrePairing k S` is automatically `k`-linear. -/
theorem linear (P : SerrePairing k S) : have := P.additive; S.Linear k := by
  have := P.additive
  refine { map_smul := fun {X Y} f r ↦ P.hom_ext_left fun ψ ↦ ?_ }
  rw [P.trace_map_comm, Linear.smul_comp, map_smul, ← P.trace_map_comm f ψ, ← map_smul,
    ← Linear.comp_smul]

/-- Transfer of a Serre pairing across a natural isomorphism `e : S₁ ≅ S₂` of endofunctors. -/
def ofNatIso {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁) (e : S₁ ≅ S₂) : SerrePairing k S₂ where
  equiv X Y := (Linear.homCongr k (Iso.refl Y) (e.symm.app X)).trans (P₁.equiv X Y)
  naturality f g φ ψ := by
    have := P₁.additive; have := P₁.linear
    have : S₂.Additive := Functor.additive_of_iso e; have : S₂.Linear k := Functor.linear_of_iso k e
    dsimp only [LinearEquiv.trans_apply]
    rw [Linear.homCongr_apply, Linear.homCongr_apply, Iso.refl_inv, Iso.refl_inv, Iso.app_hom,
      Iso.app_hom, Iso.symm_hom, Category.id_comp, Category.id_comp]
    have h := P₁.naturality f g (φ ≫ e.inv.app _) ψ
    rw [Category.assoc, ← e.inv.naturality f] at h; simpa only [Category.assoc] using h
end SerrePairing
end SerrePairingSection
/-! ### Section 2: Serre pairing properties over a field & Yoneda uniqueness -/

namespace SerrePairing
section FieldProperties
variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {S : C ⥤ C}

/-- Right nondegeneracy of the Serre trace over a field `k`: if `P.trace X (ψ ≫ φ) = 0` for all
`φ : Y ⟶ S.obj X`, then `ψ = 0`. -/
theorem eq_zero_of_forall_trace_comp_right (P : SerrePairing k S) {X Y : C} {ψ : X ⟶ Y}
    (h : ∀ φ : Y ⟶ S.obj X, P.trace X (ψ ≫ φ) = 0) : ψ = 0 := by
  by_contra hne
  obtain ⟨ℓ, hℓ, _⟩ := Submodule.exists_le_ker_of_notMem (p := ⊥)
    (show ψ ∉ (⊥ : Submodule k (X ⟶ Y)) by simpa using hne)
  have heq : P.equiv X Y ((P.equiv X Y).symm ℓ) ψ = 0 := by
    simpa only [equiv_apply] using h ((P.equiv X Y).symm ℓ)
  rw [LinearEquiv.apply_symm_apply] at heq; exact hℓ heq

/-- Over a field `k`, any endofunctor `S : C ⥤ C` admitting a Serre pairing is faithful. -/
theorem faithful (P : SerrePairing k S) : S.Faithful where
  map_injective {X Y} f₁ f₂ hmap := by
    have := P.additive; rw [← sub_eq_zero]
    refine P.eq_zero_of_forall_trace_comp_right fun φ ↦ ?_
    rw [← P.trace_map_comm (f₁ - f₂) φ, S.map_sub, hmap, sub_self, Limits.comp_zero, map_zero]

/-- Over a field `k`, an object `X : C` is zero if and only if `S.obj X` is zero. -/
theorem isZero_iff (P : SerrePairing k S) (X : C) : IsZero (S.obj X) ↔ IsZero X := by
  have := P.additive; have := P.faithful
  refine ⟨fun hSX ↦ ?_, fun hX ↦ S.map_isZero hX⟩
  rw [IsZero.iff_id_eq_zero] at hSX ⊢
  exact S.map_injective (by rw [S.map_id, S.map_zero, hSX])

/-- Hom-dimension symmetry: on a Hom-finite `k`-linear category over a field `k`,
`dim_k Hom(Y, S X) = dim_k Hom(X, Y)`. -/
theorem finrank_hom_eq (P : SerrePairing k S) (X Y : C) [Module.Finite k (X ⟶ Y)] :
    have : Module.Finite k (Y ⟶ S.obj X) := Module.Finite.equiv (P.equiv X Y).symm
    Module.finrank k (Y ⟶ S.obj X) = Module.finrank k (X ⟶ Y) := by
  rw [(P.equiv X Y).finrank_eq, Subspace.dual_finrank_eq]
end FieldProperties
section YonedaUniqueness
variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁) (P₂ : SerrePairing k S₂)

/-- The canonical natural transformation `S₁ ⟶ S₂` intertwining `P₁` and `P₂`, with component at
`X` given by `(P₂.equiv X (S₁.obj X)).symm (P₁.trace X)`. -/
def intertwiningNatTrans : S₁ ⟶ S₂ where
  app X := (P₂.equiv X (S₁.obj X)).symm (P₁.trace X)
  naturality {X₁ X₂} f := by
    apply (P₂.equiv X₂ (S₁.obj X₁)).injective; ext ψ
    rw [P₂.naturality_right (S₁.map f), P₂.naturality_left f, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, P₁.trace_map_comm f ψ]

/-- Component formula for `SerrePairing.intertwiningNatTrans`. -/
@[grind =] lemma intertwiningNatTrans_app (X : C) :
    (P₁.intertwiningNatTrans P₂).app X = (P₂.equiv X (S₁.obj X)).symm (P₁.trace X) := rfl

/-- `P₁.intertwiningNatTrans P₂` intertwines `P₁` and `P₂` on every morphism `φ : Y ⟶ S₁.obj X`. -/
@[simp, grind =] theorem equiv_comp_intertwiningNatTrans (X Y : C) (φ : Y ⟶ S₁.obj X) :
    P₂.equiv X Y (φ ≫ (P₁.intertwiningNatTrans P₂).app X) = P₁.equiv X Y φ :=
  LinearMap.ext fun ψ ↦ by
    rw [P₂.naturality_right φ, intertwiningNatTrans_app, LinearEquiv.apply_symm_apply,
      P₁.equiv_apply]

/-- Uniqueness characterization: any natural transformation `θ : S₁ ⟶ S₂` intertwining `P₁` and
`P₂` equals `P₁.intertwiningNatTrans P₂`. -/
theorem eq_intertwiningNatTrans {θ : S₁ ⟶ S₂}
    (hθ : ∀ (X Y : C) (φ : Y ⟶ S₁.obj X), P₂.equiv X Y (φ ≫ θ.app X) = P₁.equiv X Y φ) :
    θ = P₁.intertwiningNatTrans P₂ := by
  ext X; apply (P₂.equiv X (S₁.obj X)).injective
  have h := hθ X (S₁.obj X) (𝟙 (S₁.obj X))
  rw [Category.id_comp, ← P₁.trace_def] at h
  rwa [intertwiningNatTrans_app, LinearEquiv.apply_symm_apply]

/-- Existence and uniqueness of a natural transformation intertwining two Serre pairings. -/
theorem unique_intertwining_natTrans :
    ∃! θ : S₁ ⟶ S₂, ∀ (X Y : C) (φ : Y ⟶ S₁.obj X),
      P₂.equiv X Y (φ ≫ θ.app X) = P₁.equiv X Y φ :=
  ⟨P₁.intertwiningNatTrans P₂, P₁.equiv_comp_intertwiningNatTrans P₂,
    fun _ hθ ↦ P₁.eq_intertwiningNatTrans P₂ hθ⟩

/-- The intertwining natural transformation of a Serre pairing with itself is the identity. -/
@[simp, grind =] lemma intertwiningNatTrans_self : P₁.intertwiningNatTrans P₁ = 𝟙 S₁ :=
  (P₁.eq_intertwiningNatTrans P₁ fun _ _ φ ↦ by rw [NatTrans.id_app, Category.comp_id]).symm

/-- Intertwining natural transformations compose transitively. -/
@[simp, grind =] lemma intertwiningNatTrans_comp {S₃ : C ⥤ C} (P₃ : SerrePairing k S₃) :
    P₁.intertwiningNatTrans P₂ ≫ P₂.intertwiningNatTrans P₃ = P₁.intertwiningNatTrans P₃ :=
  P₁.eq_intertwiningNatTrans P₃ fun _ _ φ ↦ by
    rw [NatTrans.comp_app, ← Category.assoc, P₂.equiv_comp_intertwiningNatTrans P₃,
      P₁.equiv_comp_intertwiningNatTrans P₂]

/-- **Yoneda uniqueness of Serre pairings**: any two Serre pairings `(S₁, P₁)` and `(S₂, P₂)` on
`C` are canonically naturally isomorphic via `S₁ ≅ S₂`. -/
def uniqueIso : S₁ ≅ S₂ :=
  { hom := P₁.intertwiningNatTrans P₂, inv := P₂.intertwiningNatTrans P₁
    hom_inv_id := by rw [intertwiningNatTrans_comp, intertwiningNatTrans_self]
    inv_hom_id := by rw [intertwiningNatTrans_comp, intertwiningNatTrans_self] }

/-- The forward morphism of `SerrePairing.uniqueIso` is `intertwiningNatTrans`. -/
@[grind =] lemma uniqueIso_hom : (P₁.uniqueIso P₂).hom = P₁.intertwiningNatTrans P₂ := rfl

/-- The inverse morphism of `SerrePairing.uniqueIso` is the reversed `intertwiningNatTrans`. -/
@[grind =] lemma uniqueIso_inv : (P₁.uniqueIso P₂).inv = P₂.intertwiningNatTrans P₁ := rfl

/-- Postcomposition with `(P₁.uniqueIso P₂).hom` intertwines `P₁` and `P₂`. -/
@[simp, grind =] lemma equiv_comp_uniqueIso_hom (X Y : C) (φ : Y ⟶ S₁.obj X) :
    P₂.equiv X Y (φ ≫ (P₁.uniqueIso P₂).hom.app X) = P₁.equiv X Y φ :=
  P₁.equiv_comp_intertwiningNatTrans P₂ X Y φ

/-- Postcomposition with `(P₁.uniqueIso P₂).inv` intertwines `P₂` and `P₁`. -/
@[simp, grind =] lemma equiv_comp_uniqueIso_inv (X Y : C) (φ : Y ⟶ S₂.obj X) :
    P₁.equiv X Y (φ ≫ (P₁.uniqueIso P₂).inv.app X) = P₂.equiv X Y φ :=
  P₂.equiv_comp_intertwiningNatTrans P₁ X Y φ
end YonedaUniqueness
end SerrePairing
/-! ### Section 3: Bridge to `CategoryTheory.SerreFunctor`, transport, and commutation -/

namespace SerreFunctor
variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- Every Bondal–Kapranov `SerreFunctor` induces a `SerrePairing` on its forward endofunctor
via `(S.homEquiv X Y).symm`. -/
def toSerrePairing (S : SerreFunctor k C) : SerrePairing k S.functor where
  equiv X Y := (S.homEquiv X Y).symm
  naturality {X₁ X₂ Y₁ Y₂} f g φ ψ := by
    rw [S.homEquiv_symm_apply, S.homEquiv_symm_apply, ← Category.assoc ψ g,
      ← Category.assoc (ψ ≫ g) φ, S.trace_comp_map]
    simp only [Category.assoc]

/-- The duality equivalence of `S.toSerrePairing` is `(S.homEquiv X Y).symm`. -/
@[simp, grind =] lemma toSerrePairing_equiv (S : SerreFunctor k C) (X Y : C) :
    S.toSerrePairing.equiv X Y = (S.homEquiv X Y).symm := rfl

/-- The trace functional of `S.toSerrePairing` agrees with `S.trace`. -/
@[simp, grind =] lemma toSerrePairing_trace (S : SerreFunctor k C) (X : C) :
    S.toSerrePairing.trace X = S.trace X := rfl

/-- Construct a Bondal–Kapranov `SerreFunctor` from an autoequivalence `e : C ≌ C` and a
`SerrePairing` on `e.functor`; additivity and `k`-linearity are deduced automatically from `P`. -/
def ofEquivalencePairing (e : C ≌ C) (P : SerrePairing k e.functor) : SerreFunctor k C where
  toEquivalence := e
  functor_additive := P.additive
  functor_linear := P.linear
  homEquiv X Y := (P.equiv X Y).symm
  homEquiv_naturality_left {X' X} f Y φ := by
    apply (P.equiv X Y).injective
    ext ψ
    rw [LinearEquiv.apply_symm_apply, P.naturality_left f, LinearEquiv.apply_symm_apply]
    rfl
  homEquiv_naturality_right X {Y Y'} g ψ := by
    apply (P.equiv X Y).injective
    ext φ
    rw [LinearEquiv.apply_symm_apply, P.naturality_right g, LinearEquiv.apply_symm_apply]
    rfl

/-- The underlying equivalence of `ofEquivalencePairing e P` is `e`. -/
@[simp, grind =] lemma ofEquivalencePairing_toEquivalence (e : C ≌ C)
    (P : SerrePairing k e.functor) : (ofEquivalencePairing e P).toEquivalence = e := rfl

/-- The forward functor of `ofEquivalencePairing e P` is `e.functor`. -/
@[simp, grind =] lemma ofEquivalencePairing_functor (e : C ≌ C)
    (P : SerrePairing k e.functor) : (ofEquivalencePairing e P).functor = e.functor := rfl

/-- The Hom-duality equivalence of `ofEquivalencePairing e P` is `(P.equiv X Y).symm`. -/
@[simp, grind =] lemma ofEquivalencePairing_homEquiv (e : C ≌ C) (P : SerrePairing k e.functor)
    (X Y : C) : (ofEquivalencePairing e P).homEquiv X Y = (P.equiv X Y).symm := rfl

/-- Recovering the `SerrePairing` from `ofEquivalencePairing e P` yields `P`. -/
@[simp, grind =] lemma ofEquivalencePairing_toSerrePairing (e : C ≌ C)
    (P : SerrePairing k e.functor) : (ofEquivalencePairing e P).toSerrePairing = P := by
  ext X Y φ ψ; rfl

/-- The trace functional of `ofEquivalencePairing e P` agrees with `P.trace`. -/
@[simp, grind =] lemma ofEquivalencePairing_trace (e : C ≌ C) (P : SerrePairing k e.functor)
    (X : C) : (ofEquivalencePairing e P).trace X = P.trace X := rfl
end SerreFunctor

section EquivalenceTransport
variable {k : Type u} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]

/-- `k`-linear adjunction isomorphism `(Y ⟶ e.inverse.obj Z) ≃ₗ[k] (e.functor.obj Y ⟶ Z)`. -/
def Equivalence.homInverseLinearEquiv (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor] (Y : C) (Z : D) :
    (Y ⟶ e.inverse.obj Z) ≃ₗ[k] (e.functor.obj Y ⟶ Z) :=
  { toFun := fun φ ↦ e.functor.map φ ≫ e.counit.app Z
    invFun := fun ψ ↦ e.unit.app Y ≫ e.inverse.map ψ, left_inv := fun _ ↦ by simp
    right_inv := fun _ ↦ by simp
    map_add' := fun _ _ ↦ by rw [e.functor.map_add, Preadditive.add_comp]
    map_smul' := fun _ _ ↦ by rw [e.functor.map_smul, Linear.smul_comp, RingHom.id_apply] }

/-- Forward evaluation of `Equivalence.homInverseLinearEquiv`. -/
@[simp, grind =] lemma Equivalence.homInverseLinearEquiv_apply (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor] (Y : C) (Z : D) (φ) :
    e.homInverseLinearEquiv (k := k) Y Z φ = e.functor.map φ ≫ e.counit.app Z := rfl

/-- Inverse evaluation of `Equivalence.homInverseLinearEquiv`. -/
@[simp, grind =] lemma Equivalence.homInverseLinearEquiv_symm_apply (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor] (Y : C) (Z : D) (ψ) :
    (e.homInverseLinearEquiv (k := k) Y Z).symm ψ = e.unit.app Y ≫ e.inverse.map ψ := rfl

/-- Transport of a `SerrePairing` on `S_D : D ⥤ D` across a `k`-linear equivalence `e : C ≌ D`
to `(e.functor ⋙ S_D) ⋙ e.inverse`. -/
noncomputable def SerrePairing.transport (e : C ≌ D) [Functor.Additive e.functor]
    [Functor.Linear k e.functor] {S_D : D ⥤ D} (P_D : SerrePairing k S_D) :
    SerrePairing k ((e.functor ⋙ S_D) ⋙ e.inverse) where
  equiv X Y :=
    (e.homInverseLinearEquiv (k := k) Y (S_D.obj (e.functor.obj X))).trans
      ((P_D.equiv (e.functor.obj X) (e.functor.obj Y)).trans
        (e.functor.homLinearEquiv k X Y).dualMap)
  naturality {X₁ X₂ Y₁ Y₂} f g φ ψ := by
    dsimp [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    simp only [e.functor.map_comp, Category.assoc]
    have hcounit : e.functor.map (e.inverse.map (S_D.map (e.functor.map f))) ≫
        e.counit.app (S_D.obj (e.functor.obj X₂)) =
        e.counit.app (S_D.obj (e.functor.obj X₁)) ≫ S_D.map (e.functor.map f) :=
      e.counit.naturality (S_D.map (e.functor.map f))
    rw [hcounit]
    simpa only [Functor.homLinearEquiv_apply, e.functor.map_comp, Category.assoc,
      P_D.equiv_apply] using
      P_D.naturality (e.functor.map f) (e.functor.map g)
        (e.functor.map φ ≫ e.counit.app (S_D.obj (e.functor.obj X₁))) (e.functor.map ψ)

/-- Transport of a Bondal–Kapranov `SerreFunctor` along a `k`-linear equivalence `e : C ≌ D`. -/
noncomputable def SerreFunctor.transport (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor]
    (S_D : SerreFunctor k D) : SerreFunctor k C :=
  SerreFunctor.ofEquivalencePairing ((e.trans S_D.toEquivalence).trans e.symm)
    (S_D.toSerrePairing.transport e)

/-- The underlying functor of `S_D.transport e` is `(e.functor ⋙ S_D.functor) ⋙ e.inverse`. -/
@[simp, grind =]
lemma SerreFunctor.transport_functor (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor]
    (S_D : SerreFunctor k D) :
    (S_D.transport e).functor = (e.functor ⋙ S_D.functor) ⋙ e.inverse := rfl

/-- Canonical natural isomorphism `S_C.functor ⋙ e.functor ≅ e.functor ⋙ S_D.functor` commuting
any `k`-linear equivalence `e : C ≌ D` with Serre functors on `C` and `D`. -/
noncomputable def SerreFunctor.commIso (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor]
    (S_C : SerreFunctor k C) (S_D : SerreFunctor k D) :
    S_C.functor ⋙ e.functor ≅ e.functor ⋙ S_D.functor :=
  Functor.isoWhiskerRight (S_C.uniqueIso (S_D.transport e)) e.functor ≪≫
    Functor.associator (e.functor ⋙ S_D.functor) e.inverse e.functor ≪≫
    Functor.isoWhiskerLeft (e.functor ⋙ S_D.functor) e.counitIso ≪≫
    Functor.rightUnitor (e.functor ⋙ S_D.functor)

/-- Iterates of endofunctors inherit a canonical commutation isomorphism
`iter F m ⋙ G ≅ G ⋙ iter H m` from a base commutation isomorphism `γ : F ⋙ G ≅ G ⋙ H`. -/
def Functor.iterCommIso {C' D' : Type*} [Category* C'] [Category* D']
    {F : C' ⥤ C'} {H : D' ⥤ D'} {G : C' ⥤ D'} (γ : F ⋙ G ≅ G ⋙ H) :
    ∀ m : ℕ, iter F m ⋙ G ≅ G ⋙ iter H m
  | 0 => G.leftUnitor ≪≫ G.rightUnitor.symm
  | m + 1 => Functor.associator (iter F m) F G ≪≫ Functor.isoWhiskerLeft (iter F m) γ ≪≫
      (Functor.associator (iter F m) G H).symm ≪≫ Functor.isoWhiskerRight (iterCommIso γ m) H ≪≫
      Functor.associator G (iter H m) H

/-- The degree-`0` component of `Functor.iterCommIso γ` is the identity. -/
@[simp, grind =] lemma Functor.iterCommIso_zero_hom_app {C' D' : Type*} [Category* C']
    [Category* D'] {F : C' ⥤ C'} {H : D' ⥤ D'} {G : C' ⥤ D'} (γ : F ⋙ G ≅ G ⋙ H) (X : C') :
    (Functor.iterCommIso γ 0).hom.app X = 𝟙 (G.obj X) := Category.comp_id (𝟙 (G.obj X))

/-- Recursive component formula for `Functor.iterCommIso γ (m + 1)`. -/
@[simp, grind =] lemma Functor.iterCommIso_succ_hom_app {C' D' : Type*} [Category* C']
    [Category* D'] {F : C' ⥤ C'} {H : D' ⥤ D'} {G : C' ⥤ D'} (γ : F ⋙ G ≅ G ⋙ H) (m : ℕ) (X : C') :
    (Functor.iterCommIso γ (m + 1)).hom.app X =
      γ.hom.app ((iter F m).obj X) ≫ H.map ((Functor.iterCommIso γ m).hom.app X) := by
  simp [Functor.iterCommIso]

/-- Iterated Serre functor commutation `iter S_C.functor m ⋙ e.functor ≅ e.functor ⋙
iter S_D.functor m` for every `m : ℕ`, built on `PaperLib.CategoryTheory.Functor.iter`. -/
noncomputable def SerreFunctor.iterCommIso (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor]
    (S_C : SerreFunctor k C) (S_D : SerreFunctor k D) (m : ℕ) :
    iter S_C.functor m ⋙ e.functor ≅ e.functor ⋙ iter S_D.functor m :=
  Functor.iterCommIso (S_C.commIso e S_D) m

/-- Definitional unfolding of `SerreFunctor.iterCommIso` via `Functor.iterCommIso`. -/
lemma SerreFunctor.iterCommIso_def (e : C ≌ D)
    [Functor.Additive e.functor] [Functor.Linear k e.functor]
    (S_C : SerreFunctor k C) (S_D : SerreFunctor k D) (m : ℕ) :
    S_C.iterCommIso e S_D m = Functor.iterCommIso (S_C.commIso e S_D) m := rfl

/-- Canonical shift commutation `S.functor ⋙ shiftFunctor C n ≅ shiftFunctor C n ⋙ S.functor`
for any `k`-linear additive `ℤ`-shift on `C`. -/
noncomputable def SerreFunctor.shiftCommIso [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (S : SerreFunctor k C) (n : ℤ) :
    S.functor ⋙ shiftFunctor C n ≅ shiftFunctor C n ⋙ S.functor :=
  have : (shiftEquiv C n).functor.Additive := inferInstanceAs (shiftFunctor C n).Additive
  have : (shiftEquiv C n).functor.Linear k := inferInstanceAs ((shiftFunctor C n).Linear k)
  S.commIso (shiftEquiv C n) S
end EquivalenceTransport
/-! ### Section 4: Categorical Serre dimension and canonical twist order invariance -/

/-- Iterated shift-twist decomposition: if `S ≅ T ⋙ shiftFunctor C d` and `T` commutes up to
isomorphism with `shiftFunctor C d`, then `iter S m ≅ iter T m ⋙ shiftFunctor C ((m : ℤ) * d)`
for every `m : ℕ`. -/
noncomputable def Functor.iterShiftTwistIso {C : Type*} [Category* C] [HasShift C ℤ]
    {S T : C ⥤ C} {d : ℤ} (eS : S ≅ T ⋙ shiftFunctor C d)
    (cT : shiftFunctor C d ⋙ T ≅ T ⋙ shiftFunctor C d) :
    ∀ m : ℕ, iter S m ≅ iter T m ⋙ shiftFunctor C ((m : ℤ) * d)
  | 0 =>
      (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerLeft (iter T 0)
        ((shiftFunctorZero C ℤ).symm ≪≫ eqToIso (by simp))
  | m + 1 =>
      have hsucc : ((m + 1 : ℕ) : ℤ) * d = (m : ℤ) * d + d := by push_cast; ring
      have hcTm : shiftFunctor C ((m : ℤ) * d) ⋙ T ≅ T ⋙ shiftFunctor C ((m : ℤ) * d) :=
        Functor.isoWhiskerRight (shiftFunctorIterIso C d m).symm T ≪≫ Functor.iterCommIso cT m ≪≫
          Functor.isoWhiskerLeft T (shiftFunctorIterIso C d m)
      Functor.isoWhiskerRight (iterShiftTwistIso eS cT m) S ≪≫ Functor.isoWhiskerLeft _ eS ≪≫
        (Functor.associator _ T (shiftFunctor C d)).symm ≪≫
        Functor.isoWhiskerRight (Functor.associator (iter T m) (shiftFunctor C ((m : ℤ) * d)) T ≪≫
          Functor.isoWhiskerLeft (iter T m) hcTm ≪≫
          (Functor.associator (iter T m) T (shiftFunctor C ((m : ℤ) * d))).symm)
          (shiftFunctor C d) ≪≫
        Functor.associator (iter T (m + 1)) (shiftFunctor C ((m : ℤ) * d)) (shiftFunctor C d) ≪≫
        Functor.isoWhiskerLeft (iter T (m + 1))
          (shiftFunctorAdd' C ((m : ℤ) * d) d (((m + 1 : ℕ) : ℤ) * d) hsucc.symm).symm

/-- Iterates of a `t`-exact endofunctor preserve the heart `t.heart`. -/
private lemma Triangulated.TStructure.iter_mem_heart {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (T : C ⥤ C) [Functor.CommShift T ℤ] [Functor.IsTriangulated T]
    [Functor.TExact T t t] {E : C} (hE : t.heart E) : ∀ m : ℕ, t.heart ((iter T m).obj E)
  | 0 => hE
  | m + 1 => by
      rw [t.mem_heart_iff]
      have hm := (t.mem_heart_iff ((iter T m).obj E)).mp (t.iter_mem_heart T hE m)
      have : t.IsLE ((iter T m).obj E) 0 := hm.1; have : t.IsGE ((iter T m).obj E) 0 := hm.2
      exact ⟨T.isLE_obj t t ((iter T m).obj E) 0, T.isGE_obj t t ((iter T m).obj E) 0⟩

/-- Iterates of a faithful additive endofunctor preserve non-zero objects. -/
private lemma Functor.not_isZero_iter_obj {C : Type*} [Category* C] [Preadditive C]
    (T : C ⥤ C) [Functor.Additive T] [Functor.Faithful T] {E : C} (hE : ¬ IsZero E) :
    ∀ m : ℕ, ¬ IsZero ((iter T m).obj E)
  | 0 => hE
  | m + 1 => fun hZ ↦ not_isZero_iter_obj T hE m <| (IsZero.iff_id_eq_zero _).mpr <|
      T.map_injective <| by rw [T.map_id, T.map_zero]; exact (IsZero.iff_id_eq_zero _).mp hZ

namespace Triangulated
/-- **Categorical Serre dimension invariance**: if `S_C ≅ T_C ⋙ ⟦d_C⟧` and `S_D ≅ T_D ⋙ ⟦d_D⟧`
with `T_C` faithful `t_C`-exact, `T_D` `t_D`-exact, `Φ : C ⥤ D` faithful additive shift-commuting
of `t`-amplitude `[a, b]` intertwining `S_C` and `S_D`, and `∃ E₀ ∈ t_C.heart, ¬ IsZero E₀`, then
`d_C = d_D`. -/
theorem serre_dim_eq_of_bounded_tAmplitude
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (t_C : TStructure C) (t_D : TStructure D)
    {S_C T_C : C ⥤ C} {S_D T_D : D ⥤ D} {d_C d_D a b : ℤ}
    [Functor.Additive T_C] [Functor.Faithful T_C] [Functor.CommShift T_C ℤ]
    [Functor.IsTriangulated T_C] [Functor.TExact T_C t_C t_C]
    [Functor.CommShift T_D ℤ] [Functor.IsTriangulated T_D] [Functor.TExact T_D t_D t_D]
    (eS_C : S_C ≅ T_C ⋙ shiftFunctor C d_C) (eS_D : S_D ≅ T_D ⋙ shiftFunctor D d_D)
    (Φ : C ⥤ D) [Functor.Additive Φ] [Functor.Faithful Φ] [Functor.CommShift Φ ℤ]
    (γ_S : S_C ⋙ Φ ≅ Φ ⋙ S_D)
    (hGE : ∀ X : C, t_C.IsGE X 0 → t_D.IsGE (Φ.obj X) a)
    (hLE : ∀ X : C, t_C.IsLE X 0 → t_D.IsLE (Φ.obj X) b)
    (hHeart : ∃ E₀ : C, t_C.heart E₀ ∧ ¬ IsZero E₀) : d_C = d_D := by
  obtain ⟨E₀, hE₀_heart, hE₀_nz⟩ := hHeart
  by_contra hne
  let m : ℕ := (b - a).natAbs + 1
  let isoL : (iter S_C m ⋙ Φ).obj E₀ ≅ ((Φ.obj ((iter T_C m).obj E₀))⟦(m : ℤ) * d_C⟧) :=
    Φ.mapIso ((Functor.iterShiftTwistIso eS_C (T_C.commShiftIso d_C) m).app E₀) ≪≫
      (Φ.commShiftIso ((m : ℤ) * d_C)).app ((iter T_C m).obj E₀)
  let isoAll : ((Φ.obj ((iter T_C m).obj E₀))⟦(m : ℤ) * d_C⟧) ≅
      (((iter T_D m).obj (Φ.obj E₀))⟦(m : ℤ) * d_D⟧) :=
    isoL.symm ≪≫ (_root_.CategoryTheory.Functor.iterCommIso γ_S m).app E₀ ≪≫
      (Functor.iterShiftTwistIso eS_D (T_D.commShiftIso d_D) m).app (Φ.obj E₀)
  have hTm := (t_C.mem_heart_iff _).mp (t_C.iter_mem_heart T_C hE₀_heart m)
  have : t_D.IsGE (Φ.obj ((iter T_C m).obj E₀)) a := hGE _ hTm.2
  have : t_D.IsLE (Φ.obj ((iter T_C m).obj E₀)) b := hLE _ hTm.1
  have hL_ge := t_D.isGE_shift (Φ.obj ((iter T_C m).obj E₀)) a ((m : ℤ) * d_C)
    (a - (m : ℤ) * d_C) (by ring)
  have hL_le := t_D.isLE_shift (Φ.obj ((iter T_C m).obj E₀)) b ((m : ℤ) * d_C)
    (b - (m : ℤ) * d_C) (by ring)
  have hTD (r : ℕ) :
      t_D.IsGE ((iter T_D r).obj (Φ.obj E₀)) a ∧ t_D.IsLE ((iter T_D r).obj (Φ.obj E₀)) b := by
    induction r with
    | zero => exact ⟨hGE E₀ ((t_C.mem_heart_iff E₀).mp hE₀_heart).2,
        hLE E₀ ((t_C.mem_heart_iff E₀).mp hE₀_heart).1⟩
    | succ r ih =>
      have := ih.1; have := ih.2; exact ⟨T_D.isGE_obj t_D t_D _ a, T_D.isLE_obj t_D t_D _ b⟩
  have := (hTD m).1; have := (hTD m).2
  have := t_D.isGE_shift ((iter T_D m).obj (Φ.obj E₀)) a ((m : ℤ) * d_D)
    (a - (m : ℤ) * d_D) (by ring)
  have := t_D.isLE_shift ((iter T_D m).obj (Φ.obj E₀)) b ((m : ℤ) * d_D)
    (b - (m : ℤ) * d_D) (by ring)
  have hR_ge : t_D.IsGE ((Φ.obj ((iter T_C m).obj E₀))⟦(m : ℤ) * d_C⟧) (a - (m : ℤ) * d_D) :=
    t_D.isGE_of_iso isoAll.symm _
  have hR_le : t_D.IsLE ((Φ.obj ((iter T_C m).obj E₀))⟦(m : ℤ) * d_C⟧) (b - (m : ℤ) * d_D) :=
    t_D.isLE_of_iso isoAll.symm _
  have hΦTm_nz : ¬ IsZero ((Φ.obj ((iter T_C m).obj E₀))⟦(m : ℤ) * d_C⟧) := fun hZ ↦ by
    have hZ0 : IsZero (Φ.obj ((iter T_C m).obj E₀)) :=
      ((shiftEquiv D ((m : ℤ) * d_C)).unitIso.app (Φ.obj ((iter T_C m).obj E₀))).isZero_iff.mpr
        (Functor.map_isZero (shiftFunctor D (-((m : ℤ) * d_C))) hZ)
    refine Functor.not_isZero_iter_obj T_C hE₀_nz m ((IsZero.iff_id_eq_zero _).mpr ?_)
    exact Φ.map_injective (by rw [Φ.map_id, Φ.map_zero, (IsZero.iff_id_eq_zero _).mp hZ0])
  have hgap : ∀ {x y : ℤ}, x < y → b - (m : ℤ) * y < a - (m : ℤ) * x := fun {x y} hxy ↦ by
    have hm_def : (m : ℤ) = (b - a).natAbs + 1 := by omega
    have hprod : (m : ℤ) * (y - x) ≥ (m : ℤ) * 1 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hsub : (m : ℤ) * (y - x) = (m : ℤ) * y - (m : ℤ) * x := mul_sub _ _ _
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hΦTm_nz (@TStructure.isZero _ _ _ _ _ _ _ t_D _ _ _ (hgap hlt) hR_le hL_ge)
  · exact hΦTm_nz (@TStructure.isZero _ _ _ _ _ _ _ t_D _ _ _ (hgap hgt) hL_le hR_ge)

/-- **Canonical twist commutation**: cancelling `⟦d⟧` from `S_C ≅ T_C ⋙ ⟦d⟧`, `S_D ≅ T_D ⋙ ⟦d⟧`,
and `S_C ⋙ Φ ≅ Φ ⋙ S_D` yields `T_C ⋙ Φ ≅ Φ ⋙ T_D`. -/
noncomputable def canonicalTwistCommIso
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    {S_C T_C : C ⥤ C} {S_D T_D : D ⥤ D} {d : ℤ}
    (eS_C : S_C ≅ T_C ⋙ shiftFunctor C d) (eS_D : S_D ≅ T_D ⋙ shiftFunctor D d)
    (Φ : C ⥤ D) [Functor.CommShift Φ ℤ] (γ_S : S_C ⋙ Φ ≅ Φ ⋙ S_D) : T_C ⋙ Φ ≅ Φ ⋙ T_D :=
  let hShifted : (T_C ⋙ Φ) ⋙ shiftFunctor D d ≅ (Φ ⋙ T_D) ⋙ shiftFunctor D d :=
    Functor.associator T_C Φ (shiftFunctor D d) ≪≫
      Functor.isoWhiskerLeft T_C (Φ.commShiftIso d).symm ≪≫
      (Functor.associator T_C (shiftFunctor C d) Φ).symm ≪≫ Functor.isoWhiskerRight eS_C.symm Φ ≪≫
      γ_S ≪≫ Functor.isoWhiskerLeft Φ eS_D ≪≫ (Functor.associator Φ T_D (shiftFunctor D d)).symm
  (Functor.rightUnitor (T_C ⋙ Φ)).symm ≪≫
    Functor.isoWhiskerLeft (T_C ⋙ Φ) (shiftEquiv D d).unitIso ≪≫
    (Functor.associator (T_C ⋙ Φ) (shiftFunctor D d) (shiftFunctor D (-d))).symm ≪≫
    Functor.isoWhiskerRight hShifted (shiftFunctor D (-d)) ≪≫
    Functor.associator (Φ ⋙ T_D) (shiftFunctor D d) (shiftFunctor D (-d)) ≪≫
    Functor.isoWhiskerLeft (Φ ⋙ T_D) (shiftEquiv D d).unitIso.symm ≪≫
    Functor.rightUnitor (Φ ⋙ T_D)

/-- **Canonical twist order invariance**: under `T_C ⋙ e.functor ≅ e.functor ⋙ T_D` for `e : C ≌ D`,
`Nonempty (iter T_C m ≅ 𝟭 C) ↔ Nonempty (iter T_D m ≅ 𝟭 D)` for all `m : ℕ`. -/
theorem nonempty_iter_iso_id_iff {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) {T_C : C ⥤ C} {T_D : D ⥤ D}
    (γ_T : T_C ⋙ e.functor ≅ e.functor ⋙ T_D) (m : ℕ) :
    Nonempty (iter T_C m ≅ 𝟭 C) ↔ Nonempty (iter T_D m ≅ 𝟭 D) := by
  let γ_m := _root_.CategoryTheory.Functor.iterCommIso γ_T m
  refine ⟨fun ⟨hC⟩ ↦ ⟨(Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso.symm (iter T_D m) ≪≫
      Functor.associator e.inverse e.functor (iter T_D m) ≪≫
      Functor.isoWhiskerLeft e.inverse (γ_m.symm ≪≫ Functor.isoWhiskerRight hC e.functor ≪≫
        e.functor.leftUnitor ≪≫ e.functor.rightUnitor.symm) ≪≫
      (Functor.associator e.inverse e.functor (𝟭 D)).symm ≪≫
      Functor.isoWhiskerRight e.counitIso (𝟭 D) ≪≫ Functor.leftUnitor (𝟭 D)⟩,
    fun ⟨hD⟩ ↦ ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft (iter T_C m) e.unitIso ≪≫
      (Functor.associator (iter T_C m) e.functor e.inverse).symm ≪≫
      Functor.isoWhiskerRight (γ_m ≪≫ Functor.isoWhiskerLeft e.functor hD ≪≫
        e.functor.rightUnitor ≪≫ e.functor.leftUnitor.symm) e.inverse ≪≫
      Functor.associator (𝟭 C) e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft (𝟭 C) e.unitIso.symm ≪≫ Functor.rightUnitor (𝟭 C)⟩⟩
end Triangulated
end CategoryTheory
end

/-! ### Section 5: Concrete `[Nontrivial]` witness on `DerivedCategory.Bounded (FGModuleCat k)` -/

section BoundedDerivedFGModHelpers
open CategoryTheory Limits Pretriangulated Triangulated
universe w u
variable (k : Type u) [Field k]
private lemma isIso_quotient_map_of_quasiIso {K L : CochainComplex (FGModuleCat.{u} k) ℤ}
    (bK bL : ℤ) [K.IsStrictlyLE bK] [L.IsStrictlyLE bL] (φ : K ⟶ L) [QuasiIso φ] :
    IsIso ((HomotopyCategory.quotient _ (.up ℤ)).map φ) := by
  have : ∀ n : ℤ, Projective (K.X n) := fun _ ↦ FGModuleCat.projective k _
  have : ∀ n : ℤ, Projective (L.X n) := fun _ ↦ FGModuleCat.projective k _
  have : K.IsKProjective := CochainComplex.isKProjective_of_projective K bK
  have : L.IsKProjective := CochainComplex.isKProjective_of_projective L bL
  have h := (CochainComplex.IsKProjective.quasiIso_iff φ).mp inferInstance
  rw [← HomotopyCategory.inverseImage_quotient_isomorphisms] at h
  exact (MorphismProperty.isomorphisms.iff _).mp h

private def isGradedBounded : ObjectProperty (CochainComplex (FGModuleCat.{u} k) ℤ) :=
  fun K ↦ CochainComplex.bounded (FGModuleCat.{u} k) K ∧ ∀ i j : ℤ, K.d i j = 0

private noncomputable def gradedToKb :
    ObjectProperty.FullSubcategory (isGradedBounded k) ⥤
      TauCeti.HomotopyCategory.Bounded (FGModuleCat.{u} k) :=
  (TauCeti.HomotopyCategory.bounded (FGModuleCat.{u} k)).lift
    ((isGradedBounded k).ι ⋙ HomotopyCategory.quotient _ (.up ℤ))
    fun K ↦ (TauCeti.HomotopyCategory.bounded_quotient_obj_iff _).mpr K.property.1

private instance : (gradedToKb k).Additive :=
  ⟨ObjectProperty.hom_ext _ ((HomotopyCategory.quotient _ (.up ℤ)).map_add)⟩

private instance : (gradedToKb k).Linear k :=
  ⟨fun f r ↦ ObjectProperty.hom_ext _ ((HomotopyCategory.quotient _ (.up ℤ)).map_smul r f.hom)⟩

private instance : (gradedToKb k).Faithful where
  map_injective {K L} f g hfg := by
    have hq := (TauCeti.HomotopyCategory.Bounded.ι _).congr_map hfg
    have H := HomotopyCategory.homotopyOfEq _ _ hq
    refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i ↦ ?_)
    have hi := H.comm i
    rw [dNext_eq H.hom (by simp : (ComplexShape.up ℤ).Rel i (i + 1)),
      prevD_eq H.hom (by simp : (ComplexShape.up ℤ).Rel (i - 1) i),
      show ((isGradedBounded k).ι.obj K).d i (i + 1) = 0 from K.property.2 i (i + 1),
      show ((isGradedBounded k).ι.obj L).d (i - 1) i = 0 from L.property.2 (i - 1) i] at hi
    simpa using hi

private instance : (gradedToKb k).Full :=
  ⟨fun φ ↦ let ⟨h, hh⟩ := (HomotopyCategory.quotient _ (.up ℤ)).map_surjective φ.hom
    ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh⟩⟩

private instance : (gradedToKb k).EssSurj where
  mem_essImage X := by
    obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ X.rep).mp X.bounded_rep
    let K := X.rep
    let G : CochainComplex (FGModuleCat.{u} k) ℤ :=
      HomologicalComplex.graded (.up ℤ) (fun i ↦ K.homology i)
    have hZ_hom (i : ℤ) (hZ : IsZero (K.X i)) : IsZero (K.homology i) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (K.homologyπ i), Limits.comp_zero, Category.comp_id]
      have hc : IsZero (K.cycles i) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_mono (K.iCycles i), Category.id_comp, Limits.zero_comp]
        exact hZ.eq_of_tgt _ 0
      exact hc.eq_of_src _ 0
    have : G.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).mpr
      fun i hi ↦ hZ_hom i (K.isZero_of_isStrictlyGE a i hi)
    have : G.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr
      fun i hi ↦ hZ_hom i (K.isZero_of_isStrictlyLE b i hi)
    have : ∀ n : ℤ, Projective (K.homology n) := fun _ ↦ FGModuleCat.projective k _
    let s (i : ℤ) : K.homology i ⟶ K.cycles i := Projective.factorThru (𝟙 _) (K.homologyπ i)
    have : QuasiIso (K.fromGraded s) := HomologicalComplex.quasiIso_fromGraded K s fun i ↦ by
      dsimp [s]; rw [Projective.factorThru_comp]; infer_instance
    have hIso := isIso_quotient_map_of_quasiIso k b b (K.fromGraded s)
    exact ⟨⟨G, (CochainComplex.bounded_iff _ _).mpr ⟨a, b, inferInstance, inferInstance⟩,
      fun _ _ ↦ rfl⟩, ⟨(TauCeti.HomotopyCategory.Bounded.fullyFaithfulι _).preimageIso
      (@asIso _ _ _ _ _ hIso ≪≫ eqToIso X.quotient_obj_rep)⟩⟩

private instance : (gradedToKb k).IsEquivalence := {}

private noncomputable def gradedTrace
    (K : ObjectProperty.FullSubcategory (isGradedBounded k)) : Module.Dual k (K ⟶ K) :=
  let hb := (CochainComplex.bounded_iff _ K.obj).mp K.property.1
  { toFun := fun f ↦ ∑ i ∈ Finset.Icc hb.choose hb.choose_spec.choose,
      LinearMap.trace k (K.obj.X i) (f.hom.f i).hom.hom
    map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }

private lemma gradedTrace_eq_sum (K : ObjectProperty.FullSubcategory (isGradedBounded k))
    (f : K ⟶ K) (a b : ℤ) [K.obj.IsStrictlyGE a] [K.obj.IsStrictlyLE b] :
    gradedTrace k K f =
      ∑ i ∈ Finset.Icc a b, LinearMap.trace k (K.obj.X i) (f.hom.f i).hom.hom := by
  dsimp [gradedTrace]
  set hb := (CochainComplex.bounded_iff _ K.obj).mp K.property.1
  let a₀ := hb.choose; let b₀ := hb.choose_spec.choose
  have : K.obj.IsStrictlyGE a₀ := hb.choose_spec.choose_spec.1
  have : K.obj.IsStrictlyLE b₀ := hb.choose_spec.choose_spec.2
  have hzero : ∀ {c d : ℤ} [K.obj.IsStrictlyGE c] [K.obj.IsStrictlyLE d] {i : ℤ},
      i ∉ Finset.Icc c d → LinearMap.trace k (K.obj.X i) (f.hom.f i).hom.hom = 0 := by
    intro c d _ _ i hi; rw [(K.obj.isZero_X_of_notMem_Icc c d hi).eq_of_src (f.hom.f i) 0]; simp
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (min_le_left a₀ a) (le_max_left b₀ b))
    fun _ _ hi ↦ hzero hi).trans
    (Finset.sum_subset (Finset.Icc_subset_Icc (min_le_right a₀ a) (le_max_right b₀ b))
      fun _ _ hi ↦ hzero hi).symm

private noncomputable def gradedHomPiEquiv
    (K L : ObjectProperty.FullSubcategory (isGradedBounded k)) (a b : ℤ)
    [K.obj.IsStrictlyGE a] [K.obj.IsStrictlyLE b] :
    (K ⟶ L) ≃ₗ[k] (∀ i : Finset.Icc a b, K.obj.X i.1 ⟶ L.obj.X i.1) := by
  classical
  refine
    { toFun := fun φ i ↦ φ.hom.f i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun fam ↦ ObjectProperty.homMk
        { f := fun i ↦ if hi : i ∈ Finset.Icc a b then fam ⟨i, hi⟩ else 0
          comm' := fun i j _ ↦ by simp [K.property.2 i j, L.property.2 i j] }
      left_inv := fun φ ↦ ObjectProperty.hom_ext _ <| HomologicalComplex.hom_ext _ _ fun i ↦ by
        dsimp; split_ifs with hi
        · rfl
        · exact (K.obj.isZero_X_of_notMem_Icc a b hi).eq_of_src _ _
      right_inv := fun fam ↦ funext fun ⟨i, hi⟩ ↦ by
        change (if h : i ∈ Finset.Icc a b then fam ⟨i, h⟩ else 0) = fam ⟨i, hi⟩; split_ifs; rfl }

private lemma exists_joint_bounds (K L : ObjectProperty.FullSubcategory (isGradedBounded k)) :
    ∃ a b : ℤ, K.obj.IsStrictlyGE a ∧ K.obj.IsStrictlyLE b ∧
      L.obj.IsStrictlyGE a ∧ L.obj.IsStrictlyLE b := by
  obtain ⟨a₁, b₁, _, _⟩ := (CochainComplex.bounded_iff _ K.obj).mp K.property.1
  obtain ⟨a₂, b₂, _, _⟩ := (CochainComplex.bounded_iff _ L.obj).mp L.property.1
  exact ⟨min a₁ a₂, max b₁ b₂, K.obj.isStrictlyGE_of_ge _ a₁ (min_le_left _ _),
    K.obj.isStrictlyLE_of_le b₁ _ (le_max_left _ _),
    L.obj.isStrictlyGE_of_ge _ a₂ (min_le_right _ _),
    L.obj.isStrictlyLE_of_le b₂ _ (le_max_right _ _)⟩

private noncomputable def gradedSerrePairing :
    SerrePairing k (𝟭 (ObjectProperty.FullSubcategory (isGradedBounded k))) := by
  classical
  refine { equiv := fun K L ↦ ?_, naturality := fun {K₁ K₂ L₁ L₂} f g φ ψ ↦ ?_ }
  · let toDual := LinearMap.mk₂ k (fun (φ : L ⟶ K) (ψ : K ⟶ L) ↦ gradedTrace k K (ψ ≫ φ))
      (fun _ _ _ ↦ by rw [Preadditive.comp_add, map_add])
      (fun _ _ _ ↦ by rw [Linear.comp_smul, map_smul, smul_eq_mul])
      (fun _ _ _ ↦ by rw [Preadditive.add_comp, map_add])
      (fun _ _ _ ↦ by rw [Linear.smul_comp, map_smul, smul_eq_mul])
    refine LinearEquiv.ofBijective toDual ?_
    obtain ⟨a, b, _, _, _, _⟩ := exists_joint_bounds k K L
    let eLK := gradedHomPiEquiv k L K a b; let eKL := gradedHomPiEquiv k K L a b
    have : ∀ i : Finset.Icc a b, Module.Finite k (L.obj.X i.1 ⟶ K.obj.X i.1) :=
      fun _ ↦ (idSerreFunctorFGModuleCat k).finite_hom _ _
    have : ∀ i : Finset.Icc a b, Module.Finite k (K.obj.X i.1 ⟶ L.obj.X i.1) :=
      fun _ ↦ (idSerreFunctorFGModuleCat k).finite_hom _ _
    have : Module.Finite k (L ⟶ K) := Module.Finite.equiv eLK.symm
    have : Module.Finite k (K ⟶ L) := Module.Finite.equiv eKL.symm
    have hinj : Function.Injective toDual := LinearMap.ker_eq_bot.mp <|
      (Submodule.eq_bot_iff _).mpr fun φ hφ ↦ eLK.injective <| by
        rw [map_zero]; funext ⟨j, hj⟩; change φ.hom.f j = 0; by_contra hne
        obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : K.obj.X j ⟶ L.obj.X j,
            (fgModuleTraceHomEquiv k _ _).symm (φ.hom.f j) ψ₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne ((fgModuleTraceHomEquiv k _ _).symm.map_eq_zero_iff.mp (LinearMap.ext hall))
        let fam₀ : ∀ i : Finset.Icc a b, K.obj.X i.1 ⟶ L.obj.X i.1 :=
          fun i ↦ if h : i = ⟨j, hj⟩ then h ▸ ψ₀ else 0
        have hψ_app : ∀ i, (eKL.symm fam₀).hom.f i.1 = fam₀ i := congr_fun (eKL.apply_symm_apply _)
        have htr0 : gradedTrace k K (eKL.symm fam₀ ≫ φ) = 0 := DFunLike.congr_fun hφ _
        rw [gradedTrace_eq_sum k K _ a b, Finset.sum_eq_single j] at htr0
        · have hcomp : (eKL.symm fam₀ ≫ φ).hom.f j = ψ₀ ≫ φ.hom.f j := by
            change ((eKL.symm fam₀).hom ≫ φ.hom).f j = _; simp [fam₀, hψ_app ⟨j, hj⟩]
          rw [hcomp, ← fgModuleTraceHomEquiv_symm_apply] at htr0; exact hψ₀ htr0
        · intro i hi hij
          have hsub : (⟨i, hi⟩ : Finset.Icc a b) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
          have hcomp : (eKL.symm fam₀ ≫ φ).hom.f i = 0 := by
            change ((eKL.symm fam₀).hom ≫ φ.hom).f i = 0; simp [fam₀, hsub, hψ_app ⟨i, hi⟩]
          rw [hcomp]; simp
        · exact fun hnot ↦ absurd hj hnot
    have hrank : Module.finrank k (L ⟶ K) = Module.finrank k (Module.Dual k (K ⟶ L)) := by
      rw [Subspace.dual_finrank_eq, eLK.finrank_eq, eKL.finrank_eq,
        Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun i _ ↦
        (idSerreFunctorFGModuleCat k).toSerrePairing.finrank_hom_eq (K.obj.X i.1) (L.obj.X i.1)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩
  · obtain ⟨a, b, _, _, _, _⟩ := exists_joint_bounds k K₁ K₂
    dsimp [LinearEquiv.ofBijective]
    rw [gradedTrace_eq_sum k K₂ _ a b, gradedTrace_eq_sum k K₁ _ a b]
    exact Finset.sum_congr rfl fun i _ ↦ (LinearMap.trace_comp_comm' (f.hom.f i).hom.hom
      ((ψ.hom.f i ≫ g.hom.f i ≫ φ.hom.f i).hom.hom)).symm

private noncomputable def dbIdentitySerrePairing [HasDerivedCategory.{w} (FGModuleCat.{u} k)]
    (hEquiv : (TauCeti.DerivedCategory.Bounded.Qh (FGModuleCat.{u} k)).IsEquivalence)
    (hLin : (TauCeti.DerivedCategory.Bounded.Qh (FGModuleCat.{u} k)).Linear k) :
    SerrePairing k (𝟭 (DerivedCategory.Bounded (FGModuleCat.{u} k))) :=
  let QhE := @Functor.asEquivalence _ _ _ _
    (TauCeti.DerivedCategory.Bounded.Qh (FGModuleCat.{u} k)) hEquiv
  let e := (gradedToKb k).asEquivalence.trans QhE
  have : QhE.functor.Additive :=
    inferInstanceAs (TauCeti.DerivedCategory.Bounded.Qh (FGModuleCat.{u} k)).Additive
  have : QhE.functor.Linear k := hLin
  have : e.functor.Additive := inferInstanceAs (gradedToKb k ⋙ QhE.functor).Additive
  have : e.functor.Linear k := inferInstanceAs ((gradedToKb k ⋙ QhE.functor).Linear k)
  have : Functor.Additive e.symm.functor := e.inverse_additive
  have : Functor.Linear k e.symm.functor := Equivalence.inverseLinear (R := k) e
  ((gradedSerrePairing k).transport e.symm).ofNatIso
    (Functor.isoWhiskerRight (Functor.rightUnitor e.inverse) e.functor ≪≫ e.counitIso)
end BoundedDerivedFGModHelpers
public section
namespace CategoryTheory.BoundedDerivedFGMod
open Limits Pretriangulated Triangulated
universe w u
variable (k : Type u) [Field k]
/-- Over a field `k`, `TauCeti.DerivedCategory.Bounded.Qh (FGModuleCat k)` is an equivalence. -/
scoped instance instIsEquivalenceQh [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)] :
    (TauCeti.DerivedCategory.Bounded.Qh (_root_.FGModuleCat.{u} k)).IsEquivalence := by
  have hle : TauCeti.HomotopyCategory.Bounded.quasiIso (_root_.FGModuleCat.{u} k) ≤
      MorphismProperty.isomorphisms _ := by
    intro X Y f hf; rw [TauCeti.HomotopyCategory.Bounded.quasiIso_iff] at hf
    obtain ⟨_, b₁, _, _⟩ := (CochainComplex.bounded_iff _ X.rep).mp X.bounded_rep
    obtain ⟨_, b₂, _, _⟩ := (CochainComplex.bounded_iff _ Y.rep).mp Y.bounded_rep
    obtain ⟨φ, hφ⟩ := (_root_.HomotopyCategory.quotient _ (.up ℤ)).map_surjective
      ((eqToHom X.quotient_obj_rep ≫ f.hom) ≫ eqToHom Y.quotient_obj_rep.symm)
    have : QuasiIso φ := by
      rw [← HomologicalComplex.mem_quasiIso_iff,
        ← _root_.HomotopyCategory.quotient_map_mem_quasiIso_iff, hφ]
      exact MorphismProperty.RespectsIso.postcomp _ (eqToIso Y.quotient_obj_rep.symm).hom _
        (MorphismProperty.RespectsIso.precomp _ (eqToIso X.quotient_obj_rep).hom _ hf)
    have hIsoMap := isIso_quotient_map_of_quasiIso k b₁ b₂ φ
    rw [hφ] at hIsoMap; rw [MorphismProperty.isomorphisms.iff]
    have : IsIso ((TauCeti.HomotopyCategory.Bounded.ι _).map f) := by
      change IsIso f.hom
      rw [show f.hom = eqToHom X.quotient_obj_rep.symm ≫ ((eqToHom X.quotient_obj_rep ≫ f.hom) ≫
        eqToHom Y.quotient_obj_rep.symm) ≫ eqToHom Y.quotient_obj_rep by simp]; infer_instance
    exact isIso_of_fully_faithful (TauCeti.HomotopyCategory.Bounded.ι _) f
  have : (𝟭 (TauCeti.HomotopyCategory.Bounded (_root_.FGModuleCat.{u} k))).IsLocalization
      (TauCeti.HomotopyCategory.Bounded.quasiIso (_root_.FGModuleCat.{u} k)) :=
    Functor.IsLocalization.for_id _ hle
  exact Functor.isEquivalence_of_iso
    ((Functor.leftUnitor _).symm ≪≫ Localization.compUniqFunctor (𝟭 _)
      (TauCeti.DerivedCategory.Bounded.Qh (_root_.FGModuleCat.{u} k))
      (TauCeti.HomotopyCategory.Bounded.quasiIso (_root_.FGModuleCat.{u} k)))

/-- `TauCeti.HomotopyCategory.Bounded.ι` is `k`-linear. -/
scoped instance instLinearBoundedHomotopyι :
    (TauCeti.HomotopyCategory.Bounded.ι (_root_.FGModuleCat.{u} k)).Linear k := ⟨fun _ _ ↦ rfl⟩

/-- `TauCeti.DerivedCategory.Bounded.Qh (FGModuleCat k)` is `k`-linear. -/
scoped instance instLinearQh [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)] :
    (TauCeti.DerivedCategory.Bounded.Qh (_root_.FGModuleCat.{u} k)).Linear k :=
  have := Functor.linear_of_iso k
    (TauCeti.DerivedCategory.Bounded.QhCompιIsoιCompQh (_root_.FGModuleCat.{u} k)).symm
  Functor.linear_of_comp_faithful k _ DerivedCategory.Bounded.ι

/-- Concrete `[Nontrivial]` Bondal–Kapranov Serre functor on `DerivedCategory.Bounded
(FGModuleCat k)` over a field `k`, with underlying functor `𝟭 (D^b(FGModuleCat k))`. -/
noncomputable def serreFunctor [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)] :
    SerreFunctor k (DerivedCategory.Bounded (_root_.FGModuleCat.{u} k)) :=
  SerreFunctor.ofEquivalencePairing Equivalence.refl
    (dbIdentitySerrePairing.{w, u} k (instIsEquivalenceQh k) (instLinearQh k))

/-- The underlying functor of `BoundedDerivedFGMod.serreFunctor k` is the identity functor. -/
@[simp, grind =] lemma serreFunctor_functor [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)] :
    (serreFunctor.{w, u} k).functor =
      𝟭 (DerivedCategory.Bounded (_root_.FGModuleCat.{u} k)) :=
  SerreFunctor.ofEquivalencePairing_functor _ _

private lemma single_zero_heart_and_not_isZero [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)] :
    let E₀ := (TauCeti.DerivedCategory.Bounded.singleFunctor (_root_.FGModuleCat.{u} k) 0).obj
      (_root_.FGModuleCat.of k k)
    (DerivedCategory.TStructure.t (C := _root_.FGModuleCat.{u} k)).onBounded.heart E₀ ∧
      ¬ IsZero E₀ := by
  let V := _root_.FGModuleCat.of k k
  let E₀ := (TauCeti.DerivedCategory.Bounded.singleFunctor (_root_.FGModuleCat.{u} k) 0).obj V
  have hobj : E₀.obj = (DerivedCategory.singleFunctor (_root_.FGModuleCat.{u} k) 0).obj V := rfl
  refine ⟨(TStructure.mem_heart_iff _ _).mpr
    ⟨(ObjectProperty.tStructure_isLE_iff _ _ E₀ 0).mpr (by rw [hobj]; infer_instance),
     (ObjectProperty.tStructure_isGE_iff _ _ E₀ 0).mpr (by rw [hobj]; infer_instance)⟩, fun hZ ↦ ?_⟩
  have hZV : IsZero V :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero
      (DerivedCategory.Bounded.ι.map_isZero hZ)).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app V)
  exact one_ne_zero <| DFunLike.congr_fun
    (congrArg (fun f : V ⟶ V ↦ f.hom.hom) ((IsZero.iff_id_eq_zero V).mp hZV)) (1 : k)

/-- Non-vacuity witness on `DerivedCategory.Bounded (FGModuleCat k)`: `(singleFunctor 0).obj k`
lies in the standard heart, is non-zero, and has non-zero Serre trace functional. -/
theorem serreFunctor_trace_single_ne_zero [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)] :
    let E₀ := (TauCeti.DerivedCategory.Bounded.singleFunctor (_root_.FGModuleCat.{u} k) 0).obj
      (_root_.FGModuleCat.of k k)
    (DerivedCategory.TStructure.t (C := _root_.FGModuleCat.{u} k)).onBounded.heart E₀ ∧
      ¬ IsZero E₀ ∧ (serreFunctor.{w, u} k).trace E₀ ≠ 0 := by
  obtain ⟨hHeart, hNZ⟩ := single_zero_heart_and_not_isZero.{w, u} k
  refine ⟨hHeart, hNZ, fun h0 ↦ hNZ <| (IsZero.iff_id_eq_zero _).mpr ?_⟩
  refine (serreFunctor.{w, u} k).toSerrePairing.eq_zero_of_forall_trace_comp_right fun φ ↦ ?_
  rw [SerreFunctor.toSerrePairing_trace, h0]; rfl

/-- Negative witness: for `d ≠ 0`, `shiftFunctor (DerivedCategory.Bounded (FGModuleCat k)) d`
admits no `SerrePairing` (since `D^b(FGModuleCat k)` has Serre dimension `0`). -/
theorem isEmpty_serrePairing_shift_nonzero [HasDerivedCategory.{w} (_root_.FGModuleCat.{u} k)]
    {d : ℤ} (hd : d ≠ 0) :
    IsEmpty (SerrePairing k
      (shiftFunctor (DerivedCategory.Bounded (_root_.FGModuleCat.{u} k)) d)) := by
  constructor; intro Pd
  let C := DerivedCategory.Bounded (_root_.FGModuleCat.{u} k)
  let tC : TStructure C := (DerivedCategory.TStructure.t (C := _root_.FGModuleCat.{u} k)).onBounded
  have : (𝟭 C).LeftTExact tC tC := Functor.LeftTExact.mk _ _ _ fun _ _ ↦ by dsimp; infer_instance
  have : (𝟭 C).RightTExact tC tC := Functor.RightTExact.mk _ _ _ fun _ _ ↦ by dsimp; infer_instance
  have : (𝟭 C).TExact tC tC := {}
  have : (Equivalence.refl (C := C)).functor.Additive := inferInstanceAs (𝟭 C).Additive
  have : (Equivalence.refl (C := C)).functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  let Sd : SerreFunctor k C := SerreFunctor.ofEquivalencePairing (shiftEquiv C d) Pd
  let γ := (serreFunctor.{w, u} k).commIso Equivalence.refl Sd
  have heS₀ : (serreFunctor.{w, u} k).functor ≅ 𝟭 C ⋙ shiftFunctor C (0 : ℤ) :=
    eqToIso (serreFunctor_functor k) ≪≫ (shiftFunctorZero C ℤ).symm ≪≫
      (Functor.leftUnitor (shiftFunctor C (0 : ℤ))).symm
  have heSd : Sd.functor ≅ 𝟭 C ⋙ shiftFunctor C d := (Functor.leftUnitor (shiftFunctor C d)).symm
  exact hd (Triangulated.serre_dim_eq_of_bounded_tAmplitude tC tC heS₀ heSd (𝟭 C) γ
    (a := 0) (b := 0) (fun _ h ↦ h) (fun _ h ↦ h)
    ⟨_, single_zero_heart_and_not_isZero.{w, u} k⟩).symm
end CategoryTheory.BoundedDerivedFGMod
end
