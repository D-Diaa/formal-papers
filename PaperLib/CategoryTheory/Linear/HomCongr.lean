module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.CategoryTheory.Linear.Conj
public import TauCeti.CategoryTheory.Linear.FullyFaithful

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Linear Hom-Module Equivalences, Functor Endomorphism Algebras, and Binary Biproducts

This module develops three foundational families of linear and algebra equivalences on morphism
spaces in `R`-linear categories, extending Mathlib's `CategoryTheory.Linear.homCongr` and the
endomorphism and biproduct infrastructure of `TauCeti.CategoryTheory.Linear`:

1. **Coherence, functoriality, and module invariants of `CategoryTheory.Linear.homCongr`**:
   identity, symmetry, transitivity, categorical composition, and diagonal identity coherence for
   `Linear.homCongr`; naturality with respect to functors (`Linear.map_homCongr`) and additive
   `R`-linear functors (`Linear.mapLinearMap_comp_homCongr`); the bridge to
   `CategoryTheory.Iso.conjAlgEquiv` via `End.linearEquiv`; and invariance of `Module.Finite`,
   `Module.Free`, and `Module.finrank` across object isomorphisms over any semiring `R`.
2. **Endomorphism `R`-algebra equivalences along `R`-linear functors**:
   for an additive `R`-linear functor `F : C ⥤ D` over a commutative semiring `R`, we upgrade
   `F.mapEndAlgHom R X` to an `R`-algebra equivalence `Functor.endAlgEquivOfBijective` whenever
   `F.map` is bijective on `X ⟶ X`, and construct `Functor.endAlgEquiv` with explicit `F.preimage`
   inverse when `F` is fully faithful. We prove identity and composition functoriality, natural
   isomorphism invariance of endomorphism bijectivity and intertwining with `Iso.conjAlgEquiv`
   (both locally bijective and fully faithful), and invariance of `Module.Finite`, `Module.Free`,
   and Hom/endomorphism `Module.finrank` along fully faithful `R`-linear functors over any semiring
   `R`.
3. **Binary biproduct Hom-module equivalences, $2 \times 2$ block decomposition, and rank
   additivity**:
   explicit `R`-linear equivalences `Limits.homBiprodLinearEquiv`, `Limits.homToBiprodLinearEquiv`,
   and the $2 \times 2$ block decomposition `Limits.biprodHomBiprodLinearEquiv` for binary
   biproducts `X₁ ⊞ X₂`, together with `Module.Finite` equivalences and instances, `Module.Free`
   instances, guarded `Module.finrank` additivity formulas under `StrongRankCondition R`, and
   concrete nontrivial witnesses in `ModuleCat R` (including `ModuleCat ℤ`).

## Main declarations

* `CategoryTheory.Linear.homCongr_refl`, `CategoryTheory.Linear.homCongr_symm`,
  `CategoryTheory.Linear.homCongr_trans`, `CategoryTheory.Linear.homCongr_comp`,
  `CategoryTheory.Linear.homCongr_id`: identity, symmetry, transitivity, categorical composition,
  and diagonal identity laws for `CategoryTheory.Linear.homCongr`.
* `CategoryTheory.Linear.map_homCongr`, `CategoryTheory.Linear.mapLinearMap_comp_homCongr`:
  intertwining of `CategoryTheory.Linear.homCongr` with functors and `Functor.mapLinearMap`.
* `CategoryTheory.Iso.conjAlgEquiv_toLinearEquiv`, `CategoryTheory.Iso.conjAlgEquiv_apply_asHom`:
  bridge between `CategoryTheory.Iso.conjAlgEquiv` and `CategoryTheory.Linear.homCongr` via
  `CategoryTheory.End.linearEquiv`.
* `CategoryTheory.Linear.homCongr_finite_iff`, `CategoryTheory.Linear.homCongr_free_iff`,
  `CategoryTheory.Linear.finrank_homCongr`: transfer of `Module.Finite`, `Module.Free`, and
  `Module.finrank` along `CategoryTheory.Linear.homCongr`.
* `CategoryTheory.Functor.endAlgEquivOfBijective`,
  `CategoryTheory.Functor.endAlgEquiv`: `R`-algebra equivalences `End X ≃ₐ[R] End (F.obj X)`
  along locally bijective and fully faithful additive `R`-linear functors.
* `CategoryTheory.Functor.endAlgEquiv_id`, `CategoryTheory.Functor.endAlgEquivOfBijective_comp`,
  `CategoryTheory.Functor.endAlgEquiv_comp`, `CategoryTheory.Functor.bijective_map_end_iff_of_iso`,
  `CategoryTheory.Functor.endAlgEquivOfBijective_trans_conjAlgEquiv`,
  `CategoryTheory.Functor.endAlgEquiv_trans_conjAlgEquiv`: identity, composition, and natural
  isomorphism coherence for `Functor.endAlgEquivOfBijective` and `Functor.endAlgEquiv`.
* `CategoryTheory.Functor.hom_finite_iff`, `CategoryTheory.Functor.hom_free_iff`,
  `CategoryTheory.Functor.finrank_hom_obj`, `CategoryTheory.Functor.finrank_end_obj`: invariance of
  `Module.Finite`, `Module.Free`, and Hom/endomorphism `Module.finrank` along fully faithful
  additive `R`-linear functors over any semiring `R`.
* `CategoryTheory.Limits.homBiprodLinearEquiv`, `CategoryTheory.Limits.homToBiprodLinearEquiv`,
  `CategoryTheory.Limits.biprodHomBiprodLinearEquiv`: `R`-linear equivalences decomposing Hom out
  of, into, and between binary biproducts.
* `CategoryTheory.Limits.hom_biprod_finite_iff`, `CategoryTheory.Limits.homTo_biprod_finite_iff`,
  `CategoryTheory.Limits.biprod_hom_biprod_finite_iff`: `Module.Finite` characterizations for binary
  biproduct Hom-modules.
* `CategoryTheory.Limits.finrank_hom_biprod`, `CategoryTheory.Limits.finrank_homTo_biprod`,
  `CategoryTheory.Limits.finrank_biprod_hom_biprod`: `Module.finrank` additivity for finite free
  binary biproduct Hom-modules over semirings satisfying `StrongRankCondition`.
* `CategoryTheory.Limits.finrank_moduleCat_biprod_self_hom_self`,
  `CategoryTheory.Limits.finrank_moduleCat_biprod_self_hom_biprod_self`,
  `CategoryTheory.Limits.finrank_moduleCat_int_biprod_self_hom_self`: concrete nontrivial rank
  witnesses in `ModuleCat R` over nontrivial commutative rings and in `ModuleCat ℤ`.
-/

@[expose] public section

namespace CategoryTheory

/-! ### Section 1: Coherence, Functoriality, and Invariants of `Linear.homCongr` -/

namespace Linear

section Coherence

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]

/-- `Linear.homCongr` at identity isomorphisms is the identity `R`-linear equivalence. -/
@[simp, grind =]
theorem homCongr_refl (X Y : C) :
    homCongr R (Iso.refl X) (Iso.refl Y) = LinearEquiv.refl R (X ⟶ Y) := by
  ext f
  simp [homCongr_apply]

/-- Symmetrizing `Linear.homCongr` reverses both object isomorphisms. -/
@[simp, grind =]
theorem homCongr_symm {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') :
    (homCongr R α β).symm = homCongr R α.symm β.symm := by
  ext f
  simp [homCongr_symm_apply, homCongr_apply]

/-- `Linear.homCongr` carries composite object isomorphisms to composite `R`-linear equivalences. -/
@[simp, grind =]
theorem homCongr_trans {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (α₁ : X₁ ≅ X₂) (α₂ : X₂ ≅ X₃) (β₁ : Y₁ ≅ Y₂) (β₂ : Y₂ ≅ Y₃) :
    homCongr R (α₁ ≪≫ α₂) (β₁ ≪≫ β₂) = (homCongr R α₁ β₁).trans (homCongr R α₂ β₂) := by
  ext f
  simp [homCongr_apply]

/-- `Linear.homCongr` is compatible with categorical composition when the middle isomorphisms
agree. -/
theorem homCongr_comp {X Y Z X' Y' Z' : C}
    (α : X ≅ X') (β : Y ≅ Y') (γ : Z ≅ Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    homCongr R α γ (f ≫ g) = homCongr R α β f ≫ homCongr R β γ g := by
  simp [homCongr_apply]

/-- `Linear.homCongr` at matching source and target isomorphisms maps the identity morphism
`𝟙 X` to `𝟙 X'`. -/
@[simp, grind =]
theorem homCongr_id {X X' : C} (α : X ≅ X') :
    homCongr R α α (𝟙 X) = 𝟙 X' := by
  simp [homCongr_apply]

/-- Every functor `F : C ⥤ D` between `R`-linear categories commutes with the action of
`Linear.homCongr` on morphisms. -/
theorem map_homCongr {D : Type*} [Category* D] [Preadditive D] [Linear R D]
    (F : C ⥤ D) {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') (f : X ⟶ Y) :
    F.map (homCongr R α β f) = homCongr R (F.mapIso α) (F.mapIso β) (F.map f) := by
  simp [homCongr_apply]

/-- For an additive `R`-linear functor `F : C ⥤ D`, `F.mapLinearMap R` intertwines
`Linear.homCongr` on `C` and `D` as `R`-linear maps. -/
theorem mapLinearMap_comp_homCongr {D : Type*} [Category* D] [Preadditive D] [Linear R D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') :
    (F.mapLinearMap R).comp (homCongr R α β).toLinearMap =
      (homCongr R (F.mapIso α) (F.mapIso β)).toLinearMap.comp (F.mapLinearMap R) := by
  ext f
  simp [homCongr_apply]

/-- `Module.Finite` on Hom-modules is invariant across object isomorphisms in an `R`-linear
category. -/
theorem homCongr_finite_iff {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') :
    Module.Finite R (X' ⟶ Y') ↔ Module.Finite R (X ⟶ Y) :=
  ⟨fun _ ↦ Module.Finite.equiv (homCongr R α β).symm,
    fun _ ↦ Module.Finite.equiv (homCongr R α β)⟩

/-- `Module.Free` on Hom-modules is invariant across object isomorphisms in an `R`-linear
category. -/
theorem homCongr_free_iff {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') :
    Module.Free R (X' ⟶ Y') ↔ Module.Free R (X ⟶ Y) :=
  ⟨fun _ ↦ Module.Free.of_equiv (homCongr R α β).symm,
    fun _ ↦ Module.Free.of_equiv (homCongr R α β)⟩

/-- `Module.finrank` of Hom-modules is invariant across object isomorphisms in an `R`-linear
category over any semiring `R`. -/
theorem finrank_homCongr {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') :
    Module.finrank R (X' ⟶ Y') = Module.finrank R (X ⟶ Y) :=
  (homCongr R α β).symm.finrank_eq

end Coherence

end Linear

section ConjAlgEquivBridge

variable {R : Type*} [CommSemiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]

/-- The `R`-linear equivalence underlying `Iso.conjAlgEquiv R α` is `Linear.homCongr R α α`
conjugated by `End.linearEquiv`. -/
theorem Iso.conjAlgEquiv_toLinearEquiv {X Y : C} (α : X ≅ Y) :
    (α.conjAlgEquiv R).toLinearEquiv =
      (End.linearEquiv (R := R)).trans
        ((Linear.homCongr R α α).trans (End.linearEquiv (R := R)).symm) := by
  ext f
  simp [Linear.homCongr_apply]

/-- On underlying morphisms, `Iso.conjAlgEquiv R α` agrees with `Linear.homCongr R α α`. -/
theorem Iso.conjAlgEquiv_apply_asHom {X Y : C} (α : X ≅ Y) (f : End X) :
    (α.conjAlgEquiv R f).asHom = Linear.homCongr R α α f.asHom := by
  simp [Linear.homCongr_apply]

end ConjAlgEquivBridge

/-! ### Section 2: Endomorphism `R`-Algebra Equivalences Along `R`-Linear Functors -/

namespace Functor

section EndAlgEquiv

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (F : C ⥤ D) (R : Type w) [CommSemiring R]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  [F.Additive] [F.Linear R]

/-- An additive `R`-linear functor `F : C ⥤ D` that is bijective on endomorphisms of `X` induces
an `R`-algebra equivalence `End X ≃ₐ[R] End (F.obj X)` upgrading `F.mapEndAlgHom R X`. -/
noncomputable def endAlgEquivOfBijective (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) :
    End X ≃ₐ[R] End (F.obj X) :=
  AlgEquiv.ofBijective (F.mapEndAlgHom R X) (F.mapEndAlgHom_bijective R X h)

/-- Definitional unfolding of `Functor.endAlgEquivOfBijective` via `AlgEquiv.ofBijective`. -/
theorem endAlgEquivOfBijective_def (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) :
    F.endAlgEquivOfBijective R X h =
      AlgEquiv.ofBijective (F.mapEndAlgHom R X) (F.mapEndAlgHom_bijective R X h) :=
  rfl

/-- The `R`-algebra homomorphism underlying `F.endAlgEquivOfBijective R X h` is
`F.mapEndAlgHom R X`. -/
@[simp, grind =]
theorem endAlgEquivOfBijective_toAlgHom (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) :
    (F.endAlgEquivOfBijective R X h).toAlgHom = F.mapEndAlgHom R X :=
  rfl

/-- `F.endAlgEquivOfBijective R X h` acts on underlying endomorphisms via `F.map`. -/
@[simp, grind =]
theorem endAlgEquivOfBijective_apply_asHom (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) (f : End X) :
    (F.endAlgEquivOfBijective R X h f).asHom = F.map f.asHom :=
  F.mapEndAlgHom_asHom R X f

/-- The inverse of `F.endAlgEquivOfBijective R X h` sends `End.of (F.map f)` back to `End.of f`. -/
@[simp, grind =]
theorem endAlgEquivOfBijective_symm_apply_map (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) (f : X ⟶ X) :
    (F.endAlgEquivOfBijective R X h).symm (End.of (F.map f)) = End.of f := by
  have heq : End.of (F.map f) = F.endAlgEquivOfBijective R X h (End.of f) := by
    ext
    simp
  rw [heq, AlgEquiv.symm_apply_apply]

/-- Applying `F.map` to the inverse of `F.endAlgEquivOfBijective R X h` recovers the target
endomorphism. -/
@[simp, grind =]
theorem map_endAlgEquivOfBijective_symm_asHom (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) (g : End (F.obj X)) :
    F.map ((F.endAlgEquivOfBijective R X h).symm g).asHom = g.asHom := by
  simpa only [← endAlgEquivOfBijective_apply_asHom F R X h] using
    congrArg End.asHom ((F.endAlgEquivOfBijective R X h).apply_symm_apply g)

/-- A fully faithful additive `R`-linear functor `F : C ⥤ D` induces an `R`-algebra equivalence
`End X ≃ₐ[R] End (F.obj X)` whose inverse acts explicitly by `F.preimage`. -/
noncomputable def endAlgEquiv [F.Full] [F.Faithful] (X : C) : End X ≃ₐ[R] End (F.obj X) where
  __ := F.mapEndAlgHom R X
  invFun g := End.of (F.preimage g.asHom)
  left_inv f := End.ext (by simp)
  right_inv g := End.ext (by simp)

/-- Definitional unfolding of `Functor.endAlgEquiv` with forward algebra homomorphism
`F.mapEndAlgHom R X` and inverse `g ↦ End.of (F.preimage g.asHom)`. -/
theorem endAlgEquiv_def [F.Full] [F.Faithful] (X : C) :
    F.endAlgEquiv R X =
      { __ := F.mapEndAlgHom R X
        invFun := fun g ↦ End.of (F.preimage g.asHom)
        left_inv := fun _ ↦ End.ext (by simp)
        right_inv := fun _ ↦ End.ext (by simp) } :=
  rfl

/-- The `R`-algebra homomorphism underlying `F.endAlgEquiv R X` is `F.mapEndAlgHom R X`. -/
@[simp, grind =]
theorem endAlgEquiv_toAlgHom [F.Full] [F.Faithful] (X : C) :
    (F.endAlgEquiv R X).toAlgHom = F.mapEndAlgHom R X :=
  rfl

/-- `F.endAlgEquiv R X` acts on underlying endomorphisms via `F.map`. -/
@[simp, grind =]
theorem endAlgEquiv_apply_asHom [F.Full] [F.Faithful] (X : C) (f : End X) :
    (F.endAlgEquiv R X f).asHom = F.map f.asHom :=
  F.mapEndAlgHom_asHom R X f

/-- The inverse of `F.endAlgEquiv R X` acts on underlying endomorphisms via `F.preimage`. -/
@[simp, grind =]
theorem endAlgEquiv_symm_apply_asHom [F.Full] [F.Faithful] (X : C) (g : End (F.obj X)) :
    ((F.endAlgEquiv R X).symm g).asHom = F.preimage g.asHom :=
  rfl

/-- When `F` is fully faithful, `F.endAlgEquiv R X` agrees with `F.endAlgEquivOfBijective R X h`
for any proof `h` of bijectivity on `X ⟶ X`. -/
theorem endAlgEquiv_eq_endAlgEquivOfBijective [F.Full] [F.Faithful] (X : C)
    (h : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) :
    F.endAlgEquiv R X = F.endAlgEquivOfBijective R X h := by
  ext f
  simp

end EndAlgEquiv

/-- For functors `F G : C ⥤ D` connected by a natural isomorphism `η : F ≅ G`, `F.map` is
bijective on endomorphisms `X ⟶ X` if and only if `G.map` is bijective on `X ⟶ X`. -/
theorem bijective_map_end_iff_of_iso {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F G : C ⥤ D} (η : F ≅ G) (X : C) :
    Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) ↔
      Function.Bijective (G.map : (X ⟶ X) → (G.obj X ⟶ G.obj X)) := by
  have hcomp :
      (G.map : (X ⟶ X) → (G.obj X ⟶ G.obj X)) =
        Iso.homCongr (η.app X) (η.app X) ∘ (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
    ext f
    simp [Iso.homCongr_apply]
  rw [hcomp]
  exact ((Iso.homCongr (η.app X) (η.app X)).bijective.of_comp_iff' _).symm

section EndAlgEquivCoherence

universe w v v' v'' u u' u''

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (R : Type w) [CommSemiring R] [CategoryTheory.Linear R C]

/-- For the identity functor `𝟭 C`, `Functor.endAlgEquiv` is the identity `R`-algebra
equivalence. -/
@[simp, grind =]
theorem endAlgEquiv_id (X : C) :
    (𝟭 C).endAlgEquiv R X = AlgEquiv.refl := by
  ext f
  exact endAlgEquiv_apply_asHom (𝟭 C) R X f

section Comp

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear R D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [CategoryTheory.Linear R E]
  (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [Functor.Linear R F]
  [G.Additive] [Functor.Linear R G]

/-- `Functor.endAlgEquivOfBijective` carries functor composition `F ⋙ G` of locally bijective
additive `R`-linear functors to `AlgEquiv.trans`. -/
theorem endAlgEquivOfBijective_comp (X : C)
    (hF : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)))
    (hG :
      Function.Bijective (G.map : (F.obj X ⟶ F.obj X) → (G.obj (F.obj X) ⟶ G.obj (F.obj X)))) :
    (F ⋙ G).endAlgEquivOfBijective R X (hG.comp hF) =
      (F.endAlgEquivOfBijective R X hF).trans (G.endAlgEquivOfBijective R (F.obj X) hG) := by
  ext f
  simp

/-- `Functor.endAlgEquiv` carries functor composition `F ⋙ G` to `AlgEquiv.trans`. -/
theorem endAlgEquiv_comp [F.Full] [F.Faithful] [G.Full] [G.Faithful] (X : C) :
    (F ⋙ G).endAlgEquiv R X =
      (F.endAlgEquiv R X).trans (G.endAlgEquiv R (F.obj X)) := by
  ext f
  simp

end Comp

section NatIso

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear R D]
  {F G : C ⥤ D} [F.Additive] [Functor.Linear R F]
  [G.Additive] [Functor.Linear R G]

/-- A natural isomorphism `η : F ≅ G` between additive `R`-linear functors intertwines
`F.endAlgEquivOfBijective R X hF` and `G.endAlgEquivOfBijective R X` via
`(η.app X).conjAlgEquiv R`. -/
theorem endAlgEquivOfBijective_trans_conjAlgEquiv (η : F ≅ G) (X : C)
    (hF : Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X))) :
    (F.endAlgEquivOfBijective R X hF).trans ((η.app X).conjAlgEquiv R) =
      G.endAlgEquivOfBijective R X ((bijective_map_end_iff_of_iso η X).mp hF) := by
  ext f
  simp

/-- A natural isomorphism `η : F ≅ G` between fully faithful additive `R`-linear functors
intertwines `F.endAlgEquiv R X` and `G.endAlgEquiv R X` via `(η.app X).conjAlgEquiv R`. -/
theorem endAlgEquiv_trans_conjAlgEquiv [F.Full] [F.Faithful] [G.Full] [G.Faithful]
    (η : F ≅ G) (X : C) :
    (F.endAlgEquiv R X).trans ((η.app X).conjAlgEquiv R) = G.endAlgEquiv R X := by
  ext f
  simp

end NatIso

end EndAlgEquivCoherence

section HomModuleInvariants

variable {C : Type*} [Category* C] [Preadditive C]
  {D : Type*} [Category* D] [Preadditive D]
  (R : Type*) [Semiring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  (F : C ⥤ D) [F.Additive] [Functor.Linear R F] [F.Full] [F.Faithful]

/-- A fully faithful additive `R`-linear functor preserves and reflects `Module.Finite` on
Hom-modules over any semiring `R`. -/
theorem hom_finite_iff (X Y : C) :
    Module.Finite R (F.obj X ⟶ F.obj Y) ↔ Module.Finite R (X ⟶ Y) :=
  ⟨fun _ ↦ Module.Finite.equiv (F.homLinearEquiv R X Y).symm,
    fun _ ↦ Module.Finite.equiv (F.homLinearEquiv R X Y)⟩

/-- A fully faithful additive `R`-linear functor preserves and reflects `Module.Free` on
Hom-modules over any semiring `R`. -/
theorem hom_free_iff (X Y : C) :
    Module.Free R (F.obj X ⟶ F.obj Y) ↔ Module.Free R (X ⟶ Y) :=
  ⟨fun _ ↦ Module.Free.of_equiv (F.homLinearEquiv R X Y).symm,
    fun _ ↦ Module.Free.of_equiv (F.homLinearEquiv R X Y)⟩

/-- A fully faithful additive `R`-linear functor preserves `Module.finrank` of Hom-modules over any
semiring `R`. -/
theorem finrank_hom_obj (X Y : C) :
    Module.finrank R (F.obj X ⟶ F.obj Y) = Module.finrank R (X ⟶ Y) :=
  (F.homLinearEquiv R X Y).symm.finrank_eq

/-- A fully faithful additive `R`-linear functor preserves `Module.finrank` of endomorphism modules
over any semiring `R`. -/
theorem finrank_end_obj (X : C) :
    Module.finrank R (End (F.obj X)) = Module.finrank R (End X) := by
  rw [(End.linearEquiv (R := R)).finrank_eq, (End.linearEquiv (R := R)).finrank_eq,
    F.finrank_hom_obj R X X]

end HomModuleInvariants

end Functor

/-! ### Section 3: Binary Biproduct Hom-Module Equivalences & Rank Additivity -/

namespace Limits

section BinaryBiproductHom

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (R : Type w) [Semiring R] [Linear R C]

/-- Morphisms out of a binary biproduct `X₁ ⊞ X₂` in an `R`-linear category are `R`-linearly
equivalent to `(X₁ ⟶ Y) × (X₂ ⟶ Y)` via precomposition with `biprod.inl` and `biprod.inr` and
inverse `biprod.desc`. -/
noncomputable def homBiprodLinearEquiv (X₁ X₂ Y : C) [HasBinaryBiproduct X₁ X₂] :
    (X₁ ⊞ X₂ ⟶ Y) ≃ₗ[R] (X₁ ⟶ Y) × (X₂ ⟶ Y) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun p := biprod.desc p.1 p.2
  left_inv f := biprod.hom_ext' _ _ (by simp) (by simp)
  right_inv p := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_smul' r f := by ext <;> simp

/-- Definitional unfolding of `Limits.homBiprodLinearEquiv`. -/
theorem homBiprodLinearEquiv_def (X₁ X₂ Y : C) [HasBinaryBiproduct X₁ X₂] :
    homBiprodLinearEquiv R X₁ X₂ Y =
      { toFun := fun f ↦ (biprod.inl ≫ f, biprod.inr ≫ f)
        invFun := fun p ↦ biprod.desc p.1 p.2
        left_inv := fun f ↦ biprod.hom_ext' _ _ (by simp) (by simp)
        right_inv := fun p ↦ by ext <;> simp
        map_add' := fun f g ↦ by ext <;> simp
        map_smul' := fun r f ↦ by ext <;> simp } :=
  rfl

/-- First coordinate of `Limits.homBiprodLinearEquiv R X₁ X₂ Y f` is precomposition with
`biprod.inl`. -/
@[simp, grind =]
theorem homBiprodLinearEquiv_apply_fst {X₁ X₂ Y : C} [HasBinaryBiproduct X₁ X₂]
    (f : X₁ ⊞ X₂ ⟶ Y) :
    (homBiprodLinearEquiv R X₁ X₂ Y f).1 = biprod.inl ≫ f :=
  rfl

/-- Second coordinate of `Limits.homBiprodLinearEquiv R X₁ X₂ Y f` is precomposition with
`biprod.inr`. -/
@[simp, grind =]
theorem homBiprodLinearEquiv_apply_snd {X₁ X₂ Y : C} [HasBinaryBiproduct X₁ X₂]
    (f : X₁ ⊞ X₂ ⟶ Y) :
    (homBiprodLinearEquiv R X₁ X₂ Y f).2 = biprod.inr ≫ f :=
  rfl

/-- The inverse of `Limits.homBiprodLinearEquiv R X₁ X₂ Y` sends a pair `p` to
`biprod.desc p.1 p.2`. -/
@[simp, grind =]
theorem homBiprodLinearEquiv_symm_apply {X₁ X₂ Y : C} [HasBinaryBiproduct X₁ X₂]
    (p : (X₁ ⟶ Y) × (X₂ ⟶ Y)) :
    (homBiprodLinearEquiv R X₁ X₂ Y).symm p = biprod.desc p.1 p.2 :=
  rfl

/-- Morphisms into a binary biproduct `X₁ ⊞ X₂` in an `R`-linear category are `R`-linearly
equivalent to `(Y ⟶ X₁) × (Y ⟶ X₂)` via postcomposition with `biprod.fst` and `biprod.snd` and
inverse `biprod.lift`. -/
noncomputable def homToBiprodLinearEquiv (Y X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂] :
    (Y ⟶ X₁ ⊞ X₂) ≃ₗ[R] (Y ⟶ X₁) × (Y ⟶ X₂) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv f := biprod.hom_ext _ _ (by simp) (by simp)
  right_inv p := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_smul' r f := by ext <;> simp

/-- Definitional unfolding of `Limits.homToBiprodLinearEquiv`. -/
theorem homToBiprodLinearEquiv_def (Y X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂] :
    homToBiprodLinearEquiv R Y X₁ X₂ =
      { toFun := fun f ↦ (f ≫ biprod.fst, f ≫ biprod.snd)
        invFun := fun p ↦ biprod.lift p.1 p.2
        left_inv := fun f ↦ biprod.hom_ext _ _ (by simp) (by simp)
        right_inv := fun p ↦ by ext <;> simp
        map_add' := fun f g ↦ by ext <;> simp
        map_smul' := fun r f ↦ by ext <;> simp } :=
  rfl

/-- First coordinate of `Limits.homToBiprodLinearEquiv R Y X₁ X₂ f` is postcomposition with
`biprod.fst`. -/
@[simp, grind =]
theorem homToBiprodLinearEquiv_apply_fst {Y X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (f : Y ⟶ X₁ ⊞ X₂) :
    (homToBiprodLinearEquiv R Y X₁ X₂ f).1 = f ≫ biprod.fst :=
  rfl

/-- Second coordinate of `Limits.homToBiprodLinearEquiv R Y X₁ X₂ f` is postcomposition with
`biprod.snd`. -/
@[simp, grind =]
theorem homToBiprodLinearEquiv_apply_snd {Y X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (f : Y ⟶ X₁ ⊞ X₂) :
    (homToBiprodLinearEquiv R Y X₁ X₂ f).2 = f ≫ biprod.snd :=
  rfl

/-- The inverse of `Limits.homToBiprodLinearEquiv R Y X₁ X₂` sends a pair `p` to
`biprod.lift p.1 p.2`. -/
@[simp, grind =]
theorem homToBiprodLinearEquiv_symm_apply {Y X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]
    (p : (Y ⟶ X₁) × (Y ⟶ X₂)) :
    (homToBiprodLinearEquiv R Y X₁ X₂).symm p = biprod.lift p.1 p.2 :=
  rfl

/-- Morphisms `X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` between binary biproducts in an `R`-linear category decompose
`R`-linearly into a $2 \times 2$ block tuple
`((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂))`. -/
noncomputable def biprodHomBiprodLinearEquiv (X₁ X₂ Y₁ Y₂ : C)
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] :
    (X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) ≃ₗ[R] ((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂)) :=
  (homBiprodLinearEquiv R X₁ X₂ (Y₁ ⊞ Y₂)).trans
    ((homToBiprodLinearEquiv R X₁ Y₁ Y₂).prodCongr (homToBiprodLinearEquiv R X₂ Y₁ Y₂))

/-- Definitional unfolding of `Limits.biprodHomBiprodLinearEquiv` as `homBiprodLinearEquiv`
followed by `Prod.prodCongr` of `homToBiprodLinearEquiv`. -/
theorem biprodHomBiprodLinearEquiv_def (X₁ X₂ Y₁ Y₂ : C)
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] :
    biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ =
      (homBiprodLinearEquiv R X₁ X₂ (Y₁ ⊞ Y₂)).trans
        ((homToBiprodLinearEquiv R X₁ Y₁ Y₂).prodCongr (homToBiprodLinearEquiv R X₂ Y₁ Y₂)) :=
  rfl

/-- Top-left block `(1, 1)` of `Limits.biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodLinearEquiv_apply_fst_fst {X₁ X₂ Y₁ Y₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f).1.1 = biprod.inl ≫ f ≫ biprod.fst := by
  simp [biprodHomBiprodLinearEquiv_def]

/-- Top-right block `(1, 2)` of `Limits.biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodLinearEquiv_apply_fst_snd {X₁ X₂ Y₁ Y₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f).1.2 = biprod.inl ≫ f ≫ biprod.snd := by
  simp [biprodHomBiprodLinearEquiv_def]

/-- Bottom-left block `(2, 1)` of `Limits.biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodLinearEquiv_apply_snd_fst {X₁ X₂ Y₁ Y₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f).2.1 = biprod.inr ≫ f ≫ biprod.fst := by
  simp [biprodHomBiprodLinearEquiv_def]

/-- Bottom-right block `(2, 2)` of `Limits.biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodLinearEquiv_apply_snd_snd {X₁ X₂ Y₁ Y₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂ f).2.2 = biprod.inr ≫ f ≫ biprod.snd := by
  simp [biprodHomBiprodLinearEquiv_def]

/-- The inverse of `Limits.biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂` assembles a $2 \times 2$ block
tuple via `biprod.desc` of `biprod.lift`s. -/
@[simp, grind =]
theorem biprodHomBiprodLinearEquiv_symm_apply {X₁ X₂ Y₁ Y₂ : C}
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂]
    (p : ((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂))) :
    (biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂).symm p =
      biprod.desc (biprod.lift p.1.1 p.1.2) (biprod.lift p.2.1 p.2.2) :=
  rfl

/-- Finite Hom-modules out of both summands yield a finite Hom-module out of `X₁ ⊞ X₂`. -/
instance instModuleFiniteHomBiprod (X₁ X₂ Y : C) [HasBinaryBiproduct X₁ X₂]
    [Module.Finite R (X₁ ⟶ Y)] [Module.Finite R (X₂ ⟶ Y)] :
    Module.Finite R (X₁ ⊞ X₂ ⟶ Y) :=
  .equiv (homBiprodLinearEquiv R X₁ X₂ Y).symm

/-- Finite Hom-modules into both summands yield a finite Hom-module into `X₁ ⊞ X₂`. -/
instance instModuleFiniteHomToBiprod (Y X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂]
    [Module.Finite R (Y ⟶ X₁)] [Module.Finite R (Y ⟶ X₂)] :
    Module.Finite R (Y ⟶ X₁ ⊞ X₂) :=
  .equiv (homToBiprodLinearEquiv R Y X₁ X₂).symm

/-- The Hom-module `X₁ ⊞ X₂ ⟶ Y` out of a binary biproduct is finitely generated over `R` if and
only if both summand Hom-modules `X₁ ⟶ Y` and `X₂ ⟶ Y` are finitely generated over `R`. -/
theorem hom_biprod_finite_iff (X₁ X₂ Y : C) [HasBinaryBiproduct X₁ X₂] :
    Module.Finite R (X₁ ⊞ X₂ ⟶ Y) ↔
      Module.Finite R (X₁ ⟶ Y) ∧ Module.Finite R (X₂ ⟶ Y) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have : Module.Finite R ((X₁ ⟶ Y) × (X₂ ⟶ Y)) :=
    Module.Finite.equiv (homBiprodLinearEquiv R X₁ X₂ Y)
  exact ⟨Module.Finite.of_surjective (LinearMap.fst R (X₁ ⟶ Y) (X₂ ⟶ Y)) Prod.fst_surjective,
    Module.Finite.of_surjective (LinearMap.snd R (X₁ ⟶ Y) (X₂ ⟶ Y)) Prod.snd_surjective⟩

/-- The Hom-module `Y ⟶ X₁ ⊞ X₂` into a binary biproduct is finitely generated over `R` if and
only if both summand Hom-modules `Y ⟶ X₁` and `Y ⟶ X₂` are finitely generated over `R`. -/
theorem homTo_biprod_finite_iff (Y X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂] :
    Module.Finite R (Y ⟶ X₁ ⊞ X₂) ↔
      Module.Finite R (Y ⟶ X₁) ∧ Module.Finite R (Y ⟶ X₂) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have : Module.Finite R ((Y ⟶ X₁) × (Y ⟶ X₂)) :=
    Module.Finite.equiv (homToBiprodLinearEquiv R Y X₁ X₂)
  exact ⟨Module.Finite.of_surjective (LinearMap.fst R (Y ⟶ X₁) (Y ⟶ X₂)) Prod.fst_surjective,
    Module.Finite.of_surjective (LinearMap.snd R (Y ⟶ X₁) (Y ⟶ X₂)) Prod.snd_surjective⟩

/-- The Hom-module `X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` between binary biproducts is finitely generated over `R`
if and only if all four block Hom-modules are finitely generated over `R`. -/
theorem biprod_hom_biprod_finite_iff (X₁ X₂ Y₁ Y₂ : C)
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] :
    Module.Finite R (X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) ↔
      (Module.Finite R (X₁ ⟶ Y₁) ∧ Module.Finite R (X₁ ⟶ Y₂)) ∧
        (Module.Finite R (X₂ ⟶ Y₁) ∧ Module.Finite R (X₂ ⟶ Y₂)) := by
  rw [hom_biprod_finite_iff, homTo_biprod_finite_iff, homTo_biprod_finite_iff]

/-- Free Hom-modules out of both summands yield a free Hom-module out of `X₁ ⊞ X₂`. -/
instance instModuleFreeHomBiprod (X₁ X₂ Y : C) [HasBinaryBiproduct X₁ X₂]
    [Module.Free R (X₁ ⟶ Y)] [Module.Free R (X₂ ⟶ Y)] :
    Module.Free R (X₁ ⊞ X₂ ⟶ Y) :=
  .of_equiv (homBiprodLinearEquiv R X₁ X₂ Y).symm

/-- Free Hom-modules into both summands yield a free Hom-module into `X₁ ⊞ X₂`. -/
instance instModuleFreeHomToBiprod (Y X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂]
    [Module.Free R (Y ⟶ X₁)] [Module.Free R (Y ⟶ X₂)] :
    Module.Free R (Y ⟶ X₁ ⊞ X₂) :=
  .of_equiv (homToBiprodLinearEquiv R Y X₁ X₂).symm

/-- Over a semiring `R` satisfying `StrongRankCondition`, the `finrank` of Hom out of `X₁ ⊞ X₂` is
the sum of the `finrank`s out of `X₁` and `X₂` when both summand Hom-modules are finite and free. -/
theorem finrank_hom_biprod (X₁ X₂ Y : C) [HasBinaryBiproduct X₁ X₂]
    [StrongRankCondition R]
    [Module.Free R (X₁ ⟶ Y)] [Module.Finite R (X₁ ⟶ Y)]
    [Module.Free R (X₂ ⟶ Y)] [Module.Finite R (X₂ ⟶ Y)] :
    Module.finrank R (X₁ ⊞ X₂ ⟶ Y) =
      Module.finrank R (X₁ ⟶ Y) + Module.finrank R (X₂ ⟶ Y) := by
  rw [(homBiprodLinearEquiv R X₁ X₂ Y).finrank_eq, Module.finrank_prod]

/-- Over a semiring `R` satisfying `StrongRankCondition`, the `finrank` of Hom into `X₁ ⊞ X₂` is
the sum of the `finrank`s into `X₁` and `X₂` when both summand Hom-modules are finite and free. -/
theorem finrank_homTo_biprod (Y X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂]
    [StrongRankCondition R]
    [Module.Free R (Y ⟶ X₁)] [Module.Finite R (Y ⟶ X₁)]
    [Module.Free R (Y ⟶ X₂)] [Module.Finite R (Y ⟶ X₂)] :
    Module.finrank R (Y ⟶ X₁ ⊞ X₂) =
      Module.finrank R (Y ⟶ X₁) + Module.finrank R (Y ⟶ X₂) := by
  rw [(homToBiprodLinearEquiv R Y X₁ X₂).finrank_eq, Module.finrank_prod]

/-- Over a semiring `R` satisfying `StrongRankCondition`, the `finrank` of `X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` is
the sum of the four block `finrank`s when all four block Hom-modules are finite and free. -/
theorem finrank_biprod_hom_biprod (X₁ X₂ Y₁ Y₂ : C)
    [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂]
    [StrongRankCondition R]
    [Module.Free R (X₁ ⟶ Y₁)] [Module.Finite R (X₁ ⟶ Y₁)]
    [Module.Free R (X₁ ⟶ Y₂)] [Module.Finite R (X₁ ⟶ Y₂)]
    [Module.Free R (X₂ ⟶ Y₁)] [Module.Finite R (X₂ ⟶ Y₁)]
    [Module.Free R (X₂ ⟶ Y₂)] [Module.Finite R (X₂ ⟶ Y₂)] :
    Module.finrank R (X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) =
      Module.finrank R (X₁ ⟶ Y₁) + Module.finrank R (X₁ ⟶ Y₂) +
        (Module.finrank R (X₂ ⟶ Y₁) + Module.finrank R (X₂ ⟶ Y₂)) := by
  rw [(biprodHomBiprodLinearEquiv R X₁ X₂ Y₁ Y₂).finrank_eq,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]

end BinaryBiproductHom

section ModuleCatWitness

universe u

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring `R`, the Hom-module `(R ⊞ R ⟶ R)` in `ModuleCat R` is free
of rank `2`. -/
theorem finrank_moduleCat_biprod_self_hom_self :
    Module.finrank R (ModuleCat.of R R ⊞ ModuleCat.of R R ⟶ ModuleCat.of R R) = 2 := by
  have hEquiv : (ModuleCat.of R R ⟶ ModuleCat.of R R) ≃ₗ[R] R :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)
  have : Module.Free R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Free.of_equiv hEquiv.symm
  have : Module.Finite R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Finite.equiv hEquiv.symm
  rw [finrank_hom_biprod R, hEquiv.finrank_eq, Module.finrank_self]

/-- Over a nontrivial commutative ring `R`, the endomorphism module `(R ⊞ R ⟶ R ⊞ R)` in
`ModuleCat R` is free of rank `4`. -/
theorem finrank_moduleCat_biprod_self_hom_biprod_self :
    Module.finrank R
      (ModuleCat.of R R ⊞ ModuleCat.of R R ⟶ ModuleCat.of R R ⊞ ModuleCat.of R R) = 4 := by
  have hEquiv : (ModuleCat.of R R ⟶ ModuleCat.of R R) ≃ₗ[R] R :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)
  have : Module.Free R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Free.of_equiv hEquiv.symm
  have : Module.Finite R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Finite.equiv hEquiv.symm
  rw [finrank_biprod_hom_biprod R, hEquiv.finrank_eq, Module.finrank_self]

end ModuleCatWitness

/-- In `ModuleCat ℤ`, the Hom-module `(ℤ ⊞ ℤ ⟶ ℤ)` has `ℤ`-rank `2`. -/
theorem finrank_moduleCat_int_biprod_self_hom_self :
    Module.finrank ℤ (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 2 :=
  finrank_moduleCat_biprod_self_hom_self ℤ

end Limits

end CategoryTheory
