module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import PaperLib.CategoryTheory.Triangulated.LinearEquivalence
public import PaperLib.CategoryTheory.Triangulated.Spherical
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
public import TauCeti.CategoryTheory.Equivalence.Classes
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import PaperLib.Meta.Megatheorem
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# $A_m$-Configurations of Spherical Objects and Seidel–Thomas Braid Group Actions

Following P. Seidel and R. Thomas (2001), *Braid group actions on derived categories of coherent
sheaves*, Duke Math. J. 108(1), 37–108, this module provides scoped `Linear` instances for
`DerivedCategory.Bounded` (`PaperLib.CategoryTheory.BoundedDerivedLinear`), $A_m$-configurations of
$d$-spherical objects, shifted Yoneda–Serre pairings, finite projective dimension, induced Artin
braid actions, the Seidel–Thomas spherical twist megatheorem and corollary, and unmarked
base-case and hypothesis-sharpness witnesses under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.DerivedCategory.Bounded.{instLinearBoundedDerived, instLinearBoundedι,
  instLinearBoundedSingle, instLinearBoundedShift}`.
* `PaperLib.CategoryTheory.{IsAmConfiguration, isAmConfiguration_def, isAmConfiguration_iff,
  IsAmConfiguration.isSpherical, IsAmConfiguration.not_isZero, isAmConfiguration_fin_zero,
  isAmConfiguration_fin_one_iff, isAmConfiguration_congr}`.
* `PaperLib.CategoryTheory.{yonedaShiftPairing, yonedaShiftPairing_apply,
  HasNonDegenerateSerrePairingAt, hasNonDegenerateSerrePairingAt_def,
  hasNonDegenerateSerrePairingAt_iff, hasNonDegenerateSerrePairingAt_of_serreFunctor}`.
* `PaperLib.CategoryTheory.{HasFiniteProjectiveDim, hasFiniteProjectiveDim_def,
  hasFiniteProjectiveDim_iff, hasFiniteProjectiveDim_of_iso,
  hasFiniteProjectiveDim_single_of_resolution}`.
* `PaperLib.CategoryTheory.{braidGroupActionOfEquivalences, braidGroupActionOfEquivalences_def,
  braidGroupActionOfEquivalences_sigma, twist_eval_cone_iso,
  seidel_thomas_sphericalTwist_braidAction, seidel_thomas_braidRepresentation,
  braidGroupActionOfEquivalences_empty, not_sphericalTwist_selfShift_at_zero,
  not_isAmConfiguration_single_pair_field}`.

## References

* P. Seidel and R. Thomas (2001), *Braid group actions on derived categories of coherent sheaves*,
  Duke Math. J. 108(1), 37–108, doi:10.1215/s0012-7094-01-10812-0.
* D. Huybrechts (2006), *Fourier-Mukai Transforms in Algebraic Geometry*, Oxford University Press,
  doi:10.1093/acprof:oso/9780199296866.001.0001.
* A. Neeman (2001), *Triangulated Categories*, Princeton University Press,
  doi:10.1515/9781400837212.
-/

public section

universe u_k w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Pretriangulated
open Category ZeroObject

namespace PaperLib.CategoryTheory

open PaperLib.Triangulated (LinearTriangulatedEquivalence)

/-! ### Scoped `Linear` instances for `DerivedCategory.Bounded` -/

namespace DerivedCategory.Bounded

variable (R : Type*) [Ring R] {A : Type u} [Category.{v} A] [Abelian A]
  [_root_.CategoryTheory.Linear R A] [HasDerivedCategory.{w} A]

/-- Scoped `R`-linear structure on `_root_.DerivedCategory.Bounded A` from
`_root_.DerivedCategory A`. -/
@[instance_reducible, expose] noncomputable def instLinearBoundedDerived :
    _root_.CategoryTheory.Linear R (_root_.DerivedCategory.Bounded A) :=
  inferInstanceAs (_root_.CategoryTheory.Linear R
    (_root_.DerivedCategory.TStructure.t (C := A)).bounded.FullSubcategory)

scoped[PaperLib.CategoryTheory.BoundedDerivedLinear] attribute [instance]
  PaperLib.CategoryTheory.DerivedCategory.Bounded.instLinearBoundedDerived

open scoped PaperLib.CategoryTheory.BoundedDerivedLinear in
/-- Scoped `R`-linearity of the inclusion `_root_.DerivedCategory.Bounded.ι`. -/
theorem instLinearBoundedι : (_root_.DerivedCategory.Bounded.ι (C := A)).Linear R :=
  ⟨fun _ _ ↦ rfl⟩

scoped[PaperLib.CategoryTheory.BoundedDerivedLinear] attribute [instance]
  PaperLib.CategoryTheory.DerivedCategory.Bounded.instLinearBoundedι

open scoped PaperLib.CategoryTheory.BoundedDerivedLinear in
/-- Scoped `R`-linearity of the bounded single-degree stalk functor. -/
theorem instLinearBoundedSingle (n : ℤ) :
    (TauCeti.DerivedCategory.Bounded.singleFunctor A n).Linear R where
  map_smul {_ _} f c := ObjectProperty.hom_ext _
    (Functor.map_smul (_root_.DerivedCategory.singleFunctor A n) c f)

open scoped PaperLib.CategoryTheory.BoundedDerivedLinear in
/-- Scoped `R`-linearity of the shift functors on `_root_.DerivedCategory.Bounded A`. -/
theorem instLinearBoundedShift (n : ℤ) :
    (shiftFunctor (_root_.DerivedCategory.Bounded A) n).Linear R :=
  have := Functor.linear_of_iso R
    ((_root_.DerivedCategory.Bounded.ι (C := A)).commShiftIso n).symm
  Functor.linear_of_comp_faithful R _ _root_.DerivedCategory.Bounded.ι

scoped[PaperLib.CategoryTheory.BoundedDerivedLinear] attribute [instance]
  PaperLib.CategoryTheory.DerivedCategory.Bounded.instLinearBoundedSingle
  PaperLib.CategoryTheory.DerivedCategory.Bounded.instLinearBoundedShift

end DerivedCategory.Bounded

open scoped PaperLib.CategoryTheory.BoundedDerivedLinear

/-! ### Part 1: Canonical Definitions and Bridge Lemmas (Standard Lean Axioms Only) -/

section AmConfiguration

variable (k : Type u_k) [Field k]
  {D : Type u} [Category.{v} D] [Preadditive D] [_root_.CategoryTheory.Linear k D]
  [HasShift D ℤ]

/-- An **$A_m$-configuration of $d$-spherical objects** over `k` relative to `ω`. -/
def IsAmConfiguration (d : ℤ) (ω : D ⥤ D) {m : ℕ} (S : Fin m → D) : Prop :=
  (∀ i : Fin m, IsSpherical k d ω (S i)) ∧
    (∀ i j : Fin m, |(i.val : ℤ) - (j.val : ℤ)| = 1 →
      (∀ r : ℤ, Module.Finite k (S i ⟶ (S j)⟦r⟧)) ∧
      (∑ᶠ r : ℤ, Module.finrank k (S i ⟶ (S j)⟦r⟧)) = 1) ∧
    (∀ i j : Fin m, 2 ≤ |(i.val : ℤ) - (j.val : ℤ)| →
      ∀ r : ℤ, Subsingleton (S i ⟶ (S j)⟦r⟧))

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsAmConfiguration`. -/
theorem isAmConfiguration_def (d : ℤ) (ω : D ⥤ D) {m : ℕ} (S : Fin m → D) :
    IsAmConfiguration k d ω S = ((∀ i : Fin m, IsSpherical k d ω (S i)) ∧
      (∀ i j : Fin m, |(i.val : ℤ) - (j.val : ℤ)| = 1 →
        (∀ r : ℤ, Module.Finite k (S i ⟶ (S j)⟦r⟧)) ∧
        (∑ᶠ r : ℤ, Module.finrank k (S i ⟶ (S j)⟦r⟧)) = 1) ∧
      (∀ i j : Fin m, 2 ≤ |(i.val : ℤ) - (j.val : ℤ)| →
        ∀ r : ℤ, Subsingleton (S i ⟶ (S j)⟦r⟧))) := by rfl

/-- Equivalence unfolding `PaperLib.CategoryTheory.IsAmConfiguration`. -/
@[grind =] theorem isAmConfiguration_iff (d : ℤ) (ω : D ⥤ D) {m : ℕ} (S : Fin m → D) :
    IsAmConfiguration k d ω S ↔ (∀ i : Fin m, IsSpherical k d ω (S i)) ∧
      (∀ i j : Fin m, |(i.val : ℤ) - (j.val : ℤ)| = 1 →
        (∀ r : ℤ, Module.Finite k (S i ⟶ (S j)⟦r⟧)) ∧
        (∑ᶠ r : ℤ, Module.finrank k (S i ⟶ (S j)⟦r⟧)) = 1) ∧
      (∀ i j : Fin m, 2 ≤ |(i.val : ℤ) - (j.val : ℤ)| →
        ∀ r : ℤ, Subsingleton (S i ⟶ (S j)⟦r⟧)) := by rfl

end AmConfiguration

section AmConfigurationImplicit

variable {k : Type u_k} [Field k]
  {D : Type u} [Category.{v} D] [Preadditive D] [_root_.CategoryTheory.Linear k D]
  [HasShift D ℤ]

/-- Every object in an $A_m$-configuration is $d$-spherical. -/
theorem IsAmConfiguration.isSpherical {d : ℤ} {ω : D ⥤ D} {m : ℕ}
    {S : Fin m → D} (h : IsAmConfiguration k d ω S) (i : Fin m) :
    IsSpherical k d ω (S i) := h.1 i

/-- Every object in an $A_m$-configuration is non-zero. -/
theorem IsAmConfiguration.not_isZero {d : ℤ} {ω : D ⥤ D} {m : ℕ}
    {S : Fin m → D} (h : IsAmConfiguration k d ω S) (i : Fin m) : ¬ IsZero (S i) :=
  (h.isSpherical i).not_isZero

end AmConfigurationImplicit

section AmConfiguration

variable (k : Type u_k) [Field k]
  {D : Type u} [Category.{v} D] [Preadditive D] [_root_.CategoryTheory.Linear k D]
  [HasShift D ℤ]

/-- The empty tuple `Fin 0 → D` vacuously forms an $A_0$-configuration. -/
theorem isAmConfiguration_fin_zero (d : ℤ) (ω : D ⥤ D) (S : Fin 0 → D) :
    IsAmConfiguration k d ω S := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A singleton tuple `S : Fin 1 → D` is an $A_1$-configuration iff `S 0` is $d$-spherical. -/
theorem isAmConfiguration_fin_one_iff (d : ℤ) (ω : D ⥤ D) (S : Fin 1 → D) :
    IsAmConfiguration k d ω S ↔ IsSpherical k d ω (S 0) :=
  ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun i ↦ by fin_cases i; exact h,
    fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
    fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩⟩

/-- **Equivalence invariance of $A_m$-configurations** under a `k`-linear shift-commuting
equivalence `Φ : D₁ ≌ D₂` intertwining `ω₁` and `ω₂`. -/
theorem isAmConfiguration_congr
    {D₁ : Type u} [Category.{v} D₁] [Preadditive D₁] [_root_.CategoryTheory.Linear k D₁]
    [HasShift D₁ ℤ]
    {D₂ : Type u'} [Category.{v'} D₂] [Preadditive D₂] [_root_.CategoryTheory.Linear k D₂]
    [HasShift D₂ ℤ]
    (Φ : D₁ ≌ D₂) [Φ.functor.Additive] [Φ.functor.Linear k] [Φ.functor.CommShift ℤ]
    (d : ℤ) {ω₁ : D₁ ⥤ D₁} {ω₂ : D₂ ⥤ D₂} (eω : Φ.functor ⋙ ω₂ ≅ ω₁ ⋙ Φ.functor)
    {m : ℕ} (S : Fin m → D₁) :
    IsAmConfiguration k d ω₂ (fun i ↦ Φ.functor.obj (S i)) ↔ IsAmConfiguration k d ω₁ S := by
  let eHom : ∀ (i j : Fin m) (r : ℤ),
      (Φ.functor.obj (S i) ⟶ (Φ.functor.obj (S j))⟦r⟧) ≃ₗ[k] (S i ⟶ (S j)⟦r⟧) := fun i j r ↦
    (_root_.CategoryTheory.Linear.homCongr k (Iso.refl _)
      ((Φ.functor.commShiftIso r).symm.app (S j))).trans
      (Φ.functor.homLinearEquiv k (S i) ((S j)⟦r⟧)).symm
  rw [isAmConfiguration_iff, isAmConfiguration_iff]
  refine and_congr (forall_congr' fun i ↦ isSpherical_functor_obj_iff k Φ d eω (S i))
    (and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
        and_congr (forall_congr' fun r ↦
          ⟨fun _ ↦ Module.Finite.equiv (eHom i j r),
           fun _ ↦ Module.Finite.equiv (eHom i j r).symm⟩) ?_)
      (forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
        forall_congr' fun r ↦ (eHom i j r).toEquiv.subsingleton_congr))
  rw [finsum_congr fun r ↦ (eHom i j r).finrank_eq]

end AmConfiguration

section YonedaSerrePairing

variable (k : Type u_k) [Field k]
  {D : Type u} [Category.{v} D] [Preadditive D] [_root_.CategoryTheory.Linear k D]
  [HasShift D ℤ]
  [∀ r : ℤ, (shiftFunctor D r).Additive] [∀ r : ℤ, (shiftFunctor D r).Linear k]

/-- The $k$-bilinear shifted Yoneda composition pairing
`(E ⟶ S⟦i⟧) × (S ⟶ E⟦d - i⟧) → (S ⟶ S⟦d⟧)`. -/
noncomputable def yonedaShiftPairing (d : ℤ) (S E : D) (i : ℤ) :
    (E ⟶ S⟦i⟧) →ₗ[k] (S ⟶ E⟦d - i⟧) →ₗ[k] (S ⟶ S⟦d⟧) :=
  LinearMap.mk₂ k
    (fun f g ↦ g ≫ (f⟦d - i⟧') ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).inv.app S)
    (fun _ _ _ ↦ by simp [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])
    (fun _ _ _ ↦ by
      simp [Functor.map_smul, _root_.CategoryTheory.Linear.smul_comp,
        _root_.CategoryTheory.Linear.comp_smul])
    (fun _ _ _ ↦ by simp [Preadditive.add_comp])
    (fun _ _ _ ↦ by simp [_root_.CategoryTheory.Linear.smul_comp])

/-- Evaluation formula for `PaperLib.CategoryTheory.yonedaShiftPairing`. -/
@[simp] theorem yonedaShiftPairing_apply (d : ℤ) (S E : D) (i : ℤ)
    (f : E ⟶ S⟦i⟧) (g : S ⟶ E⟦d - i⟧) :
    yonedaShiftPairing k d S E i f g =
      g ≫ (f⟦d - i⟧') ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).inv.app S := by rfl

/-- Non-degenerate $d$-dimensional Serre pairing at `S : D`. -/
def HasNonDegenerateSerrePairingAt (d : ℤ) (S : D) : Prop :=
  ∀ (E : D) (i : ℤ), Module.Finite k (E ⟶ S⟦i⟧) ∧ Module.Finite k (S ⟶ E⟦d - i⟧) ∧
    (∀ f : E ⟶ S⟦i⟧, (∀ g : S ⟶ E⟦d - i⟧, yonedaShiftPairing k d S E i f g = 0) → f = 0) ∧
    (∀ g : S ⟶ E⟦d - i⟧, (∀ f : E ⟶ S⟦i⟧, yonedaShiftPairing k d S E i f g = 0) → g = 0)

/-- Definitional unfolding of `PaperLib.CategoryTheory.HasNonDegenerateSerrePairingAt`. -/
theorem hasNonDegenerateSerrePairingAt_def (d : ℤ) (S : D) :
    HasNonDegenerateSerrePairingAt k d S = (∀ (E : D) (i : ℤ), Module.Finite k (E ⟶ S⟦i⟧) ∧
      Module.Finite k (S ⟶ E⟦d - i⟧) ∧
      (∀ f : E ⟶ S⟦i⟧, (∀ g : S ⟶ E⟦d - i⟧, yonedaShiftPairing k d S E i f g = 0) → f = 0) ∧
      (∀ g : S ⟶ E⟦d - i⟧, (∀ f : E ⟶ S⟦i⟧, yonedaShiftPairing k d S E i f g = 0) → g = 0)) := by
  rfl

/-- Equivalence unfolding `PaperLib.CategoryTheory.HasNonDegenerateSerrePairingAt`. -/
theorem hasNonDegenerateSerrePairingAt_iff (d : ℤ) (S : D) :
    HasNonDegenerateSerrePairingAt k d S ↔ ∀ (E : D) (i : ℤ), Module.Finite k (E ⟶ S⟦i⟧) ∧
      Module.Finite k (S ⟶ E⟦d - i⟧) ∧
      (∀ f : E ⟶ S⟦i⟧, (∀ g : S ⟶ E⟦d - i⟧, yonedaShiftPairing k d S E i f g = 0) → f = 0) ∧
      (∀ g : S ⟶ E⟦d - i⟧, (∀ f : E ⟶ S⟦i⟧, yonedaShiftPairing k d S E i f g = 0) → g = 0) := by
  rfl

/-- Any object `S : D` satisfying `SF.functor.obj S ≅ S⟦d⟧` for a Bondal–Kapranov Serre functor
`SF : SerreFunctor k D` satisfies `HasNonDegenerateSerrePairingAt k d S`. -/
theorem hasNonDegenerateSerrePairingAt_of_serreFunctor
    (SF : _root_.CategoryTheory.SerreFunctor k D) (d : ℤ) (S : D)
    (eS : Nonempty (SF.functor.obj S ≅ S⟦d⟧)) :
    HasNonDegenerateSerrePairingAt k d S := by
  obtain ⟨α⟩ := eS; intro E i
  refine ⟨SF.finite_hom E (S⟦i⟧), SF.finite_hom S (E⟦d - i⟧), fun f hf ↦ ?_, fun g hg ↦ ?_⟩
  · let u : E⟦d - i⟧ ⟶ SF.functor.obj S :=
      (f⟦d - i⟧') ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).inv.app S ≫ α.inv
    have hu : u = 0 := by
      apply (SF.homEquiv S (E⟦d - i⟧)).symm.injective; rw [map_zero]; ext g
      have hgu : g ≫ u = 0 := by
        simpa [u, yonedaShiftPairing_apply, assoc] using
          congrArg (fun x ↦ x ≫ α.inv) (hf g)
      rw [SF.homEquiv_symm_apply, LinearMap.zero_apply, hgu, map_zero]
    have h1 : (f⟦d - i⟧') ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).inv.app S = 0 := by
      simpa [u, assoc] using congrArg (fun x ↦ x ≫ α.hom) hu
    exact (shiftFunctor D (d - i)).map_injective (by
      simpa [Functor.map_zero, assoc] using
        congrArg (fun x ↦ x ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).hom.app S) h1)
  · apply (SF.bidualHomEquiv S (E⟦d - i⟧)).injective; rw [map_zero]; ext u
    rw [SF.bidualHomEquiv_apply, LinearMap.zero_apply]
    let u' : E⟦d - i⟧ ⟶ (S⟦i⟧)⟦d - i⟧ :=
      u ≫ α.hom ≫ (shiftFunctorAdd' D i (d - i) d (by omega)).hom.app S
    obtain ⟨f, hf⟩ := (shiftFunctor D (d - i)).map_surjective u'
    have hgu : g ≫ u = 0 := by
      simpa [yonedaShiftPairing_apply, hf, u', assoc] using
        congrArg (fun x ↦ x ≫ α.inv) (hg f)
    rw [hgu, map_zero]

end YonedaSerrePairing

section FiniteProjectiveDim

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- `S : _root_.DerivedCategory.Bounded C` has **finite projective dimension** if
`ι.obj S ≅ Q.obj P` for a bounded cochain complex `P : CochainComplex C ℤ` of projective
objects. -/
def HasFiniteProjectiveDim (S : _root_.DerivedCategory.Bounded C) : Prop :=
  ∃ (P : CochainComplex C ℤ) (a b : ℤ), (∀ n : ℤ, Projective (P.X n)) ∧
    (∀ n : ℤ, n < a → IsZero (P.X n)) ∧ (∀ n : ℤ, b < n → IsZero (P.X n)) ∧
    Nonempty (_root_.DerivedCategory.Bounded.ι.obj S ≅ (_root_.DerivedCategory.Q (C := C)).obj P)

/-- Definitional unfolding of `PaperLib.CategoryTheory.HasFiniteProjectiveDim`. -/
theorem hasFiniteProjectiveDim_def (S : _root_.DerivedCategory.Bounded C) :
    HasFiniteProjectiveDim C S = (∃ (P : CochainComplex C ℤ) (a b : ℤ),
      (∀ n : ℤ, Projective (P.X n)) ∧ (∀ n : ℤ, n < a → IsZero (P.X n)) ∧
      (∀ n : ℤ, b < n → IsZero (P.X n)) ∧
      Nonempty (_root_.DerivedCategory.Bounded.ι.obj S ≅
        (_root_.DerivedCategory.Q (C := C)).obj P)) := by rfl

/-- Equivalence unfolding `PaperLib.CategoryTheory.HasFiniteProjectiveDim`. -/
theorem hasFiniteProjectiveDim_iff (S : _root_.DerivedCategory.Bounded C) :
    HasFiniteProjectiveDim C S ↔ ∃ (P : CochainComplex C ℤ) (a b : ℤ),
      (∀ n : ℤ, Projective (P.X n)) ∧ (∀ n : ℤ, n < a → IsZero (P.X n)) ∧
      (∀ n : ℤ, b < n → IsZero (P.X n)) ∧
      Nonempty (_root_.DerivedCategory.Bounded.ι.obj S ≅
        (_root_.DerivedCategory.Q (C := C)).obj P) := by rfl

/-- `PaperLib.CategoryTheory.HasFiniteProjectiveDim` is invariant under isomorphism. -/
theorem hasFiniteProjectiveDim_of_iso {S T : _root_.DerivedCategory.Bounded C} (e : S ≅ T)
    (hS : HasFiniteProjectiveDim C S) : HasFiniteProjectiveDim C T := by
  rcases hS with ⟨P, a, b, hP, ha, hb, ⟨iso⟩⟩
  exact ⟨P, a, b, hP, ha, hb, ⟨(_root_.DerivedCategory.Bounded.ι.mapIso e).symm.trans iso⟩⟩

/-- Any stalk `singleFunctor C n M` admitting a bounded projective resolution has finite
projective dimension. -/
theorem hasFiniteProjectiveDim_single_of_resolution (M : C) (n : ℤ)
    (P : CochainComplex C ℤ) (a b : ℤ) (hP : ∀ i : ℤ, Projective (P.X i))
    (ha : ∀ i : ℤ, i < a → IsZero (P.X i)) (hb : ∀ i : ℤ, b < i → IsZero (P.X i))
    (f : P ⟶ (CochainComplex.singleFunctor C n).obj M) [QuasiIso f] :
    HasFiniteProjectiveDim C ((TauCeti.DerivedCategory.Bounded.singleFunctor C n).obj M) := by
  have : IsIso ((_root_.DerivedCategory.Q (C := C)).map f) :=
    (_root_.DerivedCategory.isIso_Q_map_iff_quasiIso (C := C) f).mpr inferInstance
  exact ⟨P, a, b, hP, ha, hb,
    ⟨((_root_.DerivedCategory.singleFunctorIsoCompQ C n).app M).trans
      (asIso ((_root_.DerivedCategory.Q (C := C)).map f)).symm⟩⟩

end FiniteProjectiveDim

section BraidActionAndCones

/-- Group homomorphism `TauCeti.BraidGroup (m + 1) →* TauCeti.AutoequivalenceClass D` induced by
autoequivalences `T : Fin m → (D ≌ D)` satisfying distant commutation and braid relations. -/
@[expose]
noncomputable def braidGroupActionOfEquivalences {D : Type u} [Category.{v} D] {m : ℕ}
    (T : Fin m → (D ≌ D))
    (hcomm : ∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
      Nonempty (((T i).trans (T j)).functor ≅ ((T j).trans (T i)).functor))
    (hbraid : ∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      Nonempty (((T i).trans ((T j).trans (T i))).functor ≅
        ((T j).trans ((T i).trans (T j))).functor)) :
    TauCeti.BraidGroup (m + 1) →* TauCeti.AutoequivalenceClass D :=
  TauCeti.BraidGroup.lift (n := m + 1) (fun i ↦ (T i).toAutoequivalenceClass)
    (fun {i j} hij ↦ by
      have h :=
        (_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_eq_iff _ _).mpr (hcomm hij)
      simpa [_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_trans] using h.symm)
    (fun {i j} hij ↦ by
      have h :=
        (_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_eq_iff _ _).mpr (hbraid hij)
      simpa [_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_trans, mul_assoc] using h)

/-- Definitional unfolding of `PaperLib.CategoryTheory.braidGroupActionOfEquivalences`. -/
theorem braidGroupActionOfEquivalences_def {D : Type u} [Category.{v} D] {m : ℕ}
    (T : Fin m → (D ≌ D))
    (hcomm : ∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
      Nonempty (((T i).trans (T j)).functor ≅ ((T j).trans (T i)).functor))
    (hbraid : ∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      Nonempty (((T i).trans ((T j).trans (T i))).functor ≅
        ((T j).trans ((T i).trans (T j))).functor)) :
    braidGroupActionOfEquivalences T hcomm hbraid =
      TauCeti.BraidGroup.lift (n := m + 1) (fun i ↦ (T i).toAutoequivalenceClass)
        (fun {i j} hij ↦ by
          have h :=
            (_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_eq_iff _ _).mpr (hcomm hij)
          simpa [_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_trans] using h.symm)
        (fun {i j} hij ↦ by
          have h :=
            (_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_eq_iff _ _).mpr (hbraid hij)
          simpa [_root_.CategoryTheory.Equivalence.toAutoequivalenceClass_trans,
            mul_assoc] using h) := rfl

/-- Evaluation of `braidGroupActionOfEquivalences` on the Artin generator `sigma i`. -/
@[simp] theorem braidGroupActionOfEquivalences_sigma {D : Type u} [Category.{v} D] {m : ℕ}
    (T : Fin m → (D ≌ D))
    (hcomm : ∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
      Nonempty (((T i).trans (T j)).functor ≅ ((T j).trans (T i)).functor))
    (hbraid : ∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      Nonempty (((T i).trans ((T j).trans (T i))).functor ≅
        ((T j).trans ((T i).trans (T j))).functor))
    (i : Fin m) :
    braidGroupActionOfEquivalences T hcomm hbraid (TauCeti.BraidGroup.sigma (n := m + 1) i) =
      (T i).toAutoequivalenceClass := TauCeti.BraidGroup.lift_sigma (n := m + 1) _ _ _ i

/-- **Cone uniqueness for a 1-dimensional spherical twist evaluation triangle**: if `F.obj E` and
`C` both sit as cones of `u : X ⟶ E` in distinguished triangles, then `Nonempty (F.obj E ≅ C)`. -/
theorem twist_eval_cone_iso {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : D ⥤ D) {X E C : D} {u : X ⟶ E}
    (hEval : ∃ (v : E ⟶ F.obj E) (w : F.obj E ⟶ X⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk u v w ∈ distTriang D)
    {v' : E ⟶ C} {w' : C ⟶ X⟦(1 : ℤ)⟧}
    (hTri : Pretriangulated.Triangle.mk u v' w' ∈ distTriang D) : Nonempty (F.obj E ≅ C) := by
  obtain ⟨v, w, h1⟩ := hEval
  let T₁ := Pretriangulated.Triangle.mk u v w; let T₂ := Pretriangulated.Triangle.mk u v' w'
  obtain ⟨c, hc₁, hc₂⟩ := Pretriangulated.complete_distinguished_triangle_morphism T₁ T₂ h1 hTri
    (𝟙 X) (𝟙 E) (by simp [T₁, T₂])
  let φ : T₁ ⟶ T₂ := { hom₁ := 𝟙 X, hom₂ := 𝟙 E, hom₃ := c, comm₁ := by simp [T₁, T₂]
                       comm₂ := hc₁, comm₃ := hc₂ }
  have h1i : IsIso φ.hom₁ := by dsimp [φ, T₁, T₂]; exact IsIso.id X
  have h2i : IsIso φ.hom₂ := by dsimp [φ, T₁, T₂]; exact IsIso.id E
  have : IsIso c := Pretriangulated.isIso₃_of_isIso₁₂ φ h1 hTri h1i h2i
  exact ⟨asIso c⟩

end BraidActionAndCones

/-! ### Part 2: Seidel–Thomas Spherical Twist Megatheorem -/

/-- **Seidel–Thomas Spherical Twist Braid Group Action** (P. Seidel and R. Thomas (2001),
*Braid group actions on derived categories of coherent sheaves*, Duke Math. J. 108(1), 37–108,
Definition 2.1, Proposition 2.10, Proposition 2.12, and Theorem 2.17; algebraic / dg-enhanced
formulation over finite-dimensional algebras, Section 2): an $A_m$-configuration of $d$-spherical
objects ($d \ge 1$) of finite projective dimension with non-degenerate $d$-dimensional Serre
pairings in $D^b(\mathrm{mod}\text{-}A)$ yields $k$-linear triangulated autoequivalences $T_i$
satisfying distant commutation, Artin braid relations, faithfulness for $d \ge 2$, self-shift
$T_i(S_i) \cong S_i[1 - d]$, orthogonal fixation, and $1$-dimensional evaluation triangles.
Justification: triangulated cones are non-functorial without differential-graded enhancements, so
constructing the spherical twist bimodule functors $T_{S_i} = \mathrm{Cone}(\mathrm{RHom}_A(S_i, -)
\otimes_k S_i \to \mathrm{id})$, proving their invertibility and braid relations, and establishing
faithfulness for $d \ge 2$ via zig-zag algebras require substantial DG-enhancement machinery beyond
the current foundation library. -/
megatheorem seidel_thomas_sphericalTwist_braidAction
    (k : Type u_k) [Field k]
    (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A] [IsNoetherianRing A]
    [hD : HasDerivedCategory.{w} (FGModuleCat.{v} A)] (d : ℤ) (hd : 1 ≤ d)
    (ω : _root_.DerivedCategory.Bounded (FGModuleCat.{v} A) ⥤
      _root_.DerivedCategory.Bounded (FGModuleCat.{v} A))
    {m : ℕ} (S : Fin m → _root_.DerivedCategory.Bounded (FGModuleCat.{v} A))
    (hAm : IsAmConfiguration k d ω S)
    (hProj : ∀ i : Fin m, HasFiniteProjectiveDim (FGModuleCat.{v} A) (S i))
    (hSerre : ∀ i : Fin m, HasNonDegenerateSerrePairingAt k d (S i)) :
    let _ := hD; let D := @_root_.DerivedCategory.Bounded (FGModuleCat.{v} A) _ _ hD
    ∃ T : Fin m → LinearTriangulatedEquivalence k D D,
      (∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
        Nonempty (((T i).eqv.trans (T j).eqv).functor ≅ ((T j).eqv.trans (T i).eqv).functor)) ∧
      (∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        Nonempty (((T i).eqv.trans ((T j).eqv.trans (T i).eqv)).functor ≅
          ((T j).eqv.trans ((T i).eqv.trans (T j).eqv)).functor)) ∧
      (2 ≤ d → ∀ (hcomm : ∀ {i j : Fin m}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
          Nonempty (((T i).eqv.trans (T j).eqv).functor ≅ ((T j).eqv.trans (T i).eqv).functor))
        (hbraid : ∀ {i j : Fin m}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
          Nonempty (((T i).eqv.trans ((T j).eqv.trans (T i).eqv)).functor ≅
            ((T j).eqv.trans ((T i).eqv.trans (T j).eqv)).functor)),
        Function.Injective
          (braidGroupActionOfEquivalences (fun i ↦ (T i).eqv) hcomm hbraid)) ∧
      (∀ i : Fin m, Nonempty ((T i).eqv.functor.obj (S i) ≅ (S i)⟦1 - d⟧)) ∧
      (∀ (i : Fin m) (E : D), (∀ r : ℤ, Subsingleton (S i ⟶ E⟦r⟧)) →
        Nonempty ((T i).eqv.functor.obj E ≅ E)) ∧
      (∀ (i : Fin m) (E : D) (r₀ : ℤ), Module.finrank k (S i ⟶ E⟦r₀⟧) = 1 →
        (∀ r : ℤ, r ≠ r₀ → Subsingleton (S i ⟶ E⟦r⟧)) → ∀ u : (S i)⟦-r₀⟧ ⟶ E, u ≠ 0 →
        ∃ (v : E ⟶ (T i).eqv.functor.obj E)
          (w : (T i).eqv.functor.obj E ⟶ ((S i)⟦-r₀⟧)⟦(1 : ℤ)⟧),
          Pretriangulated.Triangle.mk u v w ∈ distTriang D)

/-! ### Part 3: Megatheorem Corollaries (`@[megatheorem_corollary]`) -/

/-- Packaged Seidel–Thomas braid group representation `ρ : B_{m+1} →* AutoequivalenceClass D`
with generating spherical twist autoequivalences `T`, generator agreement, faithfulness for
`2 ≤ d`, and action rules. -/
@[megatheorem_corollary]
theorem seidel_thomas_braidRepresentation
    (k : Type u_k) [Field k]
    (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A] [IsNoetherianRing A]
    [hD : HasDerivedCategory.{w} (FGModuleCat.{v} A)] (d : ℤ) (hd : 1 ≤ d)
    (ω : _root_.DerivedCategory.Bounded (FGModuleCat.{v} A) ⥤
      _root_.DerivedCategory.Bounded (FGModuleCat.{v} A))
    {m : ℕ} (S : Fin m → _root_.DerivedCategory.Bounded (FGModuleCat.{v} A))
    (hAm : IsAmConfiguration k d ω S)
    (hProj : ∀ i : Fin m, HasFiniteProjectiveDim (FGModuleCat.{v} A) (S i))
    (hSerre : ∀ i : Fin m, HasNonDegenerateSerrePairingAt k d (S i)) :
    let _ := hD; let D := @_root_.DerivedCategory.Bounded (FGModuleCat.{v} A) _ _ hD
    ∃ (T : Fin m → LinearTriangulatedEquivalence k D D)
      (ρ : TauCeti.BraidGroup (m + 1) →* TauCeti.AutoequivalenceClass D),
      (∀ i : Fin m,
        ρ (TauCeti.BraidGroup.sigma (n := m + 1) i) = (T i).eqv.toAutoequivalenceClass) ∧
      (2 ≤ d → Function.Injective ρ) ∧
      (∀ i : Fin m, Nonempty ((T i).eqv.functor.obj (S i) ≅ (S i)⟦1 - d⟧)) ∧
      (∀ (i : Fin m) (E : D), (∀ r : ℤ, Subsingleton (S i ⟶ E⟦r⟧)) →
        Nonempty ((T i).eqv.functor.obj E ≅ E)) ∧
      (∀ (i : Fin m) (E : D) (r₀ : ℤ), Module.finrank k (S i ⟶ E⟦r₀⟧) = 1 →
        (∀ r : ℤ, r ≠ r₀ → Subsingleton (S i ⟶ E⟦r⟧)) → ∀ u : (S i)⟦-r₀⟧ ⟶ E, u ≠ 0 →
        ∃ (v : E ⟶ (T i).eqv.functor.obj E)
          (w : (T i).eqv.functor.obj E ⟶ ((S i)⟦-r₀⟧)⟦(1 : ℤ)⟧),
          Pretriangulated.Triangle.mk u v w ∈ distTriang D) := by
  obtain ⟨T, hcomm, hbraid, hfaith, hself, horth, heval⟩ :=
    seidel_thomas_sphericalTwist_braidAction k A d hd ω S hAm hProj hSerre
  exact ⟨T, braidGroupActionOfEquivalences (fun i ↦ (T i).eqv) hcomm hbraid,
    fun i ↦ braidGroupActionOfEquivalences_sigma (fun j ↦ (T j).eqv) hcomm hbraid i,
    fun hd2 ↦ hfaith hd2 hcomm hbraid, hself, horth, heval⟩

/-! ### Part 4: Unmarked Base-Case and Sharpness Theorems (Standard Lean Axioms Only) -/

/-- **Unconditional base case (`m = 0`)**: on `B_1`, any `braidGroupActionOfEquivalences` is
unconditionally injective under standard Lean axioms. -/
theorem braidGroupActionOfEquivalences_empty {D : Type u} [Category.{v} D]
    (T : Fin 0 → (D ≌ D))
    (hcomm : ∀ {i j : Fin 0}, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
      Nonempty (((T i).trans (T j)).functor ≅ ((T j).trans (T i)).functor))
    (hbraid : ∀ {i j : Fin 0}, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      Nonempty (((T i).trans ((T j).trans (T i))).functor ≅
        ((T j).trans ((T i).trans (T j))).functor)) :
    Function.Injective (braidGroupActionOfEquivalences T hcomm hbraid) :=
  fun a b _ ↦ (TauCeti.BraidGroup.eq_one_of_le_one le_rfl a).trans
    (TauCeti.BraidGroup.eq_one_of_le_one le_rfl b).symm

section FieldDerivedHelpers

variable (k : Type u) [Field k] [HasDerivedCategory.{u + 1} (FGModuleCat.{u} k)]

private noncomputable abbrev fieldSingleZero : _root_.DerivedCategory.Bounded (FGModuleCat.{u} k) :=
  (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj (FGModuleCat.of k k)

private lemma not_isZero_fieldSingleZero : ¬ IsZero (fieldSingleZero k) := by
  intro hZ
  have hZV : IsZero (FGModuleCat.of k k) :=
    ((_root_.DerivedCategory.homologyFunctor _ 0).map_isZero
      (_root_.DerivedCategory.Bounded.ι.map_isZero hZ)).of_iso
      ((_root_.DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app
        (FGModuleCat.of k k))
  exact one_ne_zero <| DFunLike.congr_fun
    (congrArg (fun f : FGModuleCat.of k k ⟶ FGModuleCat.of k k ↦ f.hom.hom)
      ((IsZero.iff_id_eq_zero _).mp hZV)) (1 : k)

private lemma hom_singleZero_shift_eq_zero_of_ne_derived (M N : FGModuleCat.{u} k)
    {i : ℤ} (hi : i ≠ 0)
    (f : (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).obj M ⟶
      ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).obj N)⟦i⟧) : f = 0 := by
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · let e := ((_root_.DerivedCategory.singleFunctors (FGModuleCat.{u} k)).shiftIso i (-i) 0
      (by omega)).app N
    have : (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).obj N)⟦i⟧).IsGE (-i) :=
      _root_.DerivedCategory.TStructure.t.isGE_of_iso e.symm (-i)
    exact _root_.DerivedCategory.TStructure.t.zero f 0 (-i) (by omega)
  · exact False.elim (hi rfl)
  · let _ : HasExt.{u + 1} (FGModuleCat.{u} k) := hasExt_of_hasDerivedCategory (FGModuleCat.{u} k)
    have : Projective M := FGModuleCat.projective k M
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = ((m + 1 : ℕ) : ℤ) := ⟨(i - 1).toNat, by omega⟩
    obtain ⟨x, hx⟩ := (Abelian.Ext.homAddEquiv (C := FGModuleCat.{u} k) (X := M) (Y := N)
      (n := m + 1)).surjective (f : ShiftedHom _ _ ((m + 1 : ℕ) : ℤ))
    rw [Abelian.Ext.eq_zero_of_projective x, map_zero] at hx; exact hx.symm

private lemma hom_singleZero_shift_eq_zero_of_ne (M N : FGModuleCat.{u} k) {i : ℤ} (hi : i ≠ 0)
    (f : (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj M ⟶
      ((TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj N)⟦i⟧) :
    f = 0 := by
  apply _root_.DerivedCategory.Bounded.ι.map_injective
  rw [Functor.map_zero]
  let α := (_root_.DerivedCategory.Bounded.ι.commShiftIso i).hom.app
    ((TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj N)
  rw [← cancel_mono α, zero_comp]
  exact hom_singleZero_shift_eq_zero_of_ne_derived k M N hi
    (_root_.DerivedCategory.Bounded.ι.map f ≫ α)

private lemma isExceptional_fieldSingleZero : IsExceptional k (fieldSingleZero k) := by
  rw [isExceptional_iff_finrank_eq_one]
  let F := TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0
  let V := FGModuleCat.of k k
  have _ : F.Full :=
    { map_surjective := fun f ↦
        let ⟨g, hg⟩ := (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).map_surjective
          f.hom
        ⟨g, ObjectProperty.hom_ext _ hg⟩ }
  have _ : F.Faithful :=
    { map_injective := fun h ↦
        (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).map_injective
          (congrArg _root_.DerivedCategory.Bounded.ι.map h) }
  have h1 : Module.finrank k (F.obj V ⟶ F.obj V) = 1 := by
    rw [(F.homLinearEquiv k V V).symm.finrank_eq,
      (TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower k V (M := V)).finrank_eq,
      Module.finrank_linearMap, Module.finrank_self, one_mul]
  exact ⟨h1, fun ℓ hℓ ↦ hom_singleZero_shift_eq_zero_of_ne k V V hℓ⟩

private lemma isSpherical_zero_fieldSingleZero :
    IsSpherical k 0 (𝟭 (_root_.DerivedCategory.Bounded (FGModuleCat.{u} k)))
      (fieldSingleZero k) :=
  IsExceptional.isSpherical_zero (isExceptional_fieldSingleZero k) ⟨Iso.refl _⟩

private lemma hom_bounded_disjoint_eq_zero :
    ∀ (d : ℕ) (a₁ b₁ a₂ b₂ : ℤ) (X Y : _root_.DerivedCategory (FGModuleCat.{u} k))
      [X.IsGE a₁] [X.IsLE b₁] [Y.IsGE a₂] [Y.IsLE b₂],
      (b₁ - a₁).toNat + (b₂ - a₂).toNat ≤ d → (b₁ < a₂ ∨ b₂ < a₁) → ∀ f : X ⟶ Y, f = 0 := by
  intro d; induction d with
  | zero =>
    intro a₁ b₁ a₂ b₂ X Y _ _ _ _ hle hdisj f
    by_cases hX : b₁ < a₁
    · rw [← id_comp f, _root_.DerivedCategory.TStructure.t.zero (𝟙 X) b₁ a₁ (by omega), zero_comp]
    · by_cases hY : b₂ < a₂
      · rw [← comp_id f, _root_.DerivedCategory.TStructure.t.zero (𝟙 Y) b₂ a₂ (by omega),
          comp_zero]
      · have h1 : a₁ = b₁ := by omega
        have h2 : a₂ = b₂ := by omega
        subst h1 h2
        obtain ⟨M, ⟨eX⟩⟩ :=
          _root_.DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X a₁
        obtain ⟨N, ⟨eY⟩⟩ :=
          _root_.DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a₂
        let sf := _root_.DerivedCategory.singleFunctors (FGModuleCat.{u} k)
        let eM := ((sf.shiftIso a₁ 0 a₁ (by omega)).app M).symm
        let eN := ((sf.shiftIso a₁ (a₂ - a₁) a₂ (by omega)).app N).trans
          (((sf.shiftIso (a₁ - a₂) (a₂ - a₁) 0 (by omega)).app N).symm)
        have h0 : eM.hom ≫ (eX.inv ≫ f ≫ eY.hom)⟦a₁⟧' ≫ eN.hom = 0 :=
          hom_singleZero_shift_eq_zero_of_ne_derived k M N (by omega) _
        have h1' : (eX.inv ≫ f ≫ eY.hom)⟦a₁⟧' = 0 := by
          simpa [assoc] using congrArg (fun x ↦ eM.inv ≫ x ≫ eN.inv) h0
        have h2' : eX.inv ≫ f ≫ eY.hom = 0 :=
          (shiftFunctor _ a₁).map_injective (by simpa [Functor.map_zero] using h1')
        simpa [assoc] using congrArg (fun x ↦ eX.hom ≫ x ≫ eY.inv) h2'
  | succ d ih =>
    intro a₁ b₁ a₂ b₂ X Y _ _ _ _ hle hdisj f
    let t := _root_.DerivedCategory.TStructure.t (C := FGModuleCat.{u} k)
    by_cases h1 : a₁ < b₁
    · let T := (t.triangleLTGE b₁).obj X
      have : T.obj₁.IsGE a₁ := inferInstanceAs (((t.truncLT b₁).obj X).IsGE a₁)
      have : T.obj₁.IsLE (b₁ - 1) := t.isLE_truncLT_obj X b₁ (b₁ - 1) (by omega)
      have : T.obj₃.IsGE b₁ := inferInstanceAs (((t.truncGE b₁).obj X).IsGE b₁)
      have : T.obj₃.IsLE b₁ := inferInstanceAs (((t.truncGE b₁).obj X).IsLE b₁)
      obtain ⟨g, hg⟩ := T.yoneda_exact₂ (t.triangleLTGE_distinguished b₁ X) f
        (ih a₁ (b₁ - 1) a₂ b₂ T.obj₁ Y (by omega) (by omega) (T.mor₁ ≫ f))
      rw [hg, ih b₁ b₁ a₂ b₂ T.obj₃ Y (by omega) (by omega) g, comp_zero]; rfl
    · by_cases h2 : a₂ < b₂
      · let T := (t.triangleLTGE b₂).obj Y
        have : T.obj₁.IsGE a₂ := inferInstanceAs (((t.truncLT b₂).obj Y).IsGE a₂)
        have : T.obj₁.IsLE (b₂ - 1) := t.isLE_truncLT_obj Y b₂ (b₂ - 1) (by omega)
        have : T.obj₃.IsGE b₂ := inferInstanceAs (((t.truncGE b₂).obj Y).IsGE b₂)
        have : T.obj₃.IsLE b₂ := inferInstanceAs (((t.truncGE b₂).obj Y).IsLE b₂)
        obtain ⟨g, hg⟩ := T.coyoneda_exact₂ (t.triangleLTGE_distinguished b₂ Y) f
          (ih a₁ b₁ b₂ b₂ X T.obj₃ (by omega) (by omega) (f ≫ T.mor₂))
        rw [hg, ih a₁ b₁ a₂ (b₂ - 1) X T.obj₁ (by omega) (by omega) g, zero_comp]; rfl
      · exact ih a₁ b₁ a₂ b₂ X Y (by omega) hdisj f

private lemma hasNonDegenerateSerrePairingAt_fieldSingleZero :
    HasNonDegenerateSerrePairingAt k 0 (fieldSingleZero k) := by
  let D := _root_.DerivedCategory.Bounded (FGModuleCat.{u} k)
  let S₀ : D := fieldSingleZero k
  let V := FGModuleCat.of k k
  let single₀ := _root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0
  let S := single₀.obj V; let t := _root_.DerivedCategory.TStructure.t (C := FGModuleCat.{u} k)
  intro E i
  let X : _root_.DerivedCategory (FGModuleCat.{u} k) :=
    _root_.DerivedCategory.Bounded.ι.obj (E⟦0 - i⟧)
  rcases (E⟦0 - i⟧).property with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; have : X.IsGE a := ha; have : X.IsLE b := hb
  let T₁ := (t.triangleLTGE 0).obj X
  have : T₁.obj₁.IsGE a := inferInstanceAs (((t.truncLT 0).obj X).IsGE a)
  have : T₁.obj₁.IsLE (-1) := t.isLE_truncLT_obj X 0 (-1) (by omega)
  have : T₁.obj₃.IsGE 0 := inferInstanceAs (((t.truncGE 0).obj X).IsGE 0)
  have : T₁.obj₃.IsLE b := inferInstanceAs (((t.truncGE 0).obj X).IsLE b)
  have : (T₁.obj₁⟦(1 : ℤ)⟧).IsGE (a - 1) := t.isGE_shift T₁.obj₁ a 1 (a - 1) (by omega)
  have : (T₁.obj₁⟦(1 : ℤ)⟧).IsLE (-2) := t.isLE_shift T₁.obj₁ (-1) 1 (-2) (by omega)
  obtain ⟨e₁, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang T₁
    (t.triangleLTGE_distinguished 0 X)
    (hom_bounded_disjoint_eq_zero k _ 0 b (a - 1) (-2) T₁.obj₃ _ le_rfl (Or.inr (by omega)) T₁.mor₃)
  let T₂ := (t.triangleLTGE 1).obj T₁.obj₃
  have : T₂.obj₁.IsGE 0 := inferInstanceAs (((t.truncLT 1).obj T₁.obj₃).IsGE 0)
  have : T₂.obj₁.IsLE 0 := t.isLE_truncLT_obj T₁.obj₃ 1 0 (by omega)
  have : T₂.obj₃.IsGE 1 := inferInstanceAs (((t.truncGE 1).obj T₁.obj₃).IsGE 1)
  have : T₂.obj₃.IsLE b := inferInstanceAs (((t.truncGE 1).obj T₁.obj₃).IsLE b)
  have : (T₂.obj₁⟦(1 : ℤ)⟧).IsGE (-1) := t.isGE_shift T₂.obj₁ 0 1 (-1) (by omega)
  have : (T₂.obj₁⟦(1 : ℤ)⟧).IsLE (-1) := t.isLE_shift T₂.obj₁ 0 1 (-1) (by omega)
  obtain ⟨e₂, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang T₂
    (t.triangleLTGE_distinguished 1 T₁.obj₃)
    (hom_bounded_disjoint_eq_zero k _ 1 b (-1) (-1) T₂.obj₃ _ le_rfl (Or.inr (by omega)) T₂.mor₃)
  obtain ⟨Y, ⟨eY⟩⟩ := _root_.DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T₂.obj₁ 0
  let eX : X ≅ T₁.obj₁ ⊞ (single₀.obj Y ⊞ T₂.obj₃) :=
    e₁.trans (biprod.mapIso (Iso.refl _) (e₂.trans (biprod.mapIso eY (Iso.refl _))))
  let inc : single₀.obj Y ⟶ X := biprod.inl ≫ biprod.inr ≫ eX.inv
  let proj : X ⟶ single₀.obj Y := eX.hom ≫ biprod.snd ≫ biprod.fst
  have hpi : inc ≫ proj = 𝟙 (single₀.obj Y) := by simp [inc, proj, assoc]
  have hidS_cov : ∀ g : S ⟶ X, g ≫ proj ≫ inc = g := fun g ↦ by
    rw [← cancel_mono eX.hom]; apply biprod.hom_ext
    · simp only [inc, proj, assoc, Iso.inv_hom_id_assoc, biprod.inr_fst, comp_zero]
      exact (hom_bounded_disjoint_eq_zero k _ 0 0 a (-1) S T₁.obj₁ le_rfl
        (Or.inr (by omega)) _).symm
    · apply biprod.hom_ext
      · simp [inc, proj, assoc]
      · simp only [inc, proj, assoc, Iso.inv_hom_id_assoc, biprod.inr_snd_assoc, biprod.inl_snd,
          comp_zero]
        exact (hom_bounded_disjoint_eq_zero k _ 0 0 1 b S T₂.obj₃ le_rfl
          (Or.inl (by omega)) _).symm
  have hidS_con : ∀ f : X ⟶ S, proj ≫ inc ≫ f = f := fun f ↦ by
    rw [← cancel_epi eX.inv]; apply biprod.hom_ext'
    · simp only [inc, proj, assoc, Iso.inv_hom_id_assoc, biprod.inl_snd_assoc, zero_comp]
      exact (hom_bounded_disjoint_eq_zero k _ a (-1) 0 0 T₁.obj₁ S le_rfl
        (Or.inl (by omega)) _).symm
    · apply biprod.hom_ext'
      · simp [inc, proj, assoc]
      · simp only [inc, proj, assoc, Iso.inv_hom_id_assoc, biprod.inr_snd_assoc,
          biprod.inr_fst_assoc, zero_comp]
        exact (hom_bounded_disjoint_eq_zero k _ 1 b 0 0 T₂.obj₃ S le_rfl
          (Or.inr (by omega)) _).symm
  let α : (S₀⟦i⟧)⟦0 - i⟧ ≅ S₀ :=
    ((shiftFunctorAdd' D i (0 - i) 0 (by omega)).symm.app S₀).trans ((shiftFunctorZero D ℤ).app S₀)
  let φ : (E ⟶ S₀⟦i⟧) → (X ⟶ S) :=
    fun f ↦ _root_.DerivedCategory.Bounded.ι.map (f⟦0 - i⟧' ≫ α.hom)
  let eCov : (S₀ ⟶ E⟦0 - i⟧) ≃ₗ[k] (V ⟶ Y) :=
    { toFun := fun g ↦ single₀.preimage (_root_.DerivedCategory.Bounded.ι.map g ≫ proj)
      invFun := fun u ↦ _root_.DerivedCategory.Bounded.ι.preimage (X := S₀) (Y := E⟦0 - i⟧)
        (single₀.map u ≫ inc)
      map_add' := fun g₁ g₂ ↦ single₀.map_injective (by
        rw [single₀.map_preimage, single₀.map_add, single₀.map_preimage, single₀.map_preimage,
          _root_.DerivedCategory.Bounded.ι.map_add, Preadditive.add_comp])
      map_smul' := fun c g ↦ single₀.map_injective (by
        rw [single₀.map_preimage, RingHom.id_apply, single₀.map_smul, single₀.map_preimage,
          _root_.DerivedCategory.Bounded.ι.map_smul, _root_.CategoryTheory.Linear.smul_comp])
      left_inv := fun g ↦ _root_.DerivedCategory.Bounded.ι.map_injective (by
        rw [Functor.map_preimage, Functor.map_preimage, assoc, hidS_cov])
      right_inv := fun u ↦ single₀.map_injective (by
        rw [Functor.map_preimage, Functor.map_preimage, assoc, hpi, comp_id]) }
  let eCon : (E ⟶ S₀⟦i⟧) ≃ₗ[k] (Y ⟶ V) :=
    { toFun := fun f ↦ single₀.preimage (inc ≫ φ f)
      invFun := fun u ↦ (shiftFunctor D (0 - i)).preimage
        (_root_.DerivedCategory.Bounded.ι.preimage (X := E⟦0 - i⟧) (Y := S₀)
            (proj ≫ single₀.map u) ≫
          α.inv)
      map_add' := fun f₁ f₂ ↦ single₀.map_injective (by
        rw [single₀.map_preimage, single₀.map_add, single₀.map_preimage, single₀.map_preimage]
        dsimp only [φ]
        rw [Functor.map_add, Preadditive.add_comp, Functor.map_add, Preadditive.comp_add])
      map_smul' := fun c f ↦ single₀.map_injective (by
        rw [single₀.map_preimage, RingHom.id_apply, single₀.map_smul, single₀.map_preimage]
        dsimp only [φ]
        rw [Functor.map_smul, _root_.CategoryTheory.Linear.smul_comp, Functor.map_smul,
          _root_.CategoryTheory.Linear.comp_smul])
      left_inv := fun f ↦ (shiftFunctor D (0 - i)).map_injective (by
        rw [Functor.map_preimage, ← cancel_mono α.hom, assoc, Iso.inv_hom_id, comp_id]
        exact _root_.DerivedCategory.Bounded.ι.map_injective (by
          rw [Functor.map_preimage, Functor.map_preimage, hidS_con]))
      right_inv := fun u ↦ single₀.map_injective (by
        rw [single₀.map_preimage]; dsimp only [φ]
        rw [Functor.map_preimage, Category.assoc (_root_.DerivedCategory.Bounded.ι.preimage _),
          Iso.inv_hom_id, comp_id, _root_.DerivedCategory.Bounded.ι.map_preimage, ← assoc, hpi,
          id_comp]) }
  have hpair : ∀ (f : E ⟶ S₀⟦i⟧) (g : S₀ ⟶ E⟦0 - i⟧),
      _root_.DerivedCategory.Bounded.ι.map
        (yonedaShiftPairing k 0 S₀ E i f g ≫ ((shiftFunctorZero D ℤ).app S₀).hom) =
      single₀.map (eCov g ≫ eCon f) := fun f g ↦ by
    rw [single₀.map_comp, show single₀.map (eCov g) =
        _root_.DerivedCategory.Bounded.ι.map g ≫ proj from
      single₀.map_preimage _, show single₀.map (eCon f) = inc ≫ φ f from single₀.map_preimage _,
      assoc, hidS_con]
    simp [yonedaShiftPairing_apply, φ, α, assoc]; rfl
  refine ⟨Module.Finite.equiv eCon.symm, Module.Finite.equiv eCov.symm,
    fun f hf ↦ ?_, fun g hg ↦ ?_⟩
  · apply eCon.injective; rw [map_zero]; apply FGModuleCat.hom_ext; ext w
    let u : V ⟶ Y := FGModuleCat.ofHom (LinearMap.toSpanSingleton k Y w)
    have h0 : u ≫ eCon f = 0 := single₀.map_injective (by
      have hfg := hpair f (eCov.symm u); rw [hf _, zero_comp, Functor.map_zero] at hfg
      simpa using hfg.symm)
    have h1 := congrArg (fun x : V ⟶ V ↦ x.hom.hom (1 : k)) h0
    change (eCon f).hom.hom (LinearMap.toSpanSingleton k Y w 1) = 0 at h1
    simpa [LinearMap.toSpanSingleton_apply] using h1
  · apply eCov.injective; rw [map_zero]
    have h1 : (eCov g).hom.hom (1 : k) = 0 := by
      let bY := Module.Basis.ofVectorSpace k Y; apply bY.ext_elem; intro j; simp only [map_zero]
      let ψ : Y ⟶ V := FGModuleCat.ofHom (bY.coord j)
      have h0 : eCov g ≫ ψ = 0 := single₀.map_injective (by
        have hfg := hpair (eCon.symm ψ) g; rw [hg _, zero_comp, Functor.map_zero] at hfg
        simpa using hfg.symm)
      have h2 := congrArg (fun x : V ⟶ V ↦ x.hom.hom (1 : k)) h0
      change bY.coord j ((eCov g).hom.hom 1) = 0 at h2; simpa [Module.Basis.coord_apply] using h2
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro c
    have hc : c = c • (1 : k) := by simp
    rw [hc, map_smul, h1, smul_zero]; simp

end FieldDerivedHelpers

/-- **Hypothesis sharpness (`1 ≤ d` cannot be weakened to `d = 0`)**: over any field `k`,
`S₀ = k[0]` in `DerivedCategory.Bounded (FGModuleCat.{u} k)` satisfies `IsAmConfiguration` at
`d = 0`, `HasFiniteProjectiveDim`, and `HasNonDegenerateSerrePairingAt k 0`, yet NO functor
`F : D ⥤ D` can satisfy `F.obj S₀ ≅ S₀⟦1 - 0⟧` and place `F.obj S₀` as the cone of `𝟙 S₀`. -/
theorem not_sphericalTwist_selfShift_at_zero (k : Type u) [Field k] :
    let hD : HasDerivedCategory.{u + 1} (FGModuleCat.{u} k) := HasDerivedCategory.standard _
    let _ := hD; let D := @_root_.DerivedCategory.Bounded (FGModuleCat.{u} k) _ _ hD
    let S₀ : D := (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj
      (FGModuleCat.of k k)
    IsAmConfiguration k 0 (𝟭 D) (fun _ : Fin 1 ↦ S₀) ∧
      HasFiniteProjectiveDim (FGModuleCat.{u} k) S₀ ∧ HasNonDegenerateSerrePairingAt k 0 S₀ ∧
      ¬ ∃ F : D ⥤ D, Nonempty (F.obj S₀ ≅ S₀⟦(1 : ℤ) - 0⟧) ∧
          ∃ (v : S₀ ⟶ F.obj S₀) (w : F.obj S₀ ⟶ S₀⟦(1 : ℤ)⟧),
            Pretriangulated.Triangle.mk (𝟙 S₀) v w ∈ distTriang D := by
  let hD : HasDerivedCategory.{u + 1} (FGModuleCat.{u} k) := HasDerivedCategory.standard _
  let D := @_root_.DerivedCategory.Bounded (FGModuleCat.{u} k) _ _ hD
  let S₀ : D := @fieldSingleZero k _ hD
  have hAm : IsAmConfiguration k 0 (𝟭 D) (fun _ : Fin 1 ↦ S₀) :=
    (isAmConfiguration_fin_one_iff k 0 (𝟭 D) (fun _ : Fin 1 ↦ S₀)).mpr
      (isSpherical_zero_fieldSingleZero k)
  have hProj : HasFiniteProjectiveDim (FGModuleCat.{u} k) S₀ := by
    let P := (CochainComplex.singleFunctor (FGModuleCat.{u} k) 0).obj (FGModuleCat.of k k)
    exact hasFiniteProjectiveDim_single_of_resolution (FGModuleCat.{u} k) (FGModuleCat.of k k) 0 P
      0 0 (fun n ↦ FGModuleCat.projective k (P.X n))
      (fun n hn ↦ HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (FGModuleCat.of k k) n (ne_of_lt hn))
      (fun n hn ↦ HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (FGModuleCat.of k k) n (ne_of_gt hn)) (𝟙 P)
  refine ⟨hAm, hProj, hasNonDegenerateSerrePairingAt_fieldSingleZero k, ?_⟩
  rintro ⟨F, ⟨e⟩, v, w, hTri⟩
  obtain ⟨eZero⟩ := twist_eval_cone_iso F ⟨v, w, hTri⟩
    (Pretriangulated.contractible_distinguished S₀)
  have hZeroS₀ : IsZero S₀ :=
    ((shiftFunctor D (-1 : ℤ)).map_isZero ((isZero_zero D).of_iso (e.symm.trans eZero))).of_iso
      ((shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by omega)).app S₀).symm
  exact not_isZero_fieldSingleZero k hZeroS₀

/-- **Non-existence of $A_2$-configurations on `k[0]` for `1 ≤ d`**: over any field `k`,
`![k[0], k[0]]` cannot form an $A_2$-configuration of $d$-spherical objects for `1 ≤ d`. -/
theorem not_isAmConfiguration_single_pair_field (k : Type u) [Field k] (d : ℤ) (hd : 1 ≤ d) :
    let hD : HasDerivedCategory.{u + 1} (FGModuleCat.{u} k) := HasDerivedCategory.standard _
    let _ := hD; let D := @_root_.DerivedCategory.Bounded (FGModuleCat.{u} k) _ _ hD
    let S₀ : D := (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj
      (FGModuleCat.of k k)
    ∀ ω : D ⥤ D, ¬ IsAmConfiguration k d ω ![S₀, S₀] := by
  dsimp only
  let hD : HasDerivedCategory.{u + 1} (FGModuleCat.{u} k) := HasDerivedCategory.standard _
  intro ω hAm; have hSph := hAm.isSpherical 0; dsimp only [Matrix.cons_val_zero] at hSph
  have hsub : Subsingleton (fieldSingleZero k ⟶ (fieldSingleZero k)⟦d⟧) :=
    subsingleton_of_forall_eq 0 ((isExceptional_fieldSingleZero k).2 d (by omega))
  exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hSph.2.1.2)

end PaperLib.CategoryTheory
