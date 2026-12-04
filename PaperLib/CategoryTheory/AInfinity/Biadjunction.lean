module

public import TauCeti.CategoryTheory.AInfinity.Functor.QuasiEquivalence
public import PaperLib.CategoryTheory.Bicategory.Biadjunction

import TauCeti.CategoryTheory.AInfinity.Basic
import TauCeti.CategoryTheory.AInfinity.Induced
import TauCeti.CategoryTheory.AInfinity.Unit
import TauCeti.CategoryTheory.AInfinity.Functor.Basic
import TauCeti.CategoryTheory.AInfinity.Functor.Comp
import TauCeti.CategoryTheory.AInfinity.Functor.HomotopyCategory
import TauCeti.CategoryTheory.AInfinity.StrictFunctor.Basic
import TauCeti.CategoryTheory.AInfinity.HomotopyCategory
import TauCeti.CategoryTheory.AInfinity.SingleObj
import TauCeti.Algebra.Homology.AInfinity.Algebra.Cohomology
import TauCeti.Algebra.Homology.AInfinity.Algebra.DG
import TauCeti.Algebra.Homology.DG.Algebra.Defs
import TauCeti.Algebra.Homology.SquareZero
import PaperLib.CategoryTheory.HigherDimensional.InternalEquivalence
import PaperLib.CategoryTheory.HigherDimensional.Biequivalence
import PaperLib.CategoryTheory.Bicategory.Biequivalence
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# `A∞` Quasi-Equivalences and Pseudofunctor Biadjunctions

This module develops Hom-cohomology functoriality, transport, and two-out-of-three closure for
`A∞` functors and strict `A∞` functors, together with pseudofunctor coherence modifications,
local-equivalence and biequivalence criteria for biadjunctions, and locally discrete
homotopy-category biadjunctions induced by `A∞` quasi-equivalences.

## Main declarations

1. `homCohomologyMap_id`, `homCohomologyMap_comp`, `strictFunctor_homCohomologyMap_mk`,
   `strictFunctor_comp_homCohomologyMap`, `strictFunctor_totalHom_isQuasiIso_iff`,
   `homCohomEquiv`, `strictFunctorHomCohomEquiv`, `strictFunctor_quasiEquiv_homCohomIso`.
2. `postcompHomCohomology`, `precompHomCohomology`, `homCohomologyEquivOfIso`,
   `quasiFullyFaithful_twoOfThree_left`, `quasiFullyFaithful_twoOfThree_right_of_surjective`,
   `quasiFullyFaithful_twoOfThree_right_of_quasiEquiv`, `quasiEquivalence_twoOfThree_left`,
   `quasiEquivalence_twoOfThree_right`, `strictFunctor_quasiEquivalence_comp`,
   `strictFunctor_quasiEquivalence_twoOfThree_left`,
   `strictFunctor_quasiEquivalence_twoOfThree_right`.
3. `compIdInvCompHomIso`, `compIdHomCompInvIso`, `compAssocInvCompHomIso`,
   `compAssocHomCompInvIso`, `pseudofunctor_compIdAssocInv_coherence`,
   `biadjunctionMapFunctorCompHomEquivIso`, `biadjunction_isLocalEquivalence_left_iff`,
   `biadjunction_isLocalEquivalence_right_iff`, `biadjunction_unitApp_iso_biequivCriterion`,
   `biadjunction_isBiequivalence_left_iff_right`.
4. `functor_toPseudofunctor_isBiequivalence_iff`, `homotopyBiadjunctionOfQuasiEquiv`,
   `aInfinityQuasiEquiv_homotopyBiadjunction`,
   `isQuasiEquivalence_iff_homotopyBiadjunction_criterion`,
   `isQuasiEquivalence_iff_exists_homotopyBiadjunction`.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory.AInfinity.Biadjunction

open TauCeti
open TauCeti.GradedLinearQuiver

universe u₀ u₁ u₂ u₃ u₄ v₀ v₁ v₂ v₃ v₄ w w₁ w₂ w₃ w₄

/-! ### 1. Strict `A∞` Functors and Hom-Cohomology Equivalences -/

section AInfStrictHomCohomology

variable {R : Type w} [CommRing R]
  {A : Type u₀} {B : Type u₁} {C : Type u₂}
  [GradedLinearQuiver.{u₀, v₀, w} R A] [GradedLinearQuiver.{u₁, v₁, w} R B]
  [GradedLinearQuiver.{u₂, v₂, w} R C]
  {𝒜 : AInfinityCategory R A} {ℬ : AInfinityCategory R B} {𝒞 : AInfinityCategory R C}

/-- Functoriality of `homCohomologyMap` on the identity `A∞` functor. -/
theorem homCohomologyMap_id (ℬ : AInfinityCategory R B) (X Y : B) :
    (AInfinityFunctor.id ℬ).homCohomologyMap X Y = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    refine (AInfinityFunctor.homCohomologyMap_mk (AInfinityFunctor.id ℬ) z).trans ?_
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (AInfinityFunctor.id_map_apply ℬ (z : homModule (R := R) X Y)))

/-- Applying the Hom-cohomology map of the identity `A∞` functor acts as the identity. -/
@[simp]
theorem homCohomologyMap_id_apply (ℬ : AInfinityCategory R B) {X Y : B}
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    (AInfinityFunctor.id ℬ).homCohomologyMap X Y c = c :=
  LinearMap.congr_fun (homCohomologyMap_id ℬ X Y) c

/-- Functoriality of `homCohomologyMap` under composition of `A∞` functors. -/
theorem homCohomologyMap_comp (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ)
    (X Y : A) :
    (𝒢.comp ℱ).homCohomologyMap X Y =
      𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y) ∘ₗ ℱ.homCohomologyMap X Y := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    refine (AInfinityFunctor.homCohomologyMap_mk (𝒢.comp ℱ) z).trans
      (Eq.trans ?_ (congrArg (𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y))
        (AInfinityFunctor.homCohomologyMap_mk ℱ z).symm))
    refine Eq.trans ?_ (AInfinityFunctor.homCohomologyMap_mk 𝒢 _).symm
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (AInfinityFunctor.comp_map_apply 𝒢 ℱ (z : homModule (R := R) X Y)))

/-- Applying the Hom-cohomology map of a composite `A∞` functor factors through components. -/
@[simp]
theorem homCohomologyMap_comp_apply (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ)
    {X Y : A}
    (c : (𝒜.homDifferential X Y).homology (𝒜.homDifferential_comp_homDifferential X Y)) :
    (𝒢.comp ℱ).homCohomologyMap X Y c =
      𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y) (ℱ.homCohomologyMap X Y c) :=
  LinearMap.congr_fun (homCohomologyMap_comp 𝒢 ℱ X Y) c

/-- A strict `A∞` functor preserves `homDifferential` cocycles. -/
theorem strictFunctor_map_mem_ker (F : AInfinityStrictFunctor ℬ 𝒞) {X Y : B}
    (f : LinearMap.ker (ℬ.homDifferential X Y)) :
    F.map X Y f ∈ LinearMap.ker (𝒞.homDifferential (F.obj X) (F.obj Y)) := by
  rw [LinearMap.mem_ker, ← F.map_homDifferential X Y f, LinearMap.mem_ker.mp f.2, map_zero]

/-- The Hom-cohomology map of a strict `A∞` functor sends `[f]` to `[F.map X Y f]`. -/
theorem strictFunctor_homCohomologyMap_mk (F : AInfinityStrictFunctor ℬ 𝒞) {X Y : B}
    (f : LinearMap.ker (ℬ.homDifferential X Y)) :
    F.toAInfinityFunctor.homCohomologyMap X Y (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨F.map X Y f, strictFunctor_map_mem_ker F f⟩ :=
  (AInfinityFunctor.homCohomologyMap_mk F.toAInfinityFunctor f).trans
    (congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (F.toAInfinityFunctor_map X Y) f)))

/-- Functoriality of `homCohomologyMap` for strict `A∞` functor composition. -/
theorem strictFunctor_comp_homCohomologyMap (G : AInfinityStrictFunctor ℬ 𝒞)
    (F : AInfinityStrictFunctor 𝒜 ℬ) (X Y : A) :
    (G.comp F).toAInfinityFunctor.homCohomologyMap X Y =
      G.toAInfinityFunctor.homCohomologyMap (F.obj X) (F.obj Y) ∘ₗ
        F.toAInfinityFunctor.homCohomologyMap X Y := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    refine (strictFunctor_homCohomologyMap_mk (G.comp F) z).trans
      (Eq.trans ?_ (congrArg (G.toAInfinityFunctor.homCohomologyMap (F.obj X) (F.obj Y))
        (strictFunctor_homCohomologyMap_mk F z).symm))
    refine Eq.trans ?_ (strictFunctor_homCohomologyMap_mk G _).symm
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (G.comp_map F X Y) z))

/-- Pointwise form of `strictFunctor_comp_homCohomologyMap`. -/
@[simp]
theorem strictFunctor_comp_homCohomologyMap_apply (G : AInfinityStrictFunctor ℬ 𝒞)
    (F : AInfinityStrictFunctor 𝒜 ℬ) {X Y : A}
    (c : (𝒜.homDifferential X Y).homology (𝒜.homDifferential_comp_homDifferential X Y)) :
    (G.comp F).toAInfinityFunctor.homCohomologyMap X Y c =
      G.toAInfinityFunctor.homCohomologyMap (F.obj X) (F.obj Y)
        (F.toAInfinityFunctor.homCohomologyMap X Y c) :=
  LinearMap.congr_fun (strictFunctor_comp_homCohomologyMap G F X Y) c

/-- A strict `A∞` functor's total-algebra morphism is a quasi-isomorphism if and only if the
induced `A∞` functor is quasi-fully faithful. -/
theorem strictFunctor_totalHom_isQuasiIso_iff (F : AInfinityStrictFunctor ℬ 𝒞) :
    F.totalHom.toAInfinityHom.IsQuasiIso ↔ F.toAInfinityFunctor.IsQuasiFullyFaithful := by
  rw [← AInfinityStrictFunctor.toAInfinityFunctor_toAInfinityHom]
  exact (AInfinityFunctor.isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom _).symm

/-- The `R`-linear equivalence on Hom-complex cohomology induced by a quasi-fully faithful
`A∞` functor. -/
noncomputable def homCohomEquiv {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℱ : ℱ.IsQuasiFullyFaithful) (X Y : B) :
    (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y) ≃ₗ[R]
      (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y)).homology
        (𝒞.homDifferential_comp_homDifferential (ℱ.obj X) (ℱ.obj Y)) :=
  LinearEquiv.ofBijective (ℱ.homCohomologyMap X Y)
    ((AInfinityFunctor.isQuasiFullyFaithful_def ℱ).mp hℱ X Y)

/-- Evaluation of `homCohomEquiv` agrees with `homCohomologyMap`. -/
@[simp]
theorem homCohomEquiv_apply {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsQuasiFullyFaithful)
    (X Y : B)
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    homCohomEquiv hℱ X Y c = ℱ.homCohomologyMap X Y c := by
  rw [homCohomEquiv]; exact LinearEquiv.ofBijective_apply _ c

/-- The underlying linear map of `homCohomEquiv` is `homCohomologyMap`. -/
theorem homCohomEquiv_toLinearMap {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℱ : ℱ.IsQuasiFullyFaithful) (X Y : B) :
    (homCohomEquiv hℱ X Y).toLinearMap = ℱ.homCohomologyMap X Y :=
  LinearMap.ext (homCohomEquiv_apply hℱ X Y)

/-- The `R`-linear equivalence on Hom-complex cohomology induced by a quasi-fully faithful
strict `A∞` functor. -/
noncomputable def strictFunctorHomCohomEquiv (F : AInfinityStrictFunctor ℬ 𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiFullyFaithful) (X Y : B) :
    (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y) ≃ₗ[R]
      (𝒞.homDifferential (F.obj X) (F.obj Y)).homology
        (𝒞.homDifferential_comp_homDifferential (F.obj X) (F.obj Y)) :=
  homCohomEquiv hF X Y

/-- Evaluation of `strictFunctorHomCohomEquiv` agrees with `homCohomologyMap`. -/
@[simp]
theorem strictFunctorHomCohomEquiv_apply (F : AInfinityStrictFunctor ℬ 𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiFullyFaithful) (X Y : B)
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    strictFunctorHomCohomEquiv F hF X Y c = F.toAInfinityFunctor.homCohomologyMap X Y c := by
  rw [strictFunctorHomCohomEquiv]; exact homCohomEquiv_apply hF X Y c

/-- Underlying linear map of `strictFunctorHomCohomEquiv`. -/
theorem strictFunctorHomCohomEquiv_toLinearMap (F : AInfinityStrictFunctor ℬ 𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiFullyFaithful) (X Y : B) :
    (strictFunctorHomCohomEquiv F hF X Y).toLinearMap =
      F.toAInfinityFunctor.homCohomologyMap X Y := by
  rw [strictFunctorHomCohomEquiv]; exact homCohomEquiv_toLinearMap hF X Y

/-- Left-inverse cancellation for `strictFunctorHomCohomEquiv`. -/
@[simp]
theorem strictFunctorHomCohomEquiv_symm_apply_apply (F : AInfinityStrictFunctor ℬ 𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiFullyFaithful) (X Y : B)
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    (strictFunctorHomCohomEquiv F hF X Y).symm
        (F.toAInfinityFunctor.homCohomologyMap X Y c) = c := by
  rw [← strictFunctorHomCohomEquiv_apply F hF X Y c]
  exact (strictFunctorHomCohomEquiv F hF X Y).symm_apply_apply c

/-- Right-inverse cancellation for `strictFunctorHomCohomEquiv`. -/
@[simp]
theorem strictFunctorHomCohomEquiv_apply_symm_apply (F : AInfinityStrictFunctor ℬ 𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiFullyFaithful) (X Y : B)
    (d : (𝒞.homDifferential (F.obj X) (F.obj Y)).homology
      (𝒞.homDifferential_comp_homDifferential (F.obj X) (F.obj Y))) :
    F.toAInfinityFunctor.homCohomologyMap X Y
        ((strictFunctorHomCohomEquiv F hF X Y).symm d) = d := by
  rw [← strictFunctorHomCohomEquiv_apply F hF X Y]
  exact (strictFunctorHomCohomEquiv F hF X Y).apply_symm_apply d

/-- Any strict `A∞` quasi-equivalence induces bijections and `R`-linear equivalences on all
Hom-complex cohomology modules, a quasi-isomorphism on total algebras, and an equivalence on
homotopy categories. -/
theorem strictFunctor_quasiEquiv_homCohomIso (h𝒞 : 𝒞.CohomologicallyUnital)
    (F : AInfinityStrictFunctor ℬ 𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiEquivalence h𝒞) :
    (∀ X Y : B, Function.Bijective (F.toAInfinityFunctor.homCohomologyMap X Y)) ∧
      (∀ X Y : B, ∃ e : (ℬ.homDifferential X Y).homology
          (ℬ.homDifferential_comp_homDifferential X Y) ≃ₗ[R]
            (𝒞.homDifferential (F.obj X) (F.obj Y)).homology
              (𝒞.homDifferential_comp_homDifferential (F.obj X) (F.obj Y)),
        e.toLinearMap = F.toAInfinityFunctor.homCohomologyMap X Y) ∧
      F.totalHom.toAInfinityHom.IsQuasiIso ∧
      (AInfinityFunctor.mapHomotopyCategory hF.cohomologicallyUnital h𝒞
        hF.isQuasiFullyFaithful.isUnital).IsEquivalence :=
  ⟨(AInfinityFunctor.isQuasiFullyFaithful_def _).mp hF.isQuasiFullyFaithful,
    fun X Y ↦ ⟨homCohomEquiv hF.isQuasiFullyFaithful X Y,
      homCohomEquiv_toLinearMap hF.isQuasiFullyFaithful X Y⟩,
    (strictFunctor_totalHom_isQuasiIso_iff F).mpr hF.isQuasiFullyFaithful,
    hF.isEquivalence_mapHomotopyCategory hF.cohomologicallyUnital⟩

end AInfStrictHomCohomology

/-! ### 2. Hom-Cohomology Transport and Two-out-of-Three Closure -/

section HomCohomologyTransport

variable {R : Type w} [CommRing R] {B : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R B]
  (ℬ : AInfinityCategory R B)

private theorem homDifferential_comp_of_left_closed {X Y Z : B}
    {g : homModule (R := R) Y Z} (hg : g ∈ ℬ.homCyclesZero Y Z) :
    ℬ.comp X Y Z g ∘ₗ ℬ.homDifferential X Y = ℬ.homDifferential X Z ∘ₗ ℬ.comp X Y Z g := by
  obtain ⟨hg0, hdg⟩ := ℬ.mem_homCyclesZero.mp hg
  ext f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ℬ.homDifferential_comp hg0 f, hdg,
    LinearMap.map_zero₂, zero_add, negOnePowCast_zero, one_smul]

private theorem homDifferential_comp_of_right_closed {X Y Z : B}
    {f : homModule (R := R) X Y} (hf : ℬ.homDifferential X Y f = 0) :
    (ℬ.comp X Y Z).flip f ∘ₗ ℬ.homDifferential Y Z =
      ℬ.homDifferential X Z ∘ₗ (ℬ.comp X Y Z).flip f := by
  refine (grading (R := R) Y Z).linearMap_ext fun p g hg ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, ℬ.homDifferential_comp hg f, hf,
    map_zero, smul_zero, add_zero]

private theorem comp_assoc_sub_mem_range {W X Y Z : B}
    {h : homModule (R := R) Y Z} {g : homModule (R := R) X Y} {f : homModule (R := R) W X}
    (hh : ℬ.homDifferential Y Z h = 0) (hg : ℬ.homDifferential X Y g = 0)
    (hf : ℬ.homDifferential W X f = 0) :
    ℬ.comp W X Z (ℬ.comp X Y Z h g) f - ℬ.comp W Y Z h (ℬ.comp W X Y g f) ∈
      LinearMap.range (ℬ.homDifferential W Z) := by
  have hhc := ℬ.homInclusion_mem_cycles hh
  have hgc := ℬ.homInclusion_mem_cycles hg
  have hfc := ℬ.homInclusion_mem_cycles hf
  have hassoc := ℬ.toAInfinityAlgebra.cohomologyMul_assoc
    (ℬ.toAInfinityAlgebra.cohomologyClass hhc)
    (ℬ.toAInfinityAlgebra.cohomologyClass hgc)
    (ℬ.toAInfinityAlgebra.cohomologyClass hfc)
  rw [ℬ.toAInfinityAlgebra.cohomologyMul_cohomologyClass hhc hgc,
    ℬ.toAInfinityAlgebra.cohomologyMul_cohomologyClass hgc hfc,
    ℬ.toAInfinityAlgebra.cohomologyMul_cohomologyClass _ hfc,
    ℬ.toAInfinityAlgebra.cohomologyMul_cohomologyClass hhc _,
    ℬ.toAInfinityAlgebra.cohomologyClass_eq_iff, ℬ.toAInfinityAlgebra.boundaries_def] at hassoc
  obtain ⟨u, hu⟩ := hassoc
  refine ⟨homProjection W Z u, ?_⟩
  have hu' := congrArg (homProjection W Z) hu
  rwa [ℬ.homProjection_differential, ← ℬ.homInclusion_comp, ← ℬ.homInclusion_comp,
    ← ℬ.homInclusion_comp, ← ℬ.homInclusion_comp, ← map_sub,
    homProjection_homInclusion] at hu'

/-- Postcomposition on all-degree Hom-cohomology by a closed degree-zero morphism `g : Y ⟶ Z`. -/
noncomputable def postcompHomCohomology (X : B) {Y Z : B} {g : homModule (R := R) Y Z}
    (hg : g ∈ ℬ.homCyclesZero Y Z) :
    (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y) →ₗ[R]
      (ℬ.homDifferential X Z).homology (ℬ.homDifferential_comp_homDifferential X Z) :=
  LinearMap.homologyMap (ℬ.comp X Y Z g) _ _ (homDifferential_comp_of_left_closed ℬ hg)

/-- Action of `postcompHomCohomology` on homology classes. -/
@[simp]
theorem postcompHomCohomology_mk (X : B) {Y Z : B} {g : homModule (R := R) Y Z}
    (hg : g ∈ ℬ.homCyclesZero Y Z) (k : LinearMap.ker (ℬ.homDifferential X Y)) :
    postcompHomCohomology ℬ X hg (Submodule.Quotient.mk k) =
      Submodule.Quotient.mk ⟨ℬ.comp X Y Z g k,
        ℬ.homDifferential_comp_eq_zero (ℬ.mem_homCyclesZero.mp hg).2
          (LinearMap.mem_ker.mp k.2)⟩ := by
  rw [postcompHomCohomology]; exact LinearMap.homologyMap_mk _ _ _ _ k

/-- Precomposition on all-degree Hom-cohomology by a closed degree-zero morphism `f : W ⟶ X`. -/
noncomputable def precompHomCohomology {W X : B} (Z : B) {f : homModule (R := R) W X}
    (hf : f ∈ ℬ.homCyclesZero W X) :
    (ℬ.homDifferential X Z).homology (ℬ.homDifferential_comp_homDifferential X Z) →ₗ[R]
      (ℬ.homDifferential W Z).homology (ℬ.homDifferential_comp_homDifferential W Z) :=
  LinearMap.homologyMap ((ℬ.comp W X Z).flip f) _ _
    (homDifferential_comp_of_right_closed ℬ (ℬ.mem_homCyclesZero.mp hf).2)

/-- Action of `precompHomCohomology` on homology classes. -/
@[simp]
theorem precompHomCohomology_mk {W X : B} (Z : B) {f : homModule (R := R) W X}
    (hf : f ∈ ℬ.homCyclesZero W X) (k : LinearMap.ker (ℬ.homDifferential X Z)) :
    precompHomCohomology ℬ Z hf (Submodule.Quotient.mk k) =
      Submodule.Quotient.mk ⟨ℬ.comp W X Z k f,
        ℬ.homDifferential_comp_eq_zero (LinearMap.mem_ker.mp k.2)
          (ℬ.mem_homCyclesZero.mp hf).2⟩ := by
  rw [precompHomCohomology]; exact LinearMap.homologyMap_mk _ _ _ _ k

/-- Postcomposition on Hom-cohomology respects composition up to boundaries. -/
theorem postcompHomCohomology_comp (W : B) {X Y Z : B} {h : homModule (R := R) Y Z}
    {g : homModule (R := R) X Y} (hh : h ∈ ℬ.homCyclesZero Y Z)
    (hg : g ∈ ℬ.homCyclesZero X Y)
    (c : (ℬ.homDifferential W X).homology (ℬ.homDifferential_comp_homDifferential W X)) :
    postcompHomCohomology ℬ W hh (postcompHomCohomology ℬ W hg c) =
      postcompHomCohomology ℬ W (ℬ.comp_mem_homCyclesZero hh hg) c := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [postcompHomCohomology_mk, postcompHomCohomology_mk, postcompHomCohomology_mk,
      Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    simpa only [Submodule.coe_sub, neg_sub] using
      neg_mem (comp_assoc_sub_mem_range ℬ (ℬ.mem_homCyclesZero.mp hh).2
        (ℬ.mem_homCyclesZero.mp hg).2 (LinearMap.mem_ker.mp k.2))

/-- Precomposition on Hom-cohomology respects composition (contravariantly) up to boundaries. -/
theorem precompHomCohomology_comp {W X Y : B} (Z : B) {g : homModule (R := R) X Y}
    {f : homModule (R := R) W X} (hg : g ∈ ℬ.homCyclesZero X Y)
    (hf : f ∈ ℬ.homCyclesZero W X)
    (c : (ℬ.homDifferential Y Z).homology (ℬ.homDifferential_comp_homDifferential Y Z)) :
    precompHomCohomology ℬ Z hf (precompHomCohomology ℬ Z hg c) =
      precompHomCohomology ℬ Z (ℬ.comp_mem_homCyclesZero hg hf) c := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [precompHomCohomology_mk, precompHomCohomology_mk, precompHomCohomology_mk,
      Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    exact comp_assoc_sub_mem_range ℬ (LinearMap.mem_ker.mp k.2)
      (ℬ.mem_homCyclesZero.mp hg).2 (ℬ.mem_homCyclesZero.mp hf).2

/-- Postcomposition by a morphism cohomologous to a cohomological unit acts as the identity. -/
theorem postcompHomCohomology_eq_id_of_sub_mem_range
    {e : ∀ X : B, homModule (R := R) X X} (he : ℬ.CohomologicalUnits e)
    (X Y : B) {u : homModule (R := R) Y Y} (hu : u ∈ ℬ.homCyclesZero Y Y)
    (hue : u - e Y ∈ LinearMap.range (ℬ.homDifferential Y Y))
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    postcompHomCohomology ℬ X hu c = c := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [postcompHomCohomology_mk, Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    have h1 := ℬ.comp_mem_range_homDifferential_of_left hue (LinearMap.mem_ker.mp k.2)
    have h2 := he.left_unit X Y k (LinearMap.mem_ker.mp k.2)
    convert add_mem h1 h2 using 1
    simp only [Submodule.coe_sub, LinearMap.map_sub₂]; abel

/-- Precomposition by a morphism cohomologous to a cohomological unit acts as the identity. -/
theorem precompHomCohomology_eq_id_of_sub_mem_range
    {e : ∀ X : B, homModule (R := R) X X} (he : ℬ.CohomologicalUnits e)
    (X Y : B) {u : homModule (R := R) X X} (hu : u ∈ ℬ.homCyclesZero X X)
    (hue : u - e X ∈ LinearMap.range (ℬ.homDifferential X X))
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    precompHomCohomology ℬ Y hu c = c := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [precompHomCohomology_mk, Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    have h1 := ℬ.comp_mem_range_homDifferential_of_right (LinearMap.mem_ker.mp k.2) hue
    have h2 := he.right_unit X Y k (LinearMap.mem_ker.mp k.2)
    convert add_mem h1 h2 using 1
    simp only [Submodule.coe_sub, map_sub]; abel

/-- Postcomposition and precomposition on Hom-cohomology commute up to associativity. -/
theorem postcompHomCohomology_precompHomCohomology {W X Y Z : B}
    {g : homModule (R := R) Y Z} {f : homModule (R := R) W X}
    (hg : g ∈ ℬ.homCyclesZero Y Z) (hf : f ∈ ℬ.homCyclesZero W X)
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    postcompHomCohomology ℬ W hg (precompHomCohomology ℬ Y hf c) =
      precompHomCohomology ℬ Z hf (postcompHomCohomology ℬ X hg c) := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [precompHomCohomology_mk, postcompHomCohomology_mk,
      postcompHomCohomology_mk, precompHomCohomology_mk,
      Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    simpa only [Submodule.coe_sub, neg_sub] using
      neg_mem (comp_assoc_sub_mem_range ℬ (ℬ.mem_homCyclesZero.mp hg).2
        (LinearMap.mem_ker.mp k.2) (ℬ.mem_homCyclesZero.mp hf).2)

private theorem iso_homOf_witnesses (hℬ : ℬ.CohomologicallyUnital) {Y Z : B}
    {g : homModule (R := R) Y Z} (hg : g ∈ ℬ.homCyclesZero Y Z)
    (_hgIso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg))
    {eB : ∀ X : B, homModule (R := R) X X} (heB : ℬ.CohomologicalUnits eB) :
    ∃ g' : homModule (R := R) Z Y, g' ∈ ℬ.homCyclesZero Z Y ∧
      (ℬ.comp Y Z Y g' g - eB Y ∈ LinearMap.range (ℬ.homDifferential Y Y)) ∧
      (ℬ.comp Z Y Z g g' - eB Z ∈ LinearMap.range (ℬ.homDifferential Z Z)) := by
  let i := asIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg)
  obtain ⟨g', hg', hg'eq⟩ := AInfinityHomotopyCategory.exists_homOf_eq (h𝒞 := hℬ) i.inv
  refine ⟨g', hg', ?_, ?_⟩
  · have h0 : AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg ≫ i.inv = 𝟙 _ := i.hom_inv_id
    rw [← hg'eq, AInfinityHomotopyCategory.homOf_comp,
      ← AInfinityHomotopyCategory.homOf_unit (h𝒞 := hℬ) heB Y,
      AInfinityHomotopyCategory.homOf_eq_iff] at h0
    exact ⟨h0.choose, h0.choose_spec⟩
  · have h0 : i.inv ≫ AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg = 𝟙 _ := i.inv_hom_id
    rw [← hg'eq, AInfinityHomotopyCategory.homOf_comp,
      ← AInfinityHomotopyCategory.homOf_unit (h𝒞 := hℬ) heB Z,
      AInfinityHomotopyCategory.homOf_eq_iff] at h0
    exact ⟨h0.choose, h0.choose_spec⟩

private theorem postcompHomCohomology_bijective_of_homOf_isIso
    (hℬ : ℬ.CohomologicallyUnital) (X Y Z : B) {g : homModule (R := R) Y Z}
    (hg : g ∈ ℬ.homCyclesZero Y Z)
    (hgIso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg)) :
    Function.Bijective (postcompHomCohomology ℬ X hg) := by
  obtain ⟨eB, heB⟩ := ℬ.cohomologicallyUnital_iff.mp hℬ
  obtain ⟨g', hg', h1, h2⟩ := iso_homOf_witnesses ℬ hℬ hg hgIso heB
  refine Function.bijective_iff_has_inverse.mpr
    ⟨postcompHomCohomology ℬ X hg', fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [postcompHomCohomology_comp]
    exact postcompHomCohomology_eq_id_of_sub_mem_range ℬ heB X Y _ h1 c
  · rw [postcompHomCohomology_comp]
    exact postcompHomCohomology_eq_id_of_sub_mem_range ℬ heB X Z _ h2 c

private theorem precompHomCohomology_bijective_of_homOf_isIso
    (hℬ : ℬ.CohomologicallyUnital) (W X Z : B) {f : homModule (R := R) W X}
    (hf : f ∈ ℬ.homCyclesZero W X)
    (hfIso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) f hf)) :
    Function.Bijective (precompHomCohomology ℬ Z hf) := by
  obtain ⟨eB, heB⟩ := ℬ.cohomologicallyUnital_iff.mp hℬ
  obtain ⟨f', hf', h1, h2⟩ := iso_homOf_witnesses ℬ hℬ hf hfIso heB
  refine Function.bijective_iff_has_inverse.mpr
    ⟨precompHomCohomology ℬ Z hf', fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [precompHomCohomology_comp]
    exact precompHomCohomology_eq_id_of_sub_mem_range ℬ heB X Z _ h2 c
  · rw [precompHomCohomology_comp]
    exact precompHomCohomology_eq_id_of_sub_mem_range ℬ heB W Z _ h1 c

/-- Isomorphism-induced linear equivalence on Hom-cohomology in the covariant slot. -/
noncomputable def postcompHomCohomEquivOfIso (hℬ : ℬ.CohomologicallyUnital) (X : B)
    {Y Z : B} (e : AInfinityHomotopyCategory.of (h𝒞 := hℬ) Y ≅ .of Z) :
    (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y) ≃ₗ[R]
      (ℬ.homDifferential X Z).homology (ℬ.homDifferential_comp_homDifferential X Z) :=
  let hEx := AInfinityHomotopyCategory.exists_homOf_eq (h𝒞 := hℬ) e.hom
  LinearEquiv.ofBijective (postcompHomCohomology ℬ X hEx.choose_spec.choose)
    (postcompHomCohomology_bijective_of_homOf_isIso ℬ hℬ X Y Z _
      (by rw [hEx.choose_spec.choose_spec]; infer_instance))

/-- Isomorphism-induced linear equivalence on Hom-cohomology in the contravariant slot. -/
noncomputable def precompHomCohomEquivOfIso (hℬ : ℬ.CohomologicallyUnital) {W X : B}
    (Z : B) (e : AInfinityHomotopyCategory.of (h𝒞 := hℬ) W ≅ .of X) :
    (ℬ.homDifferential X Z).homology (ℬ.homDifferential_comp_homDifferential X Z) ≃ₗ[R]
      (ℬ.homDifferential W Z).homology (ℬ.homDifferential_comp_homDifferential W Z) :=
  let hEx := AInfinityHomotopyCategory.exists_homOf_eq (h𝒞 := hℬ) e.hom
  LinearEquiv.ofBijective (precompHomCohomology ℬ Z hEx.choose_spec.choose)
    (precompHomCohomology_bijective_of_homOf_isIso ℬ hℬ W X Z _
      (by rw [hEx.choose_spec.choose_spec]; infer_instance))

/-- Transporting all-degree Hom-cohomology along isomorphisms `X₁ ≅ Y₁` and `X₂ ≅ Y₂` in `H⁰(ℬ)`.
-/
noncomputable def homCohomologyEquivOfIso (hℬ : ℬ.CohomologicallyUnital)
    {X₁ X₂ Y₁ Y₂ : B}
    (e₁ : AInfinityHomotopyCategory.of (h𝒞 := hℬ) X₁ ≅ .of Y₁)
    (e₂ : AInfinityHomotopyCategory.of (h𝒞 := hℬ) X₂ ≅ .of Y₂) :
    (ℬ.homDifferential X₁ X₂).homology (ℬ.homDifferential_comp_homDifferential X₁ X₂) ≃ₗ[R]
      (ℬ.homDifferential Y₁ Y₂).homology (ℬ.homDifferential_comp_homDifferential Y₁ Y₂) :=
  (postcompHomCohomEquivOfIso ℬ hℬ X₁ e₂).trans (precompHomCohomEquivOfIso ℬ hℬ Y₂ e₁.symm)

/-- Naturality of `homCohomologyMap` with respect to `postcompHomCohomology`. -/
theorem homCohomologyMap_postcompHomCohomology {D : Type u₂}
    [GradedLinearQuiver.{u₂, v₂, w} R D] {𝒞 : AInfinityCategory R D}
    (𝒢 : AInfinityFunctor ℬ 𝒞) (X : B) {Y Z : B} {g : homModule (R := R) Y Z}
    (hg : g ∈ ℬ.homCyclesZero Y Z)
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    𝒢.homCohomologyMap X Z (postcompHomCohomology ℬ X hg c) =
      postcompHomCohomology 𝒞 (𝒢.obj X) (𝒢.map_mem_homCyclesZero hg)
        (𝒢.homCohomologyMap X Y c) := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [postcompHomCohomology_mk, AInfinityFunctor.homCohomologyMap_mk,
      AInfinityFunctor.homCohomologyMap_mk, postcompHomCohomology_mk,
      Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    exact 𝒢.map_comp_sub_comp_mem_range (ℬ.mem_homCyclesZero.mp hg).2 (LinearMap.mem_ker.mp k.2)

/-- Naturality of `homCohomologyMap` with respect to `precompHomCohomology`. -/
theorem homCohomologyMap_precompHomCohomology {D : Type u₂}
    [GradedLinearQuiver.{u₂, v₂, w} R D] {𝒞 : AInfinityCategory R D}
    (𝒢 : AInfinityFunctor ℬ 𝒞) {W X : B} (Z : B) {f : homModule (R := R) W X}
    (hf : f ∈ ℬ.homCyclesZero W X)
    (c : (ℬ.homDifferential X Z).homology (ℬ.homDifferential_comp_homDifferential X Z)) :
    𝒢.homCohomologyMap W Z (precompHomCohomology ℬ Z hf c) =
      precompHomCohomology 𝒞 (𝒢.obj Z) (𝒢.map_mem_homCyclesZero hf)
        (𝒢.homCohomologyMap X Z c) := by
  induction c using Submodule.Quotient.induction_on with
  | H k =>
    rw [precompHomCohomology_mk, AInfinityFunctor.homCohomologyMap_mk,
      AInfinityFunctor.homCohomologyMap_mk, precompHomCohomology_mk,
      Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
    exact 𝒢.map_comp_sub_comp_mem_range (LinearMap.mem_ker.mp k.2) (ℬ.mem_homCyclesZero.mp hf).2

end HomCohomologyTransport

section TwoOfThree

variable {R : Type w} [CommRing R]
  {A : Type u₀} {B : Type u₁} {C : Type u₂}
  [GradedLinearQuiver.{u₀, v₀, w} R A] [GradedLinearQuiver.{u₁, v₁, w} R B]
  [GradedLinearQuiver.{u₂, v₂, w} R C]
  {𝒜 : AInfinityCategory R A} {ℬ : AInfinityCategory R B} {𝒞 : AInfinityCategory R C}

private theorem homCohomologyMap_comp_bijective_iff
    {ℱ : AInfinityFunctor 𝒜 ℬ} {𝒢 : AInfinityFunctor ℬ 𝒞} (X Y : A) :
    Function.Bijective (fun c ↦ 𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y)
        (ℱ.homCohomologyMap X Y c)) ↔
      Function.Bijective ((𝒢.comp ℱ).homCohomologyMap X Y) :=
  iff_of_eq (congrArg Function.Bijective
    (funext fun c ↦ (homCohomologyMap_comp_apply 𝒢 ℱ c).symm))

/-- Two-out-of-three (left cancellation) for `IsQuasiFullyFaithful`. -/
theorem quasiFullyFaithful_twoOfThree_left
    {ℱ : AInfinityFunctor 𝒜 ℬ} {𝒢 : AInfinityFunctor ℬ 𝒞}
    (h𝒢 : 𝒢.IsQuasiFullyFaithful) (hcomp : (𝒢.comp ℱ).IsQuasiFullyFaithful) :
    ℱ.IsQuasiFullyFaithful := by
  rw [AInfinityFunctor.isQuasiFullyFaithful_def]
  intro X Y
  have hc := (homCohomologyMap_comp_bijective_iff X Y).mpr
    ((AInfinityFunctor.isQuasiFullyFaithful_def _).mp hcomp X Y)
  exact (Function.Bijective.of_comp_iff'
    ((AInfinityFunctor.isQuasiFullyFaithful_def _).mp h𝒢 (ℱ.obj X) (ℱ.obj Y))
    (ℱ.homCohomologyMap X Y)).1 hc

/-- Two-out-of-three (right cancellation under object surjectivity) for
`IsQuasiFullyFaithful`. -/
theorem quasiFullyFaithful_twoOfThree_right_of_surjective
    {ℱ : AInfinityFunctor 𝒜 ℬ} {𝒢 : AInfinityFunctor ℬ 𝒞}
    (hℱ : ℱ.IsQuasiFullyFaithful) (hsurj : Function.Surjective ℱ.obj)
    (hcomp : (𝒢.comp ℱ).IsQuasiFullyFaithful) :
    𝒢.IsQuasiFullyFaithful := by
  rw [AInfinityFunctor.isQuasiFullyFaithful_def]
  intro Y₁ Y₂
  obtain ⟨X₁, rfl⟩ := hsurj Y₁
  obtain ⟨X₂, rfl⟩ := hsurj Y₂
  have hc := (homCohomologyMap_comp_bijective_iff X₁ X₂).mpr
    ((AInfinityFunctor.isQuasiFullyFaithful_def _).mp hcomp X₁ X₂)
  exact (Function.Bijective.of_comp_iff (𝒢.homCohomologyMap (ℱ.obj X₁) (ℱ.obj X₂))
    ((AInfinityFunctor.isQuasiFullyFaithful_def _).mp hℱ X₁ X₂)).1 hc

private theorem postcompHomCohomology_bijective_map
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {𝒢 : AInfinityFunctor ℬ 𝒞} (h𝒢u : 𝒢.IsUnital) (X Y Z : B)
    {g : homModule (R := R) Y Z} (hg : g ∈ ℬ.homCyclesZero Y Z)
    (hgIso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg)) :
    Function.Bijective
      (postcompHomCohomology 𝒞 (𝒢.obj X) (𝒢.map_mem_homCyclesZero hg)) := by
  let H := AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 h𝒢u
  have hgIsoC : IsIso (H.map (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) g hg)) := H.map_isIso _
  rw [AInfinityFunctor.mapHomotopyCategory_map_homOf] at hgIsoC
  exact postcompHomCohomology_bijective_of_homOf_isIso 𝒞 h𝒞 (𝒢.obj X) (𝒢.obj Y) (𝒢.obj Z)
    (𝒢.map_mem_homCyclesZero hg) hgIsoC

private theorem precompHomCohomology_bijective_map
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {𝒢 : AInfinityFunctor ℬ 𝒞} (h𝒢u : 𝒢.IsUnital) (W X Z : B)
    {f : homModule (R := R) W X} (hf : f ∈ ℬ.homCyclesZero W X)
    (hfIso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) f hf)) :
    Function.Bijective
      (precompHomCohomology 𝒞 (𝒢.obj Z) (𝒢.map_mem_homCyclesZero hf)) := by
  let H := AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 h𝒢u
  have hfIsoC : IsIso (H.map (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) f hf)) := H.map_isIso _
  rw [AInfinityFunctor.mapHomotopyCategory_map_homOf] at hfIsoC
  exact precompHomCohomology_bijective_of_homOf_isIso 𝒞 h𝒞 (𝒢.obj W) (𝒢.obj X) (𝒢.obj Z)
    (𝒢.map_mem_homCyclesZero hf) hfIsoC

/-- Two-out-of-three (right cancellation from a quasi-equivalence `ℱ`) for
`IsQuasiFullyFaithful`, using all-degree Hom-cohomology transport along `H⁰(ℬ)` isomorphisms
via `map_comp_sub_comp_mem_range` and `CohomologicalUnits`. -/
theorem quasiFullyFaithful_twoOfThree_right_of_quasiEquiv
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor 𝒜 ℬ} {𝒢 : AInfinityFunctor ℬ 𝒞}
    (h𝒢u : 𝒢.IsUnital) (hℱ : ℱ.IsQuasiEquivalence hℬ)
    (hcomp : (𝒢.comp ℱ).IsQuasiFullyFaithful) :
    𝒢.IsQuasiFullyFaithful := by
  rw [AInfinityFunctor.isQuasiFullyFaithful_def]
  intro Y₁ Y₂
  obtain ⟨X₁, ⟨e₁⟩⟩ := hℱ.exists_iso Y₁
  obtain ⟨X₂, ⟨e₂⟩⟩ := hℱ.exists_iso Y₂
  obtain ⟨u₁, hu₁, hu₁eq⟩ := AInfinityHomotopyCategory.exists_homOf_eq (h𝒞 := hℬ) e₁.inv
  obtain ⟨u₂, hu₂, hu₂eq⟩ := AInfinityHomotopyCategory.exists_homOf_eq (h𝒞 := hℬ) e₂.hom
  have hu₁Iso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) u₁ hu₁) := by
    rw [hu₁eq]; infer_instance
  have hu₂Iso : IsIso (AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) u₂ hu₂) := by
    rw [hu₂eq]; infer_instance
  have hBase : Function.Bijective (𝒢.homCohomologyMap (ℱ.obj X₁) (ℱ.obj X₂)) :=
    (Function.Bijective.of_comp_iff (𝒢.homCohomologyMap (ℱ.obj X₁) (ℱ.obj X₂))
      ((AInfinityFunctor.isQuasiFullyFaithful_def _).mp hℱ.isQuasiFullyFaithful X₁ X₂)).1
      ((homCohomologyMap_comp_bijective_iff X₁ X₂).mpr
        ((AInfinityFunctor.isQuasiFullyFaithful_def _).mp hcomp X₁ X₂))
  have hBpost := postcompHomCohomology_bijective_of_homOf_isIso ℬ hℬ
    (ℱ.obj X₁) (ℱ.obj X₂) Y₂ hu₂ hu₂Iso
  have hBpre := precompHomCohomology_bijective_of_homOf_isIso ℬ hℬ Y₁ (ℱ.obj X₁) Y₂ hu₁ hu₁Iso
  have hCpost := postcompHomCohomology_bijective_map hℬ h𝒞 h𝒢u
    (ℱ.obj X₁) (ℱ.obj X₂) Y₂ hu₂ hu₂Iso
  have hCpre := precompHomCohomology_bijective_map hℬ h𝒞 h𝒢u Y₁ (ℱ.obj X₁) Y₂ hu₁ hu₁Iso
  have hComm : 𝒢.homCohomologyMap Y₁ Y₂ ∘
        (precompHomCohomology ℬ Y₂ hu₁ ∘ postcompHomCohomology ℬ (ℱ.obj X₁) hu₂) =
      (precompHomCohomology 𝒞 (𝒢.obj Y₂) (𝒢.map_mem_homCyclesZero hu₁) ∘
          postcompHomCohomology 𝒞 (𝒢.obj (ℱ.obj X₁)) (𝒢.map_mem_homCyclesZero hu₂)) ∘
        𝒢.homCohomologyMap (ℱ.obj X₁) (ℱ.obj X₂) := by
    funext c; simp only [Function.comp_apply]
    rw [homCohomologyMap_precompHomCohomology ℬ 𝒢 Y₂ hu₁,
      homCohomologyMap_postcompHomCohomology ℬ 𝒢 (ℱ.obj X₁) hu₂]
  have hRHS := (hCpre.comp hCpost).comp hBase
  rw [← hComm] at hRHS
  exact (Function.Bijective.of_comp_iff (𝒢.homCohomologyMap Y₁ Y₂) (hBpre.comp hBpost)).1 hRHS

/-- Two-out-of-three (left cancellation) for `IsQuasiEquivalence`. -/
theorem quasiEquivalence_twoOfThree_left (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor 𝒜 ℬ} {𝒢 : AInfinityFunctor ℬ 𝒞}
    (h𝒢 : 𝒢.IsQuasiEquivalence h𝒞) (hcomp : (𝒢.comp ℱ).IsQuasiEquivalence h𝒞) :
    ℱ.IsQuasiEquivalence h𝒢.cohomologicallyUnital := by
  refine AInfinityFunctor.isQuasiEquivalence_iff.mpr
    ⟨quasiFullyFaithful_twoOfThree_left h𝒢.isQuasiFullyFaithful hcomp.isQuasiFullyFaithful,
      fun Y ↦ ?_⟩
  obtain ⟨X, ⟨e⟩⟩ := hcomp.exists_iso (𝒢.obj Y)
  let hℬ := h𝒢.cohomologicallyUnital
  let H := AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 h𝒢.isQuasiFullyFaithful.isUnital
  have : H.Full := h𝒢.isQuasiFullyFaithful.full_mapHomotopyCategory hℬ h𝒞
  have : H.Faithful := h𝒢.isQuasiFullyFaithful.faithful_mapHomotopyCategory hℬ h𝒞
  exact ⟨X, ⟨H.preimageIso (e : H.obj (.of (ℱ.obj X)) ≅ H.obj (.of Y))⟩⟩

/-- Two-out-of-three (right cancellation) for `IsQuasiEquivalence`. -/
theorem quasiEquivalence_twoOfThree_right
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor 𝒜 ℬ} {𝒢 : AInfinityFunctor ℬ 𝒞}
    (h𝒢u : 𝒢.IsUnital) (hℱ : ℱ.IsQuasiEquivalence hℬ)
    (hcomp : (𝒢.comp ℱ).IsQuasiEquivalence h𝒞) :
    𝒢.IsQuasiEquivalence h𝒞 := by
  refine AInfinityFunctor.isQuasiEquivalence_iff.mpr
    ⟨quasiFullyFaithful_twoOfThree_right_of_quasiEquiv hℬ h𝒞 h𝒢u hℱ
      hcomp.isQuasiFullyFaithful, fun Z ↦ ?_⟩
  obtain ⟨X, ⟨e⟩⟩ := hcomp.exists_iso Z
  exact ⟨ℱ.obj X, ⟨e⟩⟩

private theorem strictFunctor_comp_isQuasiEquivalence_iff
    (h𝒞 : 𝒞.CohomologicallyUnital)
    (G : AInfinityStrictFunctor ℬ 𝒞) (F : AInfinityStrictFunctor 𝒜 ℬ) :
    (G.comp F).toAInfinityFunctor.IsQuasiEquivalence h𝒞 ↔
      (G.toAInfinityFunctor.comp F.toAInfinityFunctor).IsQuasiEquivalence h𝒞 := by
  have hEq (X Y : A) :
      (G.comp F).toAInfinityFunctor.homCohomologyMap X Y =
        (G.toAInfinityFunctor.comp F.toAInfinityFunctor).homCohomologyMap X Y :=
    (strictFunctor_comp_homCohomologyMap G F X Y).trans
      (homCohomologyMap_comp G.toAInfinityFunctor F.toAInfinityFunctor X Y).symm
  rw [AInfinityFunctor.isQuasiEquivalence_iff, AInfinityFunctor.isQuasiEquivalence_iff,
    AInfinityFunctor.isQuasiFullyFaithful_def, AInfinityFunctor.isQuasiFullyFaithful_def]
  exact and_congr
    (forall₂_congr fun X Y ↦ iff_of_eq (congrArg (Function.Bijective ∘ DFunLike.coe) (hEq X Y)))
    (forall_congr' fun Z ↦ Iff.rfl)

/-- Composition of strict `A∞` quasi-equivalences is a strict `A∞` quasi-equivalence. -/
theorem strictFunctor_quasiEquivalence_comp
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {F : AInfinityStrictFunctor 𝒜 ℬ} {G : AInfinityStrictFunctor ℬ 𝒞}
    (hG : G.toAInfinityFunctor.IsQuasiEquivalence h𝒞)
    (hF : F.toAInfinityFunctor.IsQuasiEquivalence hℬ) :
    (G.comp F).toAInfinityFunctor.IsQuasiEquivalence h𝒞 :=
  (strictFunctor_comp_isQuasiEquivalence_iff h𝒞 G F).mpr (hG.comp hF)

/-- Two-out-of-three (left cancellation) for strict `A∞` quasi-equivalences. -/
theorem strictFunctor_quasiEquivalence_twoOfThree_left (h𝒞 : 𝒞.CohomologicallyUnital)
    {F : AInfinityStrictFunctor 𝒜 ℬ} {G : AInfinityStrictFunctor ℬ 𝒞}
    (hG : G.toAInfinityFunctor.IsQuasiEquivalence h𝒞)
    (hcomp : (G.comp F).toAInfinityFunctor.IsQuasiEquivalence h𝒞) :
    F.toAInfinityFunctor.IsQuasiEquivalence hG.cohomologicallyUnital :=
  quasiEquivalence_twoOfThree_left h𝒞 hG
    ((strictFunctor_comp_isQuasiEquivalence_iff h𝒞 G F).mp hcomp)

/-- Two-out-of-three (right cancellation) for strict `A∞` quasi-equivalences. -/
theorem strictFunctor_quasiEquivalence_twoOfThree_right
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {F : AInfinityStrictFunctor 𝒜 ℬ} {G : AInfinityStrictFunctor ℬ 𝒞}
    (hGu : G.toAInfinityFunctor.IsUnital)
    (hF : F.toAInfinityFunctor.IsQuasiEquivalence hℬ)
    (hcomp : (G.comp F).toAInfinityFunctor.IsQuasiEquivalence h𝒞) :
    G.toAInfinityFunctor.IsQuasiEquivalence h𝒞 :=
  quasiEquivalence_twoOfThree_right hℬ h𝒞 hGu hF
    ((strictFunctor_comp_isQuasiEquivalence_iff h𝒞 G F).mp hcomp)

end TwoOfThree

/-! ### 3. Pseudofunctor Coherence and Biadjunction-to-Biequivalence Criterion -/

section PseudofunctorCoherence

open _root_.CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {E : Type u₄} [Bicategory.{w₄, v₄} E]

private lemma unitor_isoMk_naturality {X : Type u₁} [Bicategory.{w₁, v₁} X]
    {a b : X} (m : a ⟶ b) :
    m ◁ (λ_ (𝟙 b)).hom ≫ (ρ_ m ≪≫ (λ_ m).symm).hom =
      ((α_ _ _ _).inv ≫ ((ρ_ m ≪≫ (λ_ m).symm).hom ▷ 𝟙 b) ≫ (α_ _ _ _).hom ≫
        (𝟙 a ◁ (ρ_ m ≪≫ (λ_ m).symm).hom) ≫ (α_ _ _ _).inv) ≫ (λ_ (𝟙 a)).hom ▷ m := by
  simp

/-- Explicit invertible modification `compIdInv R ≫ compIdHom R ≅ 𝟙 R`. -/
def compIdInvCompHomIso (R : C ⥤ᵖ B) :
    Pseudofunctor.compIdInv R ≫ Pseudofunctor.compIdHom R ≅ 𝟙 R :=
  Pseudofunctor.StrongTrans.isoMk (fun a ↦ λ_ (𝟙 (R.obj a))) fun f ↦
    unitor_isoMk_naturality (R.map f)

@[simp] theorem compIdInvCompHomIso_hom_as_app (R : C ⥤ᵖ B) (a : C) :
    (compIdInvCompHomIso R).hom.as.app a = (λ_ (𝟙 (R.obj a))).hom := by
  rw [compIdInvCompHomIso]; rfl

@[simp] theorem compIdInvCompHomIso_inv_as_app (R : C ⥤ᵖ B) (a : C) :
    (compIdInvCompHomIso R).inv.as.app a = (λ_ (𝟙 (R.obj a))).inv := by
  rw [compIdInvCompHomIso]; rfl

/-- Explicit invertible modification
`compIdHom R ≫ compIdInv R ≅ 𝟙 (R.comp (Pseudofunctor.id B))`. -/
def compIdHomCompInvIso (R : C ⥤ᵖ B) :
    Pseudofunctor.compIdHom R ≫ Pseudofunctor.compIdInv R ≅
      𝟙 (R.comp (Pseudofunctor.id B)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a ↦ λ_ (𝟙 (R.obj a))) fun f ↦
    unitor_isoMk_naturality (R.map f)

@[simp] theorem compIdHomCompInvIso_hom_as_app (R : C ⥤ᵖ B) (a : C) :
    (compIdHomCompInvIso R).hom.as.app a = (λ_ (𝟙 (R.obj a))).hom := by
  rw [compIdHomCompInvIso]; rfl

@[simp] theorem compIdHomCompInvIso_inv_as_app (R : C ⥤ᵖ B) (a : C) :
    (compIdHomCompInvIso R).inv.as.app a = (λ_ (𝟙 (R.obj a))).inv := by
  rw [compIdHomCompInvIso]; rfl

/-- Explicit invertible modification
`compAssocInv F G H ≫ compAssocHom F G H ≅ 𝟙 (F.comp (G.comp H))`. -/
def compAssocInvCompHomIso (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    Pseudofunctor.compAssocInv F G H ≫ Pseudofunctor.compAssocHom F G H ≅
      𝟙 (F.comp (G.comp H)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a ↦ λ_ (𝟙 (H.obj (G.obj (F.obj a))))) fun f ↦
    unitor_isoMk_naturality (H.map (G.map (F.map f)))

@[simp] theorem compAssocInvCompHomIso_hom_as_app (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E)
    (a : B) :
    (compAssocInvCompHomIso F G H).hom.as.app a = (λ_ (𝟙 (H.obj (G.obj (F.obj a))))).hom := by
  rw [compAssocInvCompHomIso]; rfl

@[simp] theorem compAssocInvCompHomIso_inv_as_app (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E)
    (a : B) :
    (compAssocInvCompHomIso F G H).inv.as.app a = (λ_ (𝟙 (H.obj (G.obj (F.obj a))))).inv := by
  rw [compAssocInvCompHomIso]; rfl

/-- Explicit invertible modification
`compAssocHom F G H ≫ compAssocInv F G H ≅ 𝟙 ((F.comp G).comp H)`. -/
def compAssocHomCompInvIso (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    Pseudofunctor.compAssocHom F G H ≫ Pseudofunctor.compAssocInv F G H ≅
      𝟙 ((F.comp G).comp H) :=
  Pseudofunctor.StrongTrans.isoMk (fun a ↦ λ_ (𝟙 (H.obj (G.obj (F.obj a))))) fun f ↦
    unitor_isoMk_naturality (H.map (G.map (F.map f)))

@[simp] theorem compAssocHomCompInvIso_hom_as_app (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E)
    (a : B) :
    (compAssocHomCompInvIso F G H).hom.as.app a = (λ_ (𝟙 (H.obj (G.obj (F.obj a))))).hom := by
  rw [compAssocHomCompInvIso]; rfl

@[simp] theorem compAssocHomCompInvIso_inv_as_app (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E)
    (a : B) :
    (compAssocHomCompInvIso F G H).inv.as.app a = (λ_ (𝟙 (H.obj (G.obj (F.obj a))))).inv := by
  rw [compAssocHomCompInvIso]; rfl

/-- `Pseudofunctor.compIdInv R` is an internal equivalence in the functor bicategory. -/
theorem compIdInv_isEquivalence (R : C ⥤ᵖ B) :
    Bicategory.IsEquivalence (Pseudofunctor.compIdInv R) :=
  (Bicategory.isEquivalence_iff_exists_quasiInverse (Pseudofunctor.compIdInv R)).mpr
    ⟨Pseudofunctor.compIdHom R, ⟨(compIdInvCompHomIso R).symm⟩, ⟨compIdHomCompInvIso R⟩⟩

/-- `Pseudofunctor.compAssocInv F G H` is an internal equivalence in the functor bicategory. -/
theorem compAssocInv_isEquivalence (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    Bicategory.IsEquivalence (Pseudofunctor.compAssocInv F G H) :=
  (Bicategory.isEquivalence_iff_exists_quasiInverse (Pseudofunctor.compAssocInv F G H)).mpr
    ⟨Pseudofunctor.compAssocHom F G H,
      ⟨(compAssocInvCompHomIso F G H).symm⟩, ⟨compAssocHomCompInvIso F G H⟩⟩

/-- Combined coherence bundle for `Pseudofunctor.compIdInv` and `Pseudofunctor.compAssocInv`. -/
theorem pseudofunctor_compIdAssocInv_coherence
    (R : C ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    Bicategory.IsEquivalence (Pseudofunctor.compIdInv R) ∧
      Bicategory.IsEquivalence (Pseudofunctor.compAssocInv F G H) ∧
      Nonempty (Pseudofunctor.compIdInv R ≫ Pseudofunctor.compIdHom R ≅ 𝟙 R) ∧
      Nonempty (Pseudofunctor.compIdHom R ≫ Pseudofunctor.compIdInv R ≅
        𝟙 (R.comp (Pseudofunctor.id B))) ∧
      Nonempty (Pseudofunctor.compAssocInv F G H ≫ Pseudofunctor.compAssocHom F G H ≅
        𝟙 (F.comp (G.comp H))) ∧
      Nonempty (Pseudofunctor.compAssocHom F G H ≫ Pseudofunctor.compAssocInv F G H ≅
        𝟙 ((F.comp G).comp H)) :=
  ⟨compIdInv_isEquivalence R, compAssocInv_isEquivalence F G H,
    ⟨compIdInvCompHomIso R⟩, ⟨compIdHomCompInvIso R⟩,
    ⟨compAssocInvCompHomIso F G H⟩, ⟨compAssocHomCompInvIso F G H⟩⟩

end PseudofunctorCoherence

section BiadjunctionCriterion

open _root_.CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Naturality isomorphism relating `L.mapFunctor` composed with the forward transpose
`adj.homEquivFunctor` to postcomposition with `adj.unitApp`. -/
noncomputable def biadjunctionMapFunctorCompHomEquivIso
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) (b₁ b₂ : B) :
    L.mapFunctor b₁ b₂ ⋙ adj.homEquivFunctor b₁ (L.obj b₂) ≅
      Bicategory.postcomp b₁ (adj.unitApp b₂) :=
  NatIso.ofComponents (fun f ↦ (adj.unitNat f).symm) fun {f g} α ↦ by
    change adj.unitApp b₁ ◁ R.map₂ (L.map₂ α) ≫ (adj.unitNat g).inv =
      (adj.unitNat f).inv ≫ α ▷ adj.unitApp b₂
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (adj.unit.naturality_naturality α).symm

@[simp] theorem biadjunctionMapFunctorCompHomEquivIso_app
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) {b₁ b₂ : B} (f : b₁ ⟶ b₂) :
    (biadjunctionMapFunctorCompHomEquivIso adj b₁ b₂).app f = (adj.unitNat f).symm := by
  rw [biadjunctionMapFunctorCompHomEquivIso]; rfl

/-- Dual naturality isomorphism relating `R.mapFunctor` composed with the backward transpose
`adj.homEquivInverse` to precomposition with `adj.counitApp`. -/
noncomputable def biadjunctionMapFunctorCompHomEquivInverseIso
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) (c₁ c₂ : C) :
    R.mapFunctor c₁ c₂ ⋙ adj.homEquivInverse (R.obj c₁) c₂ ≅
      Bicategory.precomp c₂ (adj.counitApp c₁) :=
  NatIso.ofComponents (fun g ↦ adj.counitNat g) fun β ↦
    adj.counit.naturality_naturality β

@[simp] theorem biadjunctionMapFunctorCompHomEquivInverseIso_app
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) {c₁ c₂ : C} (g : c₁ ⟶ c₂) :
    (biadjunctionMapFunctorCompHomEquivInverseIso adj c₁ c₂).app g = adj.counitNat g := by
  rw [biadjunctionMapFunctorCompHomEquivInverseIso]; rfl

/-- In a biadjunction `L ⊣ᵖ R`, `L` is a local equivalence if and only if every unit component
`adj.unitApp b` is an internal equivalence. -/
theorem biadjunction_isLocalEquivalence_left_iff
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) :
    L.IsLocalEquivalence ↔ ∀ b : B, Bicategory.IsEquivalence (adj.unitApp b) := by
  rw [Pseudofunctor.isLocalEquivalence_iff]
  constructor
  · intro hL b; rw [Bicategory.isEquivalence_iff_forall_postcomp]; intro b₁
    have : (L.mapFunctor b₁ b).IsEquivalence := hL b₁ b
    have : (adj.homEquivFunctor b₁ (L.obj b)).IsEquivalence :=
      (adj.homEquivalence b₁ (L.obj b)).isEquivalence_functor
    exact Functor.isEquivalence_of_iso (biadjunctionMapFunctorCompHomEquivIso adj b₁ b)
  · intro hu b₁ b₂
    have : Bicategory.IsEquivalence (adj.unitApp b₂) := hu b₂
    have : (L.mapFunctor b₁ b₂ ⋙ adj.homEquivFunctor b₁ (L.obj b₂)).IsEquivalence :=
      Functor.isEquivalence_of_iso (biadjunctionMapFunctorCompHomEquivIso adj b₁ b₂).symm
    have : (adj.homEquivFunctor b₁ (L.obj b₂)).IsEquivalence :=
      (adj.homEquivalence b₁ (L.obj b₂)).isEquivalence_functor
    exact Functor.isEquivalence_of_comp_right (L.mapFunctor b₁ b₂)
      (adj.homEquivFunctor b₁ (L.obj b₂))

/-- When every unit component of `L ⊣ᵖ R` is an internal equivalence, `L` detects
`2`-isomorphisms between `1`-morphisms. -/
theorem biadjunction_nonempty_iso_map_iff_of_isEquivalence_unitApp
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R)
    (hu : ∀ b : B, Bicategory.IsEquivalence (adj.unitApp b))
    {a b : B} (f g : a ⟶ b) :
    Nonempty (L.map f ≅ L.map g) ↔ Nonempty (f ≅ g) :=
  have : L.IsLocalEquivalence := (biadjunction_isLocalEquivalence_left_iff adj).mpr hu
  Pseudofunctor.nonempty_iso_map_iff L f g

/-- In a biadjunction `L ⊣ᵖ R`, `R` is a local equivalence if and only if every counit component
`adj.counitApp c` is an internal equivalence. -/
theorem biadjunction_isLocalEquivalence_right_iff
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) :
    R.IsLocalEquivalence ↔ ∀ c : C, Bicategory.IsEquivalence (adj.counitApp c) := by
  rw [Pseudofunctor.isLocalEquivalence_iff]
  constructor
  · intro hR c; rw [Bicategory.isEquivalence_iff_forall_precomp]; intro c₂
    have : (R.mapFunctor c c₂).IsEquivalence := hR c c₂
    have : (adj.homEquivInverse (R.obj c) c₂).IsEquivalence :=
      (adj.homEquivalence (R.obj c) c₂).isEquivalence_inverse
    exact Functor.isEquivalence_of_iso (biadjunctionMapFunctorCompHomEquivInverseIso adj c c₂)
  · intro hc c₁ c₂
    have : Bicategory.IsEquivalence (adj.counitApp c₁) := hc c₁
    have : (R.mapFunctor c₁ c₂ ⋙ adj.homEquivInverse (R.obj c₁) c₂).IsEquivalence :=
      Functor.isEquivalence_of_iso
        (biadjunctionMapFunctorCompHomEquivInverseIso adj c₁ c₂).symm
    have : (adj.homEquivInverse (R.obj c₁) c₂).IsEquivalence :=
      (adj.homEquivalence (R.obj c₁) c₂).isEquivalence_inverse
    exact Functor.isEquivalence_of_comp_right (R.mapFunctor c₁ c₂)
      (adj.homEquivInverse (R.obj c₁) c₂)

private def precompPostcompAssociatorIso {X : Type u₃} [Bicategory.{w₃, v₃} X]
    {a y z c : X} (e : a ≌ y) (u : z ⟶ c) :
    (Bicategory.precompEquivalence z e).functor ⋙ Bicategory.postcomp a u ≅
      Bicategory.postcomp y u ⋙ (Bicategory.precompEquivalence c e).functor :=
  NatIso.ofComponents (fun f ↦ α_ e.hom f u) fun θ ↦ associator_naturality_middle e.hom θ u

private def postcompPrecompAssociatorIso {X : Type u₃} [Bicategory.{w₃, v₃} X]
    {a b c y : X} (u : a ⟶ b) (e : c ≌ y) :
    Bicategory.precomp c u ⋙ (Bicategory.postcompEquivalence a e).functor ≅
      (Bicategory.postcompEquivalence b e).functor ⋙ Bicategory.precomp y u :=
  NatIso.ofComponents (fun g ↦ α_ u g e.hom) fun θ ↦ associator_naturality_middle u θ e.hom

/-- **Biadjunction-to-biequivalence criterion (left adjoint)**: in a biadjunction `L ⊣ᵖ R`, `L` is
a biequivalence pseudofunctor if and only if every unit component `adj.unitApp b` and every counit
component `adj.counitApp c` is an internal equivalence. -/
theorem biadjunction_unitApp_iso_biequivCriterion
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) :
    L.IsBiequivalence ↔
      (∀ b : B, Bicategory.IsEquivalence (adj.unitApp b)) ∧
        (∀ c : C, Bicategory.IsEquivalence (adj.counitApp c)) := by
  rw [Pseudofunctor.isBiequivalence_iff, biadjunction_isLocalEquivalence_left_iff adj]
  constructor
  · rintro ⟨hBiess, hLocal⟩
    refine ⟨hLocal, fun c ↦ ?_⟩
    rw [Bicategory.isEquivalence_iff_forall_postcomp]; intro y
    obtain ⟨a, ⟨e⟩⟩ := hBiess.exists_equivalence y
    have hL : L.IsLocalEquivalence := (biadjunction_isLocalEquivalence_left_iff adj).mpr hLocal
    have : (L.mapFunctor a (R.obj c)).IsEquivalence := hL.isEquivalence_mapFunctor a (R.obj c)
    have : (L.mapFunctor a (R.obj c) ⋙
        Bicategory.postcomp (L.obj a) (adj.counitApp c)).IsEquivalence :=
      (adj.homEquivalence a c).isEquivalence_inverse
    have : (Bicategory.postcomp (L.obj a) (adj.counitApp c)).IsEquivalence :=
      Functor.isEquivalence_of_comp_left (L.mapFunctor a (R.obj c)) _
    have : (Bicategory.precompEquivalence (L.obj (R.obj c)) e).functor.IsEquivalence :=
      (Bicategory.precompEquivalence _ e).isEquivalence_functor
    have : (Bicategory.precompEquivalence c e).functor.IsEquivalence :=
      (Bicategory.precompEquivalence _ e).isEquivalence_functor
    have : (Bicategory.postcomp y (adj.counitApp c) ⋙
        (Bicategory.precompEquivalence c e).functor).IsEquivalence :=
      Functor.isEquivalence_of_iso (precompPostcompAssociatorIso e (adj.counitApp c))
    exact Functor.isEquivalence_of_comp_right (Bicategory.postcomp y (adj.counitApp c))
      (Bicategory.precompEquivalence c e).functor
  · rintro ⟨hu, hc⟩
    refine ⟨⟨fun c ↦ ⟨R.obj c, ⟨?_⟩⟩⟩, hu⟩
    have : Bicategory.IsEquivalence (adj.counitApp c) := hc c
    exact Bicategory.IsEquivalence.asEquivalence (adj.counitApp c)

/-- Symmetric biadjunction-to-biequivalence criterion for the right adjoint `R`. -/
theorem biadjunction_counitApp_iso_biequivCriterion
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) :
    R.IsBiequivalence ↔
      (∀ b : B, Bicategory.IsEquivalence (adj.unitApp b)) ∧
        (∀ c : C, Bicategory.IsEquivalence (adj.counitApp c)) := by
  rw [Pseudofunctor.isBiequivalence_iff, biadjunction_isLocalEquivalence_right_iff adj]
  constructor
  · rintro ⟨hBiess, hLocal⟩
    refine ⟨fun b ↦ ?_, hLocal⟩
    rw [Bicategory.isEquivalence_iff_forall_precomp]; intro y
    obtain ⟨c, ⟨e⟩⟩ := hBiess.exists_equivalence y
    have hR : R.IsLocalEquivalence := (biadjunction_isLocalEquivalence_right_iff adj).mpr hLocal
    have : (R.mapFunctor (L.obj b) c).IsEquivalence := hR.isEquivalence_mapFunctor (L.obj b) c
    have : (R.mapFunctor (L.obj b) c ⋙
        Bicategory.precomp (R.obj c) (adj.unitApp b)).IsEquivalence :=
      (adj.homEquivalence b c).isEquivalence_functor
    have : (Bicategory.precomp (R.obj c) (adj.unitApp b)).IsEquivalence :=
      Functor.isEquivalence_of_comp_left (R.mapFunctor (L.obj b) c) _
    have : (Bicategory.postcompEquivalence b e).functor.IsEquivalence :=
      (Bicategory.postcompEquivalence b e).isEquivalence_functor
    have : (Bicategory.postcompEquivalence (R.obj (L.obj b)) e).functor.IsEquivalence :=
      (Bicategory.postcompEquivalence _ e).isEquivalence_functor
    have : ((Bicategory.postcompEquivalence (R.obj (L.obj b)) e).functor ⋙
        Bicategory.precomp y (adj.unitApp b)).IsEquivalence :=
      Functor.isEquivalence_of_iso (postcompPrecompAssociatorIso (adj.unitApp b) e)
    exact Functor.isEquivalence_of_comp_left
      (Bicategory.postcompEquivalence (R.obj (L.obj b)) e).functor
      (Bicategory.precomp y (adj.unitApp b))
  · rintro ⟨hu, hc⟩
    refine ⟨⟨fun b ↦ ⟨L.obj b, ⟨?_⟩⟩⟩, hc⟩
    have : Bicategory.IsEquivalence (adj.unitApp b) := hu b
    exact (Bicategory.IsEquivalence.asEquivalence (adj.unitApp b)).symm

/-- In any biadjunction `L ⊣ᵖ R`, `L` is a biequivalence if and only if `R` is a biequivalence.
-/
theorem biadjunction_isBiequivalence_left_iff_right
    {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Pseudofunctor.Biadjunction L R) :
    L.IsBiequivalence ↔ R.IsBiequivalence :=
  (biadjunction_unitApp_iso_biequivCriterion adj).trans
    (biadjunction_counitApp_iso_biequivCriterion adj).symm

end BiadjunctionCriterion

/-! ### 4. Homotopy-Category Biadjunction Bridge and Concrete Witnesses -/

section HomotopyBiadjunctionBridge

open _root_.CategoryTheory.Bicategory

/-- For a `1`-functor `F : C ⥤ D`, `F.toPseudofunctor` is biessentially surjective if and only if
`F` is essentially surjective. -/
theorem functor_toPseudofunctor_isBiessSurj_iff
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.toPseudofunctor.IsBiessSurj ↔ F.EssSurj := by
  constructor
  · intro h
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := h.exists_equivalence (LocallyDiscrete.mk Y)
    exact ⟨X.as, ⟨⟨e.hom.as, e.inv.as,
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.unit.inv),
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.counit.hom)⟩⟩⟩
  · intro h
    refine ⟨fun ⟨Y⟩ ↦ ?_⟩
    let iso : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
    have hIso : Bicategory.IsEquivalence iso.hom.toLoc :=
      (Bicategory.isEquivalence_toLoc_iff iso.hom).mpr inferInstance
    exact ⟨LocallyDiscrete.mk (F.objPreimage Y),
      ⟨@Bicategory.IsEquivalence.asEquivalence _ _ _ _ iso.hom.toLoc hIso⟩⟩

/-- For a `1`-functor `F : C ⥤ D`, `F.toPseudofunctor` is a local equivalence if and only if
`F` is faithful and full. -/
theorem functor_toPseudofunctor_isLocalEquivalence_iff
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.toPseudofunctor.IsLocalEquivalence ↔ F.Faithful ∧ F.Full := by
  rw [Pseudofunctor.isLocalEquivalence_iff_locallyFull_locallyFaithful_locallyEssSurj,
    Functor.isLocallyFull_toPseudofunctor_iff, Functor.isLocallyEssSurj_toPseudofunctor_iff]
  exact ⟨fun ⟨hFull, _, hEss⟩ ↦ ⟨hFull, hEss⟩,
    fun ⟨hFull, hEss⟩ ↦ ⟨hFull, Functor.isLocallyFaithful_toPseudofunctor F, hEss⟩⟩

/-- A `1`-functor `F : C ⥤ D` lifts to a biequivalence `F.toPseudofunctor` between locally
discrete bicategories if and only if `F` is an equivalence of `1`-categories. -/
theorem functor_toPseudofunctor_isBiequivalence_iff
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.toPseudofunctor.IsBiequivalence ↔ F.IsEquivalence := by
  rw [Pseudofunctor.isBiequivalence_iff, functor_toPseudofunctor_isBiessSurj_iff,
    functor_toPseudofunctor_isLocalEquivalence_iff]
  exact ⟨fun ⟨hEss, hFaith, hFull⟩ ↦ ⟨hFaith, hFull, hEss⟩,
    fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩⟩

variable {R : Type w} [CommRing R] {B : Type u₁} {C : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R B] [GradedLinearQuiver.{u₂, v₂, w} R C]
  {ℬ : AInfinityCategory R B} {𝒞 : AInfinityCategory R C}

/-- Construct the locally discrete biadjunction induced by the homotopy-category equivalence of an
`A∞` quasi-equivalence `ℱ`. -/
noncomputable def homotopyBiadjunctionOfQuasiEquiv
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsQuasiEquivalence h𝒞) :
    Pseudofunctor.Biadjunction
      (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isQuasiFullyFaithful.isUnital).toPseudofunctor
      (@Functor.inv _ _ _ _
        (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isQuasiFullyFaithful.isUnital)
        (hℱ.isEquivalence_mapHomotopyCategory hℬ)).toPseudofunctor :=
  let H := AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isQuasiFullyFaithful.isUnital
  let _ : H.IsEquivalence := hℱ.isEquivalence_mapHomotopyCategory hℬ
  Adjunction.toBiadjunction
    (@Functor.asEquivalence _ _ _ _ H (hℱ.isEquivalence_mapHomotopyCategory hℬ)).toAdjunction

/-- Any `A∞` quasi-equivalence induces a locally discrete biadjunction satisfying the unit/counit
biequivalence criterion, making both `H⁰(ℱ).toPseudofunctor` and its quasi-inverse
biequivalences. -/
theorem aInfinityQuasiEquiv_homotopyBiadjunction
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsQuasiEquivalence h𝒞) :
    (∀ b, Bicategory.IsEquivalence ((homotopyBiadjunctionOfQuasiEquiv hℬ h𝒞 hℱ).unitApp b)) ∧
      (∀ c, Bicategory.IsEquivalence
        ((homotopyBiadjunctionOfQuasiEquiv hℬ h𝒞 hℱ).counitApp c)) ∧
      (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞
        hℱ.isQuasiFullyFaithful.isUnital).toPseudofunctor.IsBiequivalence ∧
      (@Functor.inv _ _ _ _
        (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isQuasiFullyFaithful.isUnital)
        (hℱ.isEquivalence_mapHomotopyCategory hℬ)).toPseudofunctor.IsBiequivalence := by
  have hEquiv := hℱ.isEquivalence_mapHomotopyCategory hℬ
  have hL : (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞
      hℱ.isQuasiFullyFaithful.isUnital).toPseudofunctor.IsBiequivalence :=
    (functor_toPseudofunctor_isBiequivalence_iff _).mpr hEquiv
  obtain ⟨hu, hc⟩ :=
    (biadjunction_unitApp_iso_biequivCriterion (homotopyBiadjunctionOfQuasiEquiv hℬ h𝒞 hℱ)).mp hL
  exact ⟨hu, hc, hL,
    (biadjunction_isBiequivalence_left_iff_right
      (homotopyBiadjunctionOfQuasiEquiv hℬ h𝒞 hℱ)).mp hL⟩

/-- A quasi-fully faithful `A∞` functor `ℱ` is a quasi-equivalence if and only if
`(mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).toPseudofunctor` is a biequivalence. -/
theorem isQuasiEquivalence_iff_homotopyBiadjunction_criterion
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsQuasiFullyFaithful) :
    ℱ.IsQuasiEquivalence h𝒞 ↔
      (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).toPseudofunctor.IsBiequivalence := by
  have hFull := hℱ.full_mapHomotopyCategory hℬ h𝒞
  have hFaith := hℱ.faithful_mapHomotopyCategory hℬ h𝒞
  rw [hℱ.isQuasiEquivalence_iff_essSurj hℬ, functor_toPseudofunctor_isBiequivalence_iff]
  exact ⟨fun hEss ↦ ⟨hFaith, hFull, hEss⟩, fun _ ↦ inferInstance⟩

/-- Complementary biadjunction characterization of `A∞` quasi-equivalences among quasi-fully
faithful functors. -/
theorem isQuasiEquivalence_iff_exists_homotopyBiadjunction
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsQuasiFullyFaithful) :
    ℱ.IsQuasiEquivalence h𝒞 ↔
      ∃ (Q : LocallyDiscrete (AInfinityHomotopyCategory 𝒞 h𝒞) ⥤ᵖ
          LocallyDiscrete (AInfinityHomotopyCategory ℬ hℬ))
        (adj : Pseudofunctor.Biadjunction
          (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).toPseudofunctor Q),
        (∀ b, Bicategory.IsEquivalence (adj.unitApp b)) ∧
          (∀ c, Bicategory.IsEquivalence (adj.counitApp c)) := by
  rw [isQuasiEquivalence_iff_homotopyBiadjunction_criterion hℬ h𝒞 hℱ]
  constructor
  · intro hL
    have : (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).IsEquivalence :=
      (functor_toPseudofunctor_isBiequivalence_iff _).mp hL
    let adj := Adjunction.toBiadjunction
      (AInfinityFunctor.mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).asEquivalence.toAdjunction
    exact ⟨_, adj, (biadjunction_unitApp_iso_biequivCriterion adj).mp hL⟩
  · rintro ⟨Q, adj, huc⟩; exact (biadjunction_unitApp_iso_biequivCriterion adj).mpr huc

end HomotopyBiadjunctionBridge

section NonVacuityWitnesses

open scoped Pseudofunctor.StrongTrans

/-- Non-degenerate witness (a): `LocallyDiscrete.idBiadjunction` on `Discrete (Fin 2)`. -/
private theorem witness_locallyDiscrete_idBiadjunction :
    Nontrivial (LocallyDiscrete (Discrete (Fin 2))) ∧
      ((𝟭 (Discrete (Fin 2))).toPseudofunctor.IsBiequivalence ↔
        (∀ b, Bicategory.IsEquivalence (LocallyDiscrete.idBiadjunction.unitApp b)) ∧
        (∀ c, Bicategory.IsEquivalence (LocallyDiscrete.idBiadjunction.counitApp c))) ∧
      (𝟭 (Discrete (Fin 2))).toPseudofunctor.IsBiequivalence ∧
      (∀ b, Bicategory.IsEquivalence (LocallyDiscrete.idBiadjunction.unitApp b)) ∧
      (∀ c, Bicategory.IsEquivalence (LocallyDiscrete.idBiadjunction.counitApp c)) ∧
      Bicategory.IsEquivalence
        (Pseudofunctor.compIdInv (𝟭 (Discrete (Fin 2))).toPseudofunctor) ∧
      Bicategory.IsEquivalence
        (Pseudofunctor.compAssocInv (𝟭 (Discrete (Fin 2))).toPseudofunctor
          (𝟭 (Discrete (Fin 2))).toPseudofunctor (𝟭 (Discrete (Fin 2))).toPseudofunctor) := by
  have : Nontrivial (Discrete (Fin 2)) :=
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ by have h01 : (0 : Fin 2) = 1 := congrArg Discrete.as h; omega⟩
  have hBieq : (𝟭 (Discrete (Fin 2))).toPseudofunctor.IsBiequivalence :=
    (functor_toPseudofunctor_isBiequivalence_iff (𝟭 (Discrete (Fin 2)))).mpr inferInstance
  have hCrit := biadjunction_unitApp_iso_biequivCriterion LocallyDiscrete.idBiadjunction
  obtain ⟨hu, hc⟩ := hCrit.mp hBieq
  have hCoh := pseudofunctor_compIdAssocInv_coherence
    (𝟭 (Discrete (Fin 2))).toPseudofunctor (𝟭 (Discrete (Fin 2))).toPseudofunctor
    (𝟭 (Discrete (Fin 2))).toPseudofunctor (𝟭 (Discrete (Fin 2))).toPseudofunctor
  exact ⟨inferInstance, hCrit, hBieq, hu, hc, hCoh.1, hCoh.2.1⟩

private theorem cohomologicalUnits_of_strictUnit
    {R : Type w} [CommRing R] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
    {𝒞 : AInfinityCategory R C} {e : ∀ X : C, homModule (R := R) X X}
    (h : 𝒞.StrictUnit e) : 𝒞.CohomologicalUnits e where
  cycle X := 𝒞.mem_homCyclesZero.mpr ⟨h.degree_zero X, h.homDifferential_eq_zero X⟩
  left_unit X Y f _ := by rw [h.binary_left, sub_self]; exact zero_mem _
  right_unit X Y f _ := by rw [h.binary_right, sub_self]; exact zero_mem _

/-- Concrete nontrivial witness over any `[CommRing R] [Nontrivial R]` for
`strictFunctor_quasiEquiv_homCohomIso` and `quasiFullyFaithful_twoOfThree_left`. -/
private theorem witness_aInfinityStrictFunctor_quasiEquiv_of_nontrivial
    (R : Type w) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (D : Type)
      (_ : GradedLinearQuiver.{0, w, w} R C) (_ : GradedLinearQuiver.{0, w, w} R D)
      (𝒞 : AInfinityCategory R C) (ℬ : AInfinityCategory R D)
      (h𝒞 : 𝒞.CohomologicallyUnital) (hℬ : ℬ.CohomologicallyUnital)
      (F : AInfinityStrictFunctor 𝒞 ℬ) (G : AInfinityStrictFunctor ℬ 𝒞),
      Nontrivial D ∧
      (∃ (X : C) (e : homModule (R := R) X X), e ≠ 0 ∧ 𝒞.comp X X X e e = e ∧
        Nontrivial ((𝒞.homDifferential X X).homology
          (𝒞.homDifferential_comp_homDifferential X X))) ∧
      ¬ Function.Surjective F.obj ∧ ¬ Function.Injective G.obj ∧
      (∃ (hF : F.toAInfinityFunctor.IsQuasiEquivalence hℬ),
        F.totalHom.toAInfinityHom.IsQuasiIso ∧
        (∀ X Y : C, Function.Bijective (F.toAInfinityFunctor.homCohomologyMap X Y)) ∧
        (AInfinityFunctor.mapHomotopyCategory hF.cohomologicallyUnital hℬ
          hF.isQuasiFullyFaithful.isUnital).IsEquivalence) ∧
      G.toAInfinityFunctor.IsQuasiEquivalence h𝒞 ∧
      (G.comp F).toAInfinityFunctor.IsQuasiEquivalence h𝒞 ∧
      G.toAInfinityFunctor.IsQuasiFullyFaithful ∧
      (G.toAInfinityFunctor.comp F.toAInfinityFunctor).IsQuasiFullyFaithful ∧
      F.toAInfinityFunctor.IsQuasiFullyFaithful := by
  let hDG := TauCeti.isDGAlgebra_trivialGrading R
  let 𝒜 := hDG.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let 𝒞 := AInfinitySingleObj.aInfinityCategory 𝒜
  let X₀ := AInfinitySingleObj.star 𝒜
  let objMap : Fin 2 → AInfinitySingleObj 𝒜 := fun _ ↦ X₀
  let ℬ := 𝒞.induced objMap
  have hDiffC : ∀ X Y : AInfinitySingleObj 𝒜, 𝒞.homDifferential X Y = 0 := fun X Y ↦
    LinearMap.ext fun a ↦ by
      simp only [𝒞, AInfinitySingleObj.homDifferential_aInfinityCategory,
        𝒜, IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_one_apply, LinearMap.zero_apply]
  have hDiffB : ∀ X Y : InducedQuiver (AInfinitySingleObj 𝒜) objMap,
      ℬ.homDifferential X Y = 0 := fun X Y ↦
    LinearMap.ext fun a ↦ by
      simp only [ℬ, AInfinityCategory.homDifferential_induced, hDiffC, LinearMap.zero_apply]
  have heC_strict : 𝒞.StrictUnit (fun _ ↦ (1 : R)) :=
    AInfinitySingleObj.strictUnit 𝒜 hDG.strictUnit_one
  have h𝒞 : 𝒞.CohomologicallyUnital :=
    𝒞.cohomologicallyUnital_iff.mpr ⟨_, cohomologicalUnits_of_strictUnit heC_strict⟩
  have hOneCycleB : ∀ X Y : InducedQuiver (AInfinitySingleObj 𝒜) objMap,
      (1 : R) ∈ ℬ.homCyclesZero X Y := fun X Y ↦ by
    rw [AInfinityCategory.mem_homCyclesZero]
    refine ⟨?_, by simp [hDiffB]⟩
    simpa only [InducedQuiver.grading_eq, objMap] using heC_strict.degree_zero X₀
  have heB : ℬ.CohomologicalUnits (fun _ ↦ (1 : R)) :=
    { cycle := fun X ↦ hOneCycleB X X
      left_unit := fun X Y f _ ↦ by
        simp [ℬ, AInfinityCategory.comp_induced, 𝒞, AInfinitySingleObj.comp_aInfinityCategory,
          𝒜, IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply]
      right_unit := fun X Y f _ ↦ by
        simp [ℬ, AInfinityCategory.comp_induced, 𝒞, AInfinitySingleObj.comp_aInfinityCategory,
          𝒜, IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply] }
  have hℬ : ℬ.CohomologicallyUnital := ℬ.cohomologicallyUnital_iff.mpr ⟨_, heB⟩
  let F : AInfinityStrictFunctor 𝒞 ℬ :=
    { obj := fun _ ↦ ⟨(0 : Fin 2)⟩
      map := fun _ _ ↦ LinearMap.id
      map_mem' := fun X Y {p} {f} hf ↦ by
        obtain rfl := Subsingleton.elim X X₀; obtain rfl := Subsingleton.elim Y X₀
        simpa [InducedQuiver.grading_eq, objMap] using hf
      map_m' := fun {n} X f ↦ by
        have hInd := 𝒞.induced_m_homInclusion objMap (fun _ ↦ ⟨(0 : Fin 2)⟩) f
        dsimp only [LinearMap.id_apply]; rw [hInd, homProjection_homInclusion] }
  let G : AInfinityStrictFunctor ℬ 𝒞 :=
    { obj := fun _ ↦ X₀
      map := fun _ _ ↦ LinearMap.id
      map_mem' := fun X Y {p} {f} hf ↦ by simpa [InducedQuiver.grading_eq, objMap] using hf
      map_m' := fun {n} X f ↦ by
        have hInd := 𝒞.induced_m_homInclusion objMap X f
        dsimp only [LinearMap.id_apply]; rw [hInd, homProjection_homInclusion] }
  have hF_qff : F.toAInfinityFunctor.IsQuasiFullyFaithful :=
    (AInfinityFunctor.isQuasiFullyFaithful_iff _).mpr fun X Y ↦
      ⟨fun f _ hf ↦ by
        simp only [AInfinityStrictFunctor.toAInfinityFunctor_map, F, LinearMap.id_apply,
          hDiffB, LinearMap.range_zero, Submodule.mem_bot] at hf
        rw [hf]; exact zero_mem _,
      fun g _ ↦ ⟨g, by simp [hDiffC], by simp [F]⟩⟩
  have hG_qff : G.toAInfinityFunctor.IsQuasiFullyFaithful :=
    (AInfinityFunctor.isQuasiFullyFaithful_iff _).mpr fun X Y ↦
      ⟨fun f _ hf ↦ by
        simp only [AInfinityStrictFunctor.toAInfinityFunctor_map, G, LinearMap.id_apply,
          hDiffC, LinearMap.range_zero, Submodule.mem_bot] at hf
        rw [hf]; exact zero_mem _,
      fun g _ ↦ ⟨g, by simp [hDiffB], by simp [G]⟩⟩
  have hF_qe : F.toAInfinityFunctor.IsQuasiEquivalence hℬ := by
    refine AInfinityFunctor.isQuasiEquivalence_iff.mpr ⟨hF_qff, fun Y ↦ ⟨X₀, ⟨?_⟩⟩⟩
    refine
      { hom := AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) (1 : R)
          (hOneCycleB (F.toAInfinityFunctor.obj X₀) Y)
        inv := AInfinityHomotopyCategory.homOf (h𝒞 := hℬ) (1 : R)
          (hOneCycleB Y (F.toAInfinityFunctor.obj X₀))
        hom_inv_id := by
          rw [AInfinityHomotopyCategory.homOf_comp, ← AInfinityHomotopyCategory.homOf_unit heB]
          congr 1; simp [ℬ, AInfinityCategory.comp_induced, 𝒞,
            AInfinitySingleObj.comp_aInfinityCategory, 𝒜,
            IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply]
        inv_hom_id := by
          rw [AInfinityHomotopyCategory.homOf_comp, ← AInfinityHomotopyCategory.homOf_unit heB]
          congr 1; simp [ℬ, AInfinityCategory.comp_induced, 𝒞,
            AInfinitySingleObj.comp_aInfinityCategory, 𝒜,
            IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply] }
  have hG_qe : G.toAInfinityFunctor.IsQuasiEquivalence h𝒞 := by
    refine AInfinityFunctor.isQuasiEquivalence_iff.mpr ⟨hG_qff, fun Y ↦ ⟨⟨0⟩, ⟨?_⟩⟩⟩
    obtain rfl := Subsingleton.elim Y X₀; exact Iso.refl _
  have hComp_qe := strictFunctor_quasiEquivalence_comp hℬ h𝒞 hG_qe hF_qe
  have hComp_qff := hG_qff.comp hF_qff
  have hNontrivD : Nontrivial (InducedQuiver (AInfinitySingleObj 𝒜) objMap) :=
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ by have h01 : (0 : Fin 2) = 1 := congrArg InducedQuiver.obj h; omega⟩
  have hNotSurjF : ¬ Function.Surjective F.obj := fun h ↦ by
    obtain ⟨_, hx⟩ := h ⟨1⟩; have h01 : (0 : Fin 2) = 1 := congrArg InducedQuiver.obj hx; omega
  have hNotInjG : ¬ Function.Injective G.obj := fun h ↦ by
    have h01 : (⟨0⟩ : InducedQuiver (AInfinitySingleObj 𝒜) objMap) = ⟨1⟩ := h rfl
    have h01' : (0 : Fin 2) = 1 := congrArg InducedQuiver.obj h01; omega
  have hOneCycleC : (1 : R) ∈ LinearMap.ker (𝒞.homDifferential X₀ X₀) := by
    rw [LinearMap.mem_ker, hDiffC, LinearMap.zero_apply]
  have hHomNontriv : Nontrivial ((𝒞.homDifferential X₀ X₀).homology
      (𝒞.homDifferential_comp_homDifferential X₀ X₀)) := by
    refine ⟨Submodule.Quotient.mk ⟨(1 : R), hOneCycleC⟩, 0, fun h ↦ ?_⟩
    have hp : (𝒞.homDifferential X₀ X₀).homologyπ
        (𝒞.homDifferential_comp_homDifferential X₀ X₀) ⟨(1 : R), hOneCycleC⟩ = 0 := by
      rwa [LinearMap.homologyπ_apply]
    have hp' : (1 : R) ∈ LinearMap.range (𝒞.homDifferential X₀ X₀) :=
      (LinearMap.homologyπ_eq_zero_iff (𝒞.homDifferential X₀ X₀)
        (𝒞.homDifferential_comp_homDifferential X₀ X₀) ⟨(1 : R), hOneCycleC⟩).mp hp
    rw [hDiffC, LinearMap.range_zero, Submodule.mem_bot] at hp'
    exact one_ne_zero hp'
  have hOneMul : 𝒞.comp X₀ X₀ X₀ (1 : R) (1 : R) = (1 : R) := by
    simp [𝒞, AInfinitySingleObj.comp_aInfinityCategory,
      𝒜, IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply]
  have hBundle := strictFunctor_quasiEquiv_homCohomIso hℬ F hF_qe
  exact ⟨AInfinitySingleObj 𝒜, InducedQuiver (AInfinitySingleObj 𝒜) objMap,
    inferInstance, inferInstance, 𝒞, ℬ, h𝒞, hℬ, F, G, hNontrivD,
    ⟨X₀, (1 : R), (one_ne_zero : (1 : R) ≠ 0), hOneMul, hHomNontriv⟩,
    hNotSurjF, hNotInjG, ⟨hF_qe, hBundle.2.2.1, hBundle.1, hBundle.2.2.2⟩,
    hG_qe, hComp_qe, hG_qff, hComp_qff, quasiFullyFaithful_twoOfThree_left hG_qff hComp_qff⟩

/-- Non-degenerate witness (b): specialization over `ℤ` (`1 ≠ 0`) witnessing
`strictFunctor_quasiEquiv_homCohomIso` and `quasiFullyFaithful_twoOfThree_left`. -/
private theorem witness_aInfinityStrictFunctor_quasiEquiv :
    ∃ (C : Type) (D : Type)
      (_ : GradedLinearQuiver.{0, 0, 0} ℤ C) (_ : GradedLinearQuiver.{0, 0, 0} ℤ D)
      (𝒞 : AInfinityCategory ℤ C) (ℬ : AInfinityCategory ℤ D)
      (h𝒞 : 𝒞.CohomologicallyUnital) (hℬ : ℬ.CohomologicallyUnital)
      (F : AInfinityStrictFunctor 𝒞 ℬ) (G : AInfinityStrictFunctor ℬ 𝒞),
      Nontrivial D ∧
      (∃ (X : C) (e : homModule (R := ℤ) X X), e ≠ 0 ∧ 𝒞.comp X X X e e = e ∧
        Nontrivial ((𝒞.homDifferential X X).homology
          (𝒞.homDifferential_comp_homDifferential X X))) ∧
      ¬ Function.Surjective F.obj ∧ ¬ Function.Injective G.obj ∧
      (∃ (hF : F.toAInfinityFunctor.IsQuasiEquivalence hℬ),
        (∀ X Y : C, Function.Bijective (F.toAInfinityFunctor.homCohomologyMap X Y)) ∧
        (AInfinityFunctor.mapHomotopyCategory hF.cohomologicallyUnital hℬ
          hF.isQuasiFullyFaithful.isUnital).IsEquivalence) ∧
      G.toAInfinityFunctor.IsQuasiEquivalence h𝒞 ∧
      (G.comp F).toAInfinityFunctor.IsQuasiEquivalence h𝒞 ∧
      G.toAInfinityFunctor.IsQuasiFullyFaithful ∧
      (G.toAInfinityFunctor.comp F.toAInfinityFunctor).IsQuasiFullyFaithful ∧
      F.toAInfinityFunctor.IsQuasiFullyFaithful := by
  obtain ⟨C, D, _, _, 𝒞, ℬ, h𝒞, hℬ, F, G, hD, hX, hFns, hGni,
    ⟨hF, _, hFbij, hFcat⟩, hGqe, hCqe, hGq, hComp, hFq⟩ :=
    witness_aInfinityStrictFunctor_quasiEquiv_of_nontrivial ℤ
  exact ⟨C, D, _, _, 𝒞, ℬ, h𝒞, hℬ, F, G, hD, hX, hFns, hGni,
    ⟨hF, hFbij, hFcat⟩, hGqe, hCqe, hGq, hComp, hFq⟩

end NonVacuityWitnesses

end PaperLib.CategoryTheory.AInfinity.Biadjunction
