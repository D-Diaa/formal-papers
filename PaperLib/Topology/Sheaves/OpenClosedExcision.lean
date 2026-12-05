module

public import PaperLib.Topology.Sheaves.NoetherianColimit
public import PaperLib.Topology.Sheaves.SectionSupport.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.LocallyConstant.Algebra

import PaperLib.Topology.Sheaves.ExtensionByZero
import PaperLib.Topology.Sheaves.SectionSupport.Family
import PaperLib.Topology.Sheaves.SectionSupport.Pullback
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Flasque.Locality

/-!
# Open–Closed Stalk Excision, Constant Sheaves, and Representable Exhaustion

This module develops the topological and categorical excision toolkit for abelian sheaves on
topological spaces required for cohomological dimensional induction: the closed-quotient epimorphism
`F ⟶ i_* i⁻¹ F` along `i : Z ↪ X` and short exact open-extension-by-zero sequence
`0 ⟶ F_U ⟶ F ⟶ i_* i⁻¹ F ⟶ 0` (`U = X \ Z`); the closed-cover Mayer–Vietoris monomorphism
`F ⟶ i₁_* i₁⁻¹ F ⊞ i₂_* i₂⁻¹ F` (`Z₁ ⊔ Z₂ = ⊤`) whose cokernel has vanishing stalks outside
`Z₁ ⊓ Z₂`; the locally constant abelian sheaf `PaperLib.TopCat.locallyConstantAddSheaf X A`, its
flasqueness on preirreducible spaces, and its isomorphism with `ℤ_X` at `A = ULift ℤ`; and directed
exhaustion of any abelian sheaf `F` by finite suprema of representable image subsheaves
`im(ℤ_U ⟶ F)`, reducing global cohomological vanishing on Noetherian spaces to epimorphic quotients
of `ℤ_U`.

## Main definitions

* `PaperLib.TopCat.Sheaf.closedQuotient`, `PaperLib.TopCat.Sheaf.toClosedQuotient`,
  `PaperLib.TopCat.Sheaf.openZeroExt`, `PaperLib.TopCat.Sheaf.openZeroExtι`,
  `PaperLib.TopCat.Sheaf.openZeroExtSequence`: closed-quotient and open-extension-by-zero
  constructions and the associated excision short complex.
* `PaperLib.TopCat.locallyConstantAddPresheaf`, `PaperLib.TopCat.locallyConstantAddSheaf`,
  `PaperLib.TopCat.locallyConstantOpenAddEquiv`, `PaperLib.TopCat.locallyConstantOpenIntAddEquiv`,
  `PaperLib.TopCat.freeYonedaTopToLocallyConstant`,
  `PaperLib.TopCat.freeYonedaTopIsoLocallyConstant`: locally constant abelian sheaves and the
  canonical isomorphism with `ℤ_X`.
* `PaperLib.CategoryTheory.Sheaf.RepHom`, `PaperLib.CategoryTheory.Sheaf.repSubobject`,
  `PaperLib.CategoryTheory.Sheaf.repSubobjectMonoOverFunctor`,
  `PaperLib.CategoryTheory.Sheaf.repSubobjectOverCocone`,
  `PaperLib.CategoryTheory.Sheaf.isColimitRepSubobjectCocone`: directed diagram of finitely
  generated representable subsheaves exhausting an abelian sheaf.

## Main results

* `PaperLib.TopCat.Sheaf.openZeroExtSequence_shortExact`: exactness of the open–closed excision
  short exact sequence, together with stalk characterizations on `U` and `Z = X \ U`.
* `PaperLib.TopCat.Sheaf.mono_biprodLift_toClosedQuotient_of_sup_eq_top`,
  `PaperLib.TopCat.Sheaf.isZero_stalk_cokernel_biprodLift_toClosedQuotient_of_notMem_inf`:
  closed-cover Mayer–Vietoris monomorphism and intersection support of its cokernel.
* `PaperLib.TopCat.isFlasque_locallyConstantAddSheaf`,
  `PaperLib.TopCat.isFlasque_freeYonedaSheafFunctor_top`: flasqueness of constant abelian sheaves
  and `ℤ_X` on preirreducible spaces.
* `PaperLib.CategoryTheory.Subobject.epi_ofLE_sup_comp_cokernel_π`,
  `PaperLib.CategoryTheory.Subobject.epi_factorThruImageSubobject_comp_cokernel_π`,
  `PaperLib.CategoryTheory.Sheaf.iSup_repSubobject_eq_top`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_quotient_freeYoneda`: subobject supremum
  quotients, directed exhaustion by finitely generated representable subsheaves, and reduction of
  cohomological vanishing on Noetherian spaces to quotients of `ℤ_U`.
* `PaperLib.TopCat.exists_nontrivial_flasque_and_not_flasque_sheaf`: `[Nontrivial]` non-vacuity
  and non-tautology witness on the two-point Sierpiński space.

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tôhoku Math. J. (2) **9**
  (1957), 119–221.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York–Heidelberg, 1977 (Chapter III, §2).
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics **170**, Springer-Verlag,
  New York, 1997.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer-Verlag, Berlin–Heidelberg, 2006.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Opposite
  ZeroObject Topology TauCeti.CategoryTheory

universe u

/-! ### Part 2: Open–Closed Stalk Excision and Closed-Cover Decomposition -/

namespace PaperLib.TopCat

namespace Sheaf

section ClosedQuotientAndOpenZeroExt

open _root_.TopCat (Presheaf)

variable {X : TopCat.{u}}

/-- Closed-quotient sheaf `i_* i⁻¹ F` for `Z : Closeds X` and `F : X.Sheaf AddCommGrpCat`. -/
@[expose] noncomputable def closedQuotient (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u}) :
    X.Sheaf AddCommGrpCat.{u} :=
  (_root_.TopCat.Sheaf.pushforward AddCommGrpCat.{u} Z.closedInclusion).obj
    ((_root_.TopCat.Sheaf.pullback AddCommGrpCat.{u} Z.closedInclusion).obj F)

lemma closedQuotient_def (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u}) :
    closedQuotient Z F = (_root_.TopCat.Sheaf.pushforward AddCommGrpCat.{u} Z.closedInclusion).obj
      ((_root_.TopCat.Sheaf.pullback AddCommGrpCat.{u} Z.closedInclusion).obj F) := rfl

/-- Canonical adjunction unit `F ⟶ i_* i⁻¹ F` to `closedQuotient Z F`. -/
@[expose] noncomputable def toClosedQuotient (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u}) :
    F ⟶ closedQuotient Z F :=
  (_root_.TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} Z.closedInclusion).unit.app F

lemma toClosedQuotient_def (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u}) :
    toClosedQuotient Z F =
      (_root_.TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
        Z.closedInclusion).unit.app F := rfl

/-- At every point `x ∈ Z`, the stalk map of `toClosedQuotient Z F` is an isomorphism. -/
theorem isIso_stalk_toClosedQuotient_of_mem (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∈ (Z : Set X)) :
    IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toClosedQuotient Z F).hom) :=
  _root_.TopCat.Sheaf.isIso_stalk_pullbackPushforwardAdjunction_unit
    Z.isClosedEmbedding_closedInclusion.isEmbedding.isInducing F ⟨x, hx⟩

/-- At every point `x ∈ Z`, the stalk map of `toClosedQuotient Z F` is bijective. -/
theorem stalk_toClosedQuotient_bijective_of_mem (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∈ (Z : Set X)) :
    Function.Bijective
      ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toClosedQuotient Z F).hom) :=
  have := isIso_stalk_toClosedQuotient_of_mem Z F hx; ConcreteCategory.bijective_of_isIso _

/-- Outside `Z`, the stalk of `closedQuotient Z F` vanishes. -/
theorem isZero_stalk_closedQuotient_of_notMem (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u})
    {y : X} (hy : y ∉ (Z : Set X)) : IsZero ((closedQuotient Z F).presheaf.stalk y) := by
  refine TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range Z.closedInclusion _ ?_
  rw [Z.isClosedEmbedding_closedInclusion.isClosed_range.closure_eq, Z.range_closedInclusion]
  exact hy

/-- The adjunction unit `toClosedQuotient Z F : F ⟶ i_* i⁻¹ F` is an epimorphism. -/
instance epi_toClosedQuotient (Z : Closeds X) (F : X.Sheaf AddCommGrpCat.{u}) :
    Epi (toClosedQuotient Z F) := by
  rw [← _root_.TopCat.Sheaf.isLocallySurjective_iff_epi,
    Presheaf.locally_surjective_iff_surjective_on_stalks]
  intro x; by_cases hx : x ∈ (Z : Set X)
  · exact (stalk_toClosedQuotient_bijective_of_mem Z F hx).2
  · exact fun y ↦ ⟨0, ((AddCommGrpCat.isZero_iff_subsingleton).mp
      (isZero_stalk_closedQuotient_of_notMem Z F hx)).elim _ y⟩

/-- `toClosedQuotient Z F` is an isomorphism when `F` has zero stalks outside `Z`. -/
theorem isIso_toClosedQuotient_of_isZero_stalk_compl (Z : Closeds X)
    (F : X.Sheaf AddCommGrpCat.{u}) (hF : ∀ y ∉ (Z : Set X), IsZero (F.presheaf.stalk y)) :
    IsIso (toClosedQuotient Z F) := by
  rw [Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x; by_cases hx : x ∈ (Z : Set X)
  · exact isIso_stalk_toClosedQuotient_of_mem Z F hx
  · exact isIso_of_source_target_iso_zero _ (hF x hx).isoZero
      (isZero_stalk_closedQuotient_of_notMem Z F hx).isoZero

/-- Extension by zero `F_U := ker(F ⟶ i_* i⁻¹ F)` for `U : Opens X` and `Z = U.compl`. -/
@[expose] noncomputable def openZeroExt (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    X.Sheaf AddCommGrpCat.{u} := kernel (toClosedQuotient U.compl F)

lemma openZeroExt_def (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    openZeroExt U F = kernel (toClosedQuotient U.compl F) := rfl

/-- The canonical monomorphism `openZeroExt U F ⟶ F`. -/
@[expose] noncomputable def openZeroExtι (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    openZeroExt U F ⟶ F := kernel.ι (toClosedQuotient U.compl F)

lemma openZeroExtι_def (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    openZeroExtι U F = kernel.ι (toClosedQuotient U.compl F) := rfl

/-- The canonical inclusion `openZeroExtι U F : openZeroExt U F ⟶ F` is a monomorphism. -/
instance mono_openZeroExtι (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    Mono (openZeroExtι U F) := equalizer.ι_mono

@[reassoc (attr := simp)] lemma openZeroExtι_comp_toClosedQuotient (U : Opens X)
    (F : X.Sheaf AddCommGrpCat.{u}) : openZeroExtι U F ≫ toClosedQuotient U.compl F = 0 :=
  kernel.condition _

/-- Open–closed excision short complex `0 ⟶ F_U ⟶ F ⟶ i_* i⁻¹ F ⟶ 0` (`Z = U.compl`). -/
@[expose] noncomputable def openZeroExtSequence (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (openZeroExtι U F) (toClosedQuotient U.compl F)
    (openZeroExtι_comp_toClosedQuotient U F)

lemma openZeroExtSequence_def (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    openZeroExtSequence U F = ShortComplex.mk (openZeroExtι U F) (toClosedQuotient U.compl F)
      (openZeroExtι_comp_toClosedQuotient U F) := rfl

@[simp] lemma openZeroExtSequence_X₁ (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (openZeroExtSequence U F).X₁ = openZeroExt U F := rfl

@[simp] lemma openZeroExtSequence_X₂ (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (openZeroExtSequence U F).X₂ = F := rfl

@[simp] lemma openZeroExtSequence_X₃ (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (openZeroExtSequence U F).X₃ = closedQuotient U.compl F := rfl

@[simp] lemma openZeroExtSequence_f (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (openZeroExtSequence U F).f = openZeroExtι U F := rfl

@[simp] lemma openZeroExtSequence_g (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (openZeroExtSequence U F).g = toClosedQuotient U.compl F := rfl

/-- The open–closed excision sequence `0 ⟶ F_U ⟶ F ⟶ i_* i⁻¹ F ⟶ 0` is short exact. -/
theorem openZeroExtSequence_shortExact (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (openZeroExtSequence U F).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (toClosedQuotient U.compl F))
  mono_f := mono_openZeroExtι U F
  epi_g := epi_toClosedQuotient U.compl F

/-- At every point `x ∈ U`, the stalk map of `openZeroExtι U F` is an isomorphism. -/
theorem isIso_stalk_openZeroExtι_of_mem (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∈ U) :
    IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (openZeroExtι U F).hom) := by
  let st :=
    _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hse := (openZeroExtSequence_shortExact U F).map_of_exact st
  have hz₃ : IsZero ((openZeroExtSequence U F).map st).X₃ :=
    isZero_stalk_closedQuotient_of_notMem U.compl F fun hxZ ↦ hxZ hx
  have : Mono ((openZeroExtSequence U F).map st).f := hse.mono_f
  have : Epi ((openZeroExtSequence U F).map st).f := hse.exact.epi_f (hz₃.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((openZeroExtSequence U F).map st).f

/-- Outside `U`, the stalk of `openZeroExt U F` vanishes. -/
theorem isZero_stalk_openZeroExt_of_notMem (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∉ U) : IsZero ((openZeroExt U F).presheaf.stalk x) := by
  let st :=
    _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hse := (openZeroExtSequence_shortExact U F).map_of_exact st
  have : IsIso ((openZeroExtSequence U F).map st).g :=
    isIso_stalk_toClosedQuotient_of_mem U.compl F hx
  have hf_zero : ((openZeroExtSequence U F).map st).f = 0 := by
    rw [← cancel_mono ((openZeroExtSequence U F).map st).g, zero_comp,
      ((openZeroExtSequence U F).map st).zero]
  have : Mono ((openZeroExtSequence U F).map st).f := hse.mono_f
  change IsZero ((openZeroExtSequence U F).map st).X₁
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((openZeroExtSequence U F).map st).f,
    Category.id_comp, zero_comp, hf_zero]

end ClosedQuotientAndOpenZeroExt

section ClosedCoverMayerVietoris

open _root_.TopCat (Presheaf)

variable {X : TopCat.{u}}

private lemma isIso_map_biprod_fst_of_isZero_right {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive] {A B : C} (hB : IsZero (G.obj B)) :
    IsIso (G.map (biprod.fst : A ⊞ B ⟶ A)) := by
  refine ⟨G.map biprod.inl, ?_, by rw [← G.map_comp, biprod.inl_fst, G.map_id]⟩
  have htot : G.map (biprod.fst : A ⊞ B ⟶ A) ≫ G.map biprod.inl +
      G.map (biprod.snd : A ⊞ B ⟶ B) ≫ G.map biprod.inr = 𝟙 (G.obj (A ⊞ B)) := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
  rw [hB.eq_of_tgt (G.map (biprod.snd : A ⊞ B ⟶ B)) 0, zero_comp, add_zero] at htot; exact htot

private lemma mono_map_of_comp_mono {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {M N P : C} (f : M ⟶ N) (p : N ⟶ P) [Mono (G.map (f ≫ p))] :
    Mono (G.map f) := by
  have : Mono (G.map f ≫ G.map p) := by rw [← G.map_comp]; infer_instance
  exact mono_of_mono (G.map f) (G.map p)

private lemma isIso_map_of_comp_isIso {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {M N P : C} (f : M ⟶ N) (p : N ⟶ P)
    [IsIso (G.map p)] [IsIso (G.map (f ≫ p))] : IsIso (G.map f) := by
  have : IsIso (G.map f ≫ G.map p) := by rw [← G.map_comp]; infer_instance
  exact IsIso.of_isIso_comp_right (G.map f) (G.map p)

/-- Diagonal `F ⟶ closedQuotient Z₁ F ⊞ closedQuotient Z₂ F` is mono when `Z₁ ⊔ Z₂ = ⊤`. -/
theorem mono_biprodLift_toClosedQuotient_of_sup_eq_top {Z₁ Z₂ : Closeds X} (hZ : Z₁ ⊔ Z₂ = ⊤)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    Mono (biprod.lift (toClosedQuotient Z₁ F) (toClosedQuotient Z₂ F)) := by
  let δ := biprod.lift (toClosedQuotient Z₁ F) (toClosedQuotient Z₂ F)
  have : ∀ x : X, Mono ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map δ.hom) := fun x ↦ by
    let st :=
      _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have hmem : x ∈ (Z₁ : Set X) ∪ (Z₂ : Set X) := by
      rw [← Closeds.coe_sup, hZ, Closeds.coe_top]; trivial
    rcases hmem with hx₁ | hx₂
    · have : Mono (st.map (δ ≫ biprod.fst)) := by
        rw [biprod.lift_fst]
        exact @IsIso.mono_of_iso _ _ _ _ _ (isIso_stalk_toClosedQuotient_of_mem Z₁ F hx₁)
      exact mono_map_of_comp_mono st δ biprod.fst
    · have : Mono (st.map (δ ≫ biprod.snd)) := by
        rw [biprod.lift_snd]
        exact @IsIso.mono_of_iso _ _ _ _ _ (isIso_stalk_toClosedQuotient_of_mem Z₂ F hx₂)
      exact mono_map_of_comp_mono st δ biprod.snd
  exact Presheaf.mono_of_stalk_mono δ

/-- For a binary closed cover `Z₁ ⊔ Z₂ = ⊤` of `X`, the cokernel of the diagonal morphism
`F ⟶ closedQuotient Z₁ F ⊞ closedQuotient Z₂ F` has vanishing stalks outside `Z₁ ⊓ Z₂`. -/
theorem isZero_stalk_cokernel_biprodLift_toClosedQuotient_of_notMem_inf
    {Z₁ Z₂ : Closeds X} (hZ : Z₁ ⊔ Z₂ = ⊤) (F : X.Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∉ ((Z₁ ⊓ Z₂ : Closeds X) : Set X)) :
    IsZero ((cokernel (biprod.lift (toClosedQuotient Z₁ F)
      (toClosedQuotient Z₂ F))).presheaf.stalk x) := by
  let δ := biprod.lift (toClosedQuotient Z₁ F) (toClosedQuotient Z₂ F)
  let st :=
    _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hmem : x ∈ (Z₁ : Set X) ∪ (Z₂ : Set X) := by
    rw [← Closeds.coe_sup, hZ, Closeds.coe_top]; trivial
  have : IsIso (st.map δ) := by
    rcases hmem with hx₁ | hx₂
    · have : IsIso (st.map (biprod.fst :
          closedQuotient Z₁ F ⊞ closedQuotient Z₂ F ⟶ closedQuotient Z₁ F)) :=
        isIso_map_biprod_fst_of_isZero_right st
          (isZero_stalk_closedQuotient_of_notMem Z₂ F fun hx₂ ↦ hx ⟨hx₁, hx₂⟩)
      have : IsIso (st.map (δ ≫ biprod.fst)) := by
        rw [biprod.lift_fst]; exact isIso_stalk_toClosedQuotient_of_mem Z₁ F hx₁
      exact isIso_map_of_comp_isIso st δ biprod.fst
    · have : IsIso (st.map (biprod.snd :
          closedQuotient Z₁ F ⊞ closedQuotient Z₂ F ⟶ closedQuotient Z₂ F)) := by
        have hswap : (biprod.snd :
            closedQuotient Z₁ F ⊞ closedQuotient Z₂ F ⟶ closedQuotient Z₂ F) =
            (biprod.braiding _ _).hom ≫ biprod.fst := by ext; simp
        rw [hswap, st.map_comp]
        have := isIso_map_biprod_fst_of_isZero_right st
          (A := closedQuotient Z₂ F) (B := closedQuotient Z₁ F)
          (isZero_stalk_closedQuotient_of_notMem Z₁ F fun hx₁ ↦ hx ⟨hx₁, hx₂⟩)
        infer_instance
      have : IsIso (st.map (δ ≫ biprod.snd)) := by
        rw [biprod.lift_snd]; exact isIso_stalk_toClosedQuotient_of_mem Z₂ F hx₂
      exact isIso_map_of_comp_isIso st δ biprod.snd
  have hπ_zero : st.map (cokernel.π δ) = 0 := by
    rw [← cancel_epi (st.map δ), ← st.map_comp, cokernel.condition, st.map_zero, comp_zero]
  have : Epi (st.map (cokernel.π δ)) := st.map_epi (cokernel.π δ)
  change IsZero (st.obj (cokernel δ))
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (st.map (cokernel.π δ)),
    Category.comp_id, comp_zero, hπ_zero]

end ClosedCoverMayerVietoris

end Sheaf

/-! ### Constant Abelian Sheaves on Preirreducible Spaces -/

section LocallyConstantAdd

open _root_.TopCat (Presheaf)

private lemma locallyConstant_apply_eq_of_open {X : TopCat.{u}} [PreirreducibleSpace X]
    {V : Opens X} {A : Type*} (f : LocallyConstant V A) (x y : V) : f x = f y := by
  have : PreirreducibleSpace ↥V := Subtype.preirreducibleSpace
    (PreirreducibleSpace.isPreirreducible_univ.open_subset V.2 (Set.subset_univ _))
  have : PreconnectedSpace ↥V := inferInstance
  exact f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _)

/-- The presheaf of locally constant `A`-valued functions on a topological space `X`. -/
@[expose] def locallyConstantAddPresheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (LocallyConstant U.unop A)
  map i := AddCommGrpCat.ofHom
    (LocallyConstant.comapAddMonoidHom ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)

lemma locallyConstantAddPresheaf_def (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    locallyConstantAddPresheaf X A =
      { obj := fun U ↦ AddCommGrpCat.of (LocallyConstant U.unop A)
        map := fun i ↦ AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
          ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩) } := rfl

@[simp] theorem locallyConstantAddPresheaf_obj (X : TopCat.{u}) (A : Type u) [AddCommGroup A]
    (U : (Opens X)ᵒᵖ) :
    (locallyConstantAddPresheaf X A).obj U = AddCommGrpCat.of (LocallyConstant U.unop A) := rfl

@[simp] theorem locallyConstantAddPresheaf_map_apply {X : TopCat.{u}} {A : Type u} [AddCommGroup A]
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (f : LocallyConstant U.unop A) :
    dsimp% ((locallyConstantAddPresheaf X A).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩) := rfl

/-- Locally constant `A`-valued functions glue: `locallyConstantAddPresheaf X A` is a sheaf. -/
theorem isSheaf_locallyConstantAddPresheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    (locallyConstantAddPresheaf X A).IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  change ∀ i, LocallyConstant (U i) A at sf
  have hmem (x : ↥(iSup U)) : ∃ i, x.1 ∈ U i := Opens.mem_iSup.mp x.2
  let g : ↥(iSup U) → A := fun x ↦ sf (hmem x).choose ⟨x, (hmem x).choose_spec⟩
  have hg (i : ι) (x : ↥(iSup U)) (hx : x.1 ∈ U i) : g x = sf i ⟨x, hx⟩ :=
    DFunLike.congr_fun (F := LocallyConstant ↥(U (hmem x).choose ⊓ U i) A)
      (hsf (hmem x).choose i) ⟨x, (hmem x).choose_spec, hx⟩
  have hj (i : ι) : Topology.IsOpenEmbedding
      (Set.inclusion (Opens.leSupr U i).le : U i → ↥(iSup U)) :=
    .inclusion _ ((U i).isOpen.preimage continuous_subtype_val)
  have hgc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).mpr fun x ↦ by
    obtain ⟨i, hx⟩ := hmem x
    rw [← Set.inclusion_right (Opens.leSupr U i).le x hx, ← (hj i).map_nhds_eq,
      Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sf i).isLocallyConstant
      ⟨x, hx⟩] with z hz
    rwa [hg i _ z.2, hg i _ hx]
  refine ⟨(⟨g, hgc⟩ : LocallyConstant ↥(iSup U) A),
    fun i ↦ LocallyConstant.ext fun x ↦ hg i ⟨x.1, (Opens.leSupr U i).le x.2⟩ x.2,
    fun t ht ↦ LocallyConstant.ext fun x ↦ ?_⟩
  obtain ⟨i, hx⟩ := hmem x
  exact (DFunLike.congr_fun (F := LocallyConstant (U i) A) (ht i) ⟨x, hx⟩).trans (hg i x hx).symm

/-- The abelian sheaf `A_X` of locally constant `A`-valued functions on `X`. -/
@[expose] def locallyConstantAddSheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨locallyConstantAddPresheaf X A, isSheaf_locallyConstantAddPresheaf X A⟩

lemma locallyConstantAddSheaf_def (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    locallyConstantAddSheaf X A =
      ⟨locallyConstantAddPresheaf X A, isSheaf_locallyConstantAddPresheaf X A⟩ := rfl

@[simp] theorem locallyConstantAddSheaf_obj (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    (locallyConstantAddSheaf X A).obj = locallyConstantAddPresheaf X A := rfl

/-- On a preirreducible space `X`, `locallyConstantAddSheaf X A` is flasque. -/
instance isFlasque_locallyConstantAddSheaf (X : TopCat.{u}) [PreirreducibleSpace X]
    (A : Type u) [AddCommGroup A] :
    _root_.TopCat.Presheaf.IsFlasque (locallyConstantAddSheaf X A).obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]; intro f; change LocallyConstant V.unop A at f
    by_cases hV : Nonempty ↥V.unop
    · obtain ⟨x₀⟩ := hV
      exact ⟨LocallyConstant.const U.unop (f x₀),
        LocallyConstant.ext fun y ↦ locallyConstant_apply_eq_of_open f x₀ y⟩
    · rw [not_nonempty_iff] at hV
      exact ⟨0, LocallyConstant.ext fun y ↦ False.elim (hV.false y)⟩

/-- On nonempty `V : Opens X` of preirreducible `X`, `A ≃+ LocallyConstant V A`. -/
@[expose] noncomputable def locallyConstantOpenAddEquiv {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [hV : Nonempty ↥V] (A : Type*) [AddCommGroup A] :
    A ≃+ LocallyConstant V A where
  toFun := LocallyConstant.const V
  invFun f := f (Classical.choice hV)
  left_inv _ := rfl
  right_inv f := LocallyConstant.ext fun _ ↦ by
    have : PreirreducibleSpace ↥V := Subtype.preirreducibleSpace
      (PreirreducibleSpace.isPreirreducible_univ.open_subset V.2 (Set.subset_univ _))
    have : PreconnectedSpace ↥V := inferInstance
    exact f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ _) (Set.mem_univ _)
  map_add' _ _ := rfl

lemma locallyConstantOpenAddEquiv_def {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [hV : Nonempty ↥V] (A : Type*) [AddCommGroup A] :
    locallyConstantOpenAddEquiv V A =
      { toFun := LocallyConstant.const V, invFun := fun f ↦ f (Classical.choice hV)
        left_inv := fun _ ↦ rfl, right_inv := (locallyConstantOpenAddEquiv V A).right_inv
        map_add' := fun _ _ ↦ rfl } := rfl

@[simp] lemma locallyConstantOpenAddEquiv_apply {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [Nonempty ↥V] (A : Type*) [AddCommGroup A] (a : A) :
    locallyConstantOpenAddEquiv V A a = LocallyConstant.const V a := rfl

@[simp] lemma locallyConstantOpenAddEquiv_symm_const {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [Nonempty ↥V] (A : Type*) [AddCommGroup A] (a : A) :
    (locallyConstantOpenAddEquiv V A).symm (LocallyConstant.const V a) = a := rfl

/-- On nonempty `V : Opens X` of preirreducible `X`, `LocallyConstant V (ULift ℤ) ≃+ ℤ`. -/
@[expose] noncomputable def locallyConstantOpenIntAddEquiv {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [Nonempty ↥V] : LocallyConstant V (ULift.{u} ℤ) ≃+ ℤ :=
  (locallyConstantOpenAddEquiv V (ULift.{u} ℤ)).symm.trans AddEquiv.ulift

lemma locallyConstantOpenIntAddEquiv_def {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [Nonempty ↥V] :
    locallyConstantOpenIntAddEquiv V =
      (locallyConstantOpenAddEquiv V (ULift.{u} ℤ)).symm.trans AddEquiv.ulift := rfl

@[simp] lemma locallyConstantOpenIntAddEquiv_const {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [Nonempty ↥V] (n : ℤ) :
    locallyConstantOpenIntAddEquiv V (LocallyConstant.const V (ULift.up n)) = n := rfl

@[simp] lemma locallyConstantOpenIntAddEquiv_symm_apply {X : TopCat.{u}} [PreirreducibleSpace X]
    (V : Opens X) [Nonempty ↥V] (n : ℤ) :
    (locallyConstantOpenIntAddEquiv V).symm n = LocallyConstant.const V (ULift.up n) := rfl

/-- Canonical morphism `ℤ_X ⟶ locallyConstantAddSheaf X (ULift ℤ)` classifying `1`. -/
@[expose] noncomputable def freeYonedaTopToLocallyConstant (X : TopCat.{u}) :
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊤ ⟶
      locallyConstantAddSheaf X (ULift.{u} ℤ) :=
  (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) ⊤
    (locallyConstantAddSheaf X (ULift.{u} ℤ))).symm (LocallyConstant.const _ (ULift.up 1))

lemma freeYonedaTopToLocallyConstant_def (X : TopCat.{u}) :
    freeYonedaTopToLocallyConstant X =
      (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) ⊤
        (locallyConstantAddSheaf X (ULift.{u} ℤ))).symm (LocallyConstant.const _ (ULift.up 1)) :=
  rfl

@[simp] lemma freeYonedaSheafSectionsEquiv_freeYonedaTopToLocallyConstant (X : TopCat.{u}) :
    dsimp% (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) ⊤
      (locallyConstantAddSheaf X (ULift.{u} ℤ)) (freeYonedaTopToLocallyConstant X) =
      LocallyConstant.const _ (ULift.up 1)) := AddEquiv.apply_symm_apply _ _

private noncomputable def constPresheafStalkIso (X : TopCat.{u}) (M : AddCommGrpCat.{u}) (x : X) :
    Presheaf.stalk ((Functor.const (Opens X)ᵒᵖ).obj M) x ≅ M where
  hom := colimit.desc ((OpenNhds.inclusion x).op ⋙ (Functor.const (Opens X)ᵒᵖ).obj M)
    { pt := M, ι := { app := fun _ ↦ 𝟙 M, naturality := fun _ _ _ ↦ by simp } }
  inv := Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj M) ⊤ x (Opens.mem_top x)
  hom_inv_id := Presheaf.stalk_hom_ext _ fun U hx ↦ by
    have h1 := colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ (Functor.const (Opens X)ᵒᵖ).obj M)
      { pt := M, ι := { app := fun _ ↦ 𝟙 M, naturality := fun _ _ _ ↦ by simp } } (op ⟨U, hx⟩)
    have h2 : Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj M) ⊤ x (Opens.mem_top x) =
        Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj M) U x hx :=
      (Presheaf.germ_res ((Functor.const (Opens X)ᵒᵖ).obj M)
        (homOfLE (le_top : U ≤ ⊤)) x hx).symm.trans (Category.id_comp _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.id_comp _).trans (h2.trans (Category.comp_id _).symm)))
  inv_hom_id := colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ (Functor.const (Opens X)ᵒᵖ).obj M)
    _ (op ⟨⊤, Opens.mem_top x⟩)

private noncomputable def freeTopPresheafStalkIso (X : TopCat.{u}) (x : X) :
    (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
        (yoneda.obj (⊤ : Opens X) ⋙ AddCommGrpCat.free.{u}) ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
  (Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
    (Functor.isoWhiskerRight
      ((isTerminalTop.isTerminalObj yoneda).uniqueUpToIso
        (Functor.isTerminalConst (Opens X)ᵒᵖ Types.isTerminalPUnit)) AddCommGrpCat.free ≪≫
      Functor.constComp (J := (Opens X)ᵒᵖ) PUnit.{u + 1} AddCommGrpCat.free ≪≫
        (Functor.const (Opens X)ᵒᵖ).mapIso (AddEquiv.toAddCommGrpIso
          ((FreeAbelianGroup.uniqueEquiv PUnit).trans AddEquiv.ulift.symm))) ≪≫
    constPresheafStalkIso X (AddCommGrpCat.of (ULift.{u} ℤ)) x

private noncomputable def locallyConstantUliftIntStalkIso (X : TopCat.{u}) (x : X) :
    (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
        (locallyConstantAddSheaf X (ULift.{u} ℤ)).obj ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
  (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙
      _root_.TopCat.locallyConstantRingCatPresheaf X (ULift.{u} ℤ))).symm ≪≫
    (forget₂ RingCat.{u} AddCommGrpCat.{u}).mapIso
      (_root_.TopCat.locallyConstantRingCatStalkIso (X := X) (R := ULift.{u} ℤ) x)

private lemma locallyConstantUliftIntStalkIso_hom_germ_top_const (X : TopCat.{u}) (x : X)
    (hx : x ∈ (⊤ : Opens X)) (a : ULift.{u} ℤ) :
    (locallyConstantUliftIntStalkIso X x).hom
      (Presheaf.germ (locallyConstantAddSheaf X (ULift.{u} ℤ)).obj ⊤ x hx
        (LocallyConstant.const _ a)) = a := by
  have hg := ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv (forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙
        _root_.TopCat.locallyConstantRingCatPresheaf X (ULift.{u} ℤ))
      (op ⟨⊤, hx⟩)) (LocallyConstant.const ↥(⊤ : Opens X) a)
  exact (congrArg
      (_root_.TopCat.locallyConstantRingCatStalkIso (X := X) (R := ULift.{u} ℤ) x).hom hg).trans
    (_root_.TopCat.locallyConstantRingCatStalkIso_hom_germ x ⊤ hx (LocallyConstant.const _ a))

/-- `freeYonedaTopToLocallyConstant X` is an isomorphism on every topological space `X`. -/
instance isIso_freeYonedaTopToLocallyConstant (X : TopCat.{u}) :
    IsIso (freeYonedaTopToLocallyConstant X) := by
  rw [Presheaf.isIso_iff_stalkFunctor_map_iso]; intro x
  let P : X.Presheaf AddCommGrpCat.{u} := yoneda.obj (⊤ : Opens X) ⋙ AddCommGrpCat.free
  have hsh := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  let η : P ⟶ (locallyConstantAddSheaf X (ULift.{u} ℤ)).obj :=
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) P ≫
      (freeYonedaTopToLocallyConstant X).hom
  let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
    (freeTopPresheafStalkIso X x).inv ≫ (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η ≫
      (locallyConstantUliftIntStalkIso X x).hom
  have hiso_φ : IsIso φ := by
    let Ztop := (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊤
    let c1 := freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) ⊤ Ztop (𝟙 Ztop)
    let oneSec : (locallyConstantAddSheaf X (ULift.{u} ℤ)).obj.obj (op ⊤) :=
      LocallyConstant.const ↥(⊤ : Opens X) (ULift.up 1)
    have hc1 : (freeYonedaTopToLocallyConstant X).hom.app (op ⊤) c1 = oneSec := by
      have hnat := (freeYonedaSheafSectionsEquiv_naturality_right
        (Opens.grothendieckTopology X) (𝟙 Ztop) (freeYonedaTopToLocallyConstant X)).symm
      rw [Category.id_comp] at hnat
      exact hnat.trans (freeYonedaSheafSectionsEquiv_freeYonedaTopToLocallyConstant X)
    let sZ : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj Ztop.obj :=
      Presheaf.germ Ztop.obj ⊤ x (Opens.mem_top x) c1
    let gZ : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj P ≅
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj Ztop.obj :=
      @asIso _ _ _ _ ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) hsh
    let z0 : ULift.{u} ℤ := (freeTopPresheafStalkIso X x).hom (gZ.inv sZ)
    have hφ_z0 : φ z0 = ULift.up 1 := by
      have h1 : (freeTopPresheafStalkIso X x).inv z0 = gZ.inv sZ :=
        ConcreteCategory.congr_hom (freeTopPresheafStalkIso X x).hom_inv_id (gZ.inv sZ)
      have h2 : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η (gZ.inv sZ) =
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            (freeYonedaTopToLocallyConstant X).hom sZ := by
        have hcomp : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η =
            gZ.hom ≫ (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              (freeYonedaTopToLocallyConstant X).hom :=
          (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _
        rw [hcomp, ConcreteCategory.comp_apply]
        exact congrArg _ (ConcreteCategory.congr_hom gZ.inv_hom_id sZ)
      have h3 : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (freeYonedaTopToLocallyConstant X).hom sZ =
          Presheaf.germ (locallyConstantAddSheaf X (ULift.{u} ℤ)).obj ⊤ x
            (Opens.mem_top x) oneSec :=
        (Presheaf.stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x)
          (freeYonedaTopToLocallyConstant X).hom c1).trans (congrArg _ hc1)
      change (locallyConstantUliftIntStalkIso X x).hom
        ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η
          ((freeTopPresheafStalkIso X x).inv z0)) = ULift.up 1
      rw [h1, h2, h3]
      exact locallyConstantUliftIntStalkIso_hom_germ_top_const X x (Opens.mem_top x) (ULift.up 1)
    rw [ConcreteCategory.isIso_iff_bijective]
    have hm : z0.down * (φ (ULift.up 1)).down = 1 := by
      have hz0_eq : z0 = z0.down • (ULift.up 1 : ULift.{u} ℤ) := by ext; simp
      have := congrArg ULift.down (hφ_z0.symm.trans (by rw [hz0_eq, map_zsmul]))
      simpa [zsmul_eq_mul] using this.symm
    have hne : (φ (ULift.up 1)).down ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hm; exact one_ne_zero hm.symm
    refine ⟨(injective_iff_map_eq_zero φ.hom).mpr fun ⟨n⟩ hn ↦ ?_,
      fun ⟨n⟩ ↦ ⟨n • z0, by rw [map_zsmul, hφ_z0]; ext; simp⟩⟩
    have hn_eq : (ULift.up n : ULift.{u} ℤ) = n • (ULift.up 1 : ULift.{u} ℤ) := by ext; simp
    have hmul : n * (φ (ULift.up 1)).down = 0 := by
      have := congrArg ULift.down ((by rw [hn_eq, map_zsmul] :
        φ (ULift.up n) = n • φ (ULift.up 1)).symm.trans hn)
      simpa [zsmul_eq_mul] using this
    exact (mul_eq_zero.mp hmul).elim (fun h0 ↦ h0 ▸ rfl) (fun hc ↦ False.elim (hne hc))
  have hiso3 : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (locallyConstantUliftIntStalkIso X x).isIso_hom
      (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (freeTopPresheafStalkIso X x).isIso_inv hiso_φ)
  have hη_map : (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η =
      (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P) ≫
      (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (freeYonedaTopToLocallyConstant X).hom :=
    (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _
  rw [hη_map] at hiso3
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hsh hiso3

/-- Canonical isomorphism between `ℤ_X` and `locallyConstantAddSheaf X (ULift ℤ)`. -/
@[expose] noncomputable def freeYonedaTopIsoLocallyConstant (X : TopCat.{u}) :
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊤ ≅
      locallyConstantAddSheaf X (ULift.{u} ℤ) := asIso (freeYonedaTopToLocallyConstant X)

lemma freeYonedaTopIsoLocallyConstant_def (X : TopCat.{u}) :
    freeYonedaTopIsoLocallyConstant X = asIso (freeYonedaTopToLocallyConstant X) := rfl

@[simp] lemma freeYonedaTopIsoLocallyConstant_hom (X : TopCat.{u}) :
    (freeYonedaTopIsoLocallyConstant X).hom = freeYonedaTopToLocallyConstant X := rfl

/-- On a preirreducible topological space `X`, the free representable sheaf `ℤ_X` is flasque. -/
scoped instance isFlasque_freeYonedaSheafFunctor_top (X : TopCat.{u}) [PreirreducibleSpace X] :
    _root_.TopCat.Presheaf.IsFlasque
      ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊤).obj :=
  _root_.TopCat.Presheaf.IsFlasque.of_iso (F := (locallyConstantAddSheaf X (ULift.{u} ℤ)).obj)
    ((sheafToPresheaf _ _).mapIso (freeYonedaTopIsoLocallyConstant X).symm)

end LocallyConstantAdd

end PaperLib.TopCat

/-! ### Subobject Supremum Quotients and Directed Exhaustion by Representable Subsheaves -/

namespace PaperLib.CategoryTheory

section SubobjectSupQuotient

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- For subobjects `A, B : Subobject X`, `A ↪ A ⊔ B ↠ coker(B ↪ A ⊔ B)` is epi. -/
theorem Subobject.epi_ofLE_sup_comp_cokernel_π (A B : _root_.CategoryTheory.Subobject X) :
    Epi (_root_.CategoryTheory.Subobject.ofLE A (A ⊔ B) le_sup_left ≫
      cokernel.π (_root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right)) := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  have hB : _root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right ≫ cokernel.π _ ≫ g =
      _root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right ≫ cokernel.π _ ≫ h := by
    rw [cokernel.condition_assoc, zero_comp, cokernel.condition_assoc, zero_comp]
  have hdesc : (coprod.desc (_root_.CategoryTheory.Subobject.ofLE A (A ⊔ B) le_sup_left)
      (_root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right) ≫ cokernel.π _) ≫ g =
      (coprod.desc (_root_.CategoryTheory.Subobject.ofLE A (A ⊔ B) le_sup_left)
      (_root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right) ≫ cokernel.π _) ≫ h := by
    ext
    · simpa only [Category.assoc, coprod.inl_desc_assoc] using hgh
    · simpa only [Category.assoc, coprod.inr_desc_assoc] using hB
  have himg : factorThruImage (coprod.desc A.arrow B.arrow) ≫
      (_root_.CategoryTheory.Subobject.supIsoImage A B).inv =
      coprod.desc (_root_.CategoryTheory.Subobject.ofLE A (A ⊔ B) le_sup_left)
        (_root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right) := by
    have h1 : (_root_.CategoryTheory.Subobject.supIsoImage A B).inv ≫ (A ⊔ B).arrow =
        image.ι (coprod.desc A.arrow B.arrow) :=
      IsImage.isoExt_inv_m (_root_.CategoryTheory.Subobject.supIsImage A B) (Image.isImage _)
    rw [← cancel_mono (A ⊔ B).arrow, Category.assoc, h1, image.fac]
    ext <;> simp
  have : Epi (coprod.desc (_root_.CategoryTheory.Subobject.ofLE A (A ⊔ B) le_sup_left)
      (_root_.CategoryTheory.Subobject.ofLE B (A ⊔ B) le_sup_right)) := by
    rw [← himg]; infer_instance
  exact (cancel_epi _).mp hdesc

/-- For `g : G ⟶ X` and `B : Subobject X`, `G ↠ im g ↪ im g ⊔ B ↠ coker(B ↪ im g ⊔ B)` is epi. -/
theorem Subobject.epi_factorThruImageSubobject_comp_cokernel_π {G : C} (g : G ⟶ X)
    (B : _root_.CategoryTheory.Subobject X) :
    Epi (factorThruImageSubobject g ≫
      _root_.CategoryTheory.Subobject.ofLE (imageSubobject g) (imageSubobject g ⊔ B) le_sup_left ≫
      cokernel.π (_root_.CategoryTheory.Subobject.ofLE B (imageSubobject g ⊔ B) le_sup_right)) :=
  have := Subobject.epi_ofLE_sup_comp_cokernel_π (imageSubobject g) B
  epi_comp (factorThruImageSubobject g) _

end SubobjectSupQuotient

namespace Sheaf

section RepresentableExhaustion

open _root_.CategoryTheory (Subobject)
open _root_.CategoryTheory.Sheaf (H)

variable {X : TopCat.{u}}

local instance (priority := high) instHasColimitsOfSizeSheafOpensAddCommGrpCat :
    HasColimitsOfSize.{u, u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasColimits.{u} _

/-- Bundled representable sheaf morphisms `ℤ_U ⟶ F` over open subsets `U : Opens X`. -/
abbrev RepHom (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) : Type u :=
  Σ U : Opens X, (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U ⟶ F

/-- Subobject of `F` generated by the images of `t : Finset (RepHom F)`. -/
@[expose] noncomputable def repSubobject
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (t : Finset (RepHom F)) : Subobject F := t.sup fun p ↦ Limits.imageSubobject p.2

lemma repSubobject_def (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (t : Finset (RepHom F)) : repSubobject F t = t.sup fun p ↦ Limits.imageSubobject p.2 := rfl

@[simp] theorem repSubobject_empty (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    repSubobject F ∅ = ⊥ := Finset.sup_empty

@[simp] theorem repSubobject_insert {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    [DecidableEq (RepHom F)] (p : RepHom F) (t : Finset (RepHom F)) :
    repSubobject F (insert p t) = Limits.imageSubobject p.2 ⊔ repSubobject F t := Finset.sup_insert

/-- The subobject `repSubobject F t` is monotone in the finite set `t : Finset (RepHom F)`. -/
theorem repSubobject_mono (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Monotone (repSubobject F) := fun _ _ h ↦ Finset.sup_mono h

/-- Every abelian sheaf `F` is the supremum of its subsheaves `repSubobject F t`. -/
theorem iSup_repSubobject_eq_top (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (⨆ t : Finset (RepHom F), repSubobject F t) = ⊤ := by
  classical
  let S : Subobject F := ⨆ t : Finset (RepHom F), repSubobject F t
  have : Epi S.arrow := ⟨fun {W} g₁ g₂ hg ↦ by
    have hdiff : S.arrow ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero]; exact hg
    refine sub_eq_zero.mp ?_; ext U s
    let p : RepHom F :=
      ⟨U.unop, (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) U.unop F).symm s⟩
    have hp_le : Limits.imageSubobject p.2 ≤ S := by
      have h1 : Limits.imageSubobject p.2 = repSubobject F {p} := by simp [repSubobject]
      exact h1 ▸ le_iSup (repSubobject F) {p}
    have hp_zero : p.2 ≫ (g₁ - g₂) = 0 := by
      rw [← imageSubobject_arrow_comp p.2, ← Subobject.ofLE_arrow hp_le,
        Category.assoc, Category.assoc, hdiff, comp_zero, comp_zero]
    have hsec := congrArg (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) U.unop W)
      hp_zero
    rw [map_zero, freeYonedaSheafSectionsEquiv_naturality_right,
      AddEquiv.apply_symm_apply] at hsec
    simpa using hsec⟩
  have : IsIso S.arrow := isIso_of_mono_of_epi S.arrow
  rwa [Subobject.isIso_iff_mk_eq_top, Subobject.mk_arrow] at this

/-- Monotone diagram `Finset (RepHom F) ⥤ MonoOver F` given by `repSubobject F`. -/
@[expose] noncomputable def repSubobjectMonoOverFunctor
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Finset (RepHom F) ⥤ MonoOver F :=
  Monotone.functor (repSubobject_mono F) ⋙ Subobject.representative

lemma repSubobjectMonoOverFunctor_def
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    repSubobjectMonoOverFunctor F =
      Monotone.functor (repSubobject_mono F) ⋙ Subobject.representative := rfl

/-- Canonical cocone in `Over F` with point `𝟙 F` over `repSubobjectMonoOverFunctor F`. -/
@[expose] noncomputable def repSubobjectOverCocone
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Cocone (repSubobjectMonoOverFunctor F ⋙ MonoOver.forget F) where
  pt := Over.mk (𝟙 F)
  ι := { app := fun t ↦ Over.homMk (repSubobject F t).arrow (Category.comp_id _)
         naturality := fun _ _ h ↦ Over.OverMorphism.ext
           ((Subobject.underlying_arrow (homOfLE (repSubobject_mono F (leOfHom h)))).trans
             (Category.comp_id _).symm) }

lemma repSubobjectOverCocone_def (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    repSubobjectOverCocone F =
      { pt := Over.mk (𝟙 F)
        ι := { app := fun t ↦ Over.homMk (repSubobject F t).arrow (Category.comp_id _)
               naturality := fun _ _ h ↦ Over.OverMorphism.ext
                 ((Subobject.underlying_arrow (homOfLE (repSubobject_mono F (leOfHom h)))).trans
                   (Category.comp_id _).symm) } } := rfl

@[simp] lemma repSubobjectOverCocone_pt
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (repSubobjectOverCocone F).pt = Over.mk (𝟙 F) := rfl

/-- Every abelian sheaf `F` on `X` is the filtered colimit of its finitely generated representable
subsheaves `(repSubobject F t : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)` indexed by
`Finset (RepHom F)`. -/
noncomputable def isColimitRepSubobjectCocone
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    IsColimit ((Over.forget F).mapCocone (repSubobjectOverCocone F)) := by
  classical
  have : IsFiltered (Finset (RepHom F)) := inferInstance
  have : Mono (repSubobjectOverCocone F).pt.hom := inferInstanceAs (Mono (𝟙 F))
  have hmk : Subobject.mk (repSubobjectOverCocone F).pt.hom =
      ⨆ t : Finset (RepHom F), Subobject.mk ((repSubobjectMonoOverFunctor F).obj t).obj.hom :=
    ((Subobject.isIso_iff_mk_eq_top (𝟙 F)).mp inferInstance).trans
      ((iSup_repSubobject_eq_top F).symm.trans
        (iSup_congr fun t ↦ (Subobject.mk_arrow (repSubobject F t)).symm))
  exact IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
    (repSubobjectMonoOverFunctor F) (repSubobjectOverCocone F) hmk

/-- **Reduction of Global Cohomological Vanishing to Quotients of Free Representable Sheaves.**
On a Noetherian topological space `X`, if in a fixed degree `n : ℕ` every epimorphic quotient `Q`
of `(freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U` (`U : Opens X`) satisfies
`Subsingleton (H Q n)`, then every abelian sheaf `F` on `X` satisfies `Subsingleton (H F n)`. -/
theorem subsingleton_H_of_quotient_freeYoneda [NoetherianSpace X] (n : ℕ)
    (hquot : ∀ (U : Opens X) (Q : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (π : (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U ⟶ Q) [Epi π],
      Subsingleton (H Q n))
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) : Subsingleton (H F n) := by
  classical
  let Sh := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  refine subsingleton_H_of_isColimit_of_forall (isColimitRepSubobjectCocone F) n fun t ↦ ?_
  change Subsingleton (H (Subobject.underlying.obj (repSubobject F t)) n)
  induction t using Finset.induction_on with
  | empty =>
    refine _root_.CategoryTheory.Sheaf.subsingleton_H_of_isZero ?_ n
    rw [repSubobject_empty]; exact (isZero_zero Sh).of_iso Subobject.botCoeIsoZero
  | insert p s _ ih =>
    let B : Subobject F := repSubobject F s
    let AB : Subobject F := repSubobject F (insert p s)
    have hAB : AB = Limits.imageSubobject p.2 ⊔ B := repSubobject_insert p s
    let j : Subobject.underlying.obj B ⟶ Subobject.underlying.obj AB :=
      Subobject.ofLE B AB (hAB ▸ le_sup_right)
    have hS : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j)
        mono_f := inferInstanceAs (Mono (Subobject.ofLE B AB (hAB ▸ le_sup_right)))
        epi_g := inferInstanceAs (Epi (cokernel.π j)) }
    refine _root_.CategoryTheory.Sheaf.H.subsingleton_X₂ hS n ih ?_
    let j' := Subobject.ofLE B (Limits.imageSubobject p.2 ⊔ B) le_sup_right
    have := PaperLib.CategoryTheory.Subobject.epi_factorThruImageSubobject_comp_cokernel_π p.2 B
    let eAB : Subobject.underlying.obj (Limits.imageSubobject p.2 ⊔ B) ≅
        Subobject.underlying.obj AB := eqToIso (congrArg Subobject.underlying.obj hAB.symm)
    have hj_comm : j' ≫ eAB.hom = (Iso.refl _).hom ≫ j := by
      have h1 : eAB.hom ≫ AB.arrow = (Limits.imageSubobject p.2 ⊔ B).arrow :=
        Subobject.arrow_congr _ _ hAB.symm
      rw [Iso.refl_hom, Category.id_comp, ← cancel_mono AB.arrow, Category.assoc, h1,
        Subobject.ofLE_arrow, Subobject.ofLE_arrow]
    let πQ := (factorThruImageSubobject p.2 ≫
      Subobject.ofLE (Limits.imageSubobject p.2) (Limits.imageSubobject p.2 ⊔ B) le_sup_left ≫
      cokernel.π j') ≫ (cokernel.mapIso j' j (Iso.refl _) eAB hj_comm).hom
    have : Epi πQ := epi_comp _ _
    exact hquot p.1 (cokernel j) πQ

end RepresentableExhaustion

end Sheaf

end PaperLib.CategoryTheory

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

namespace PaperLib.TopCat

open _root_.TopCat (Presheaf)

/-- There exists a `[Nontrivial]` preirreducible Noetherian space `X` carrying both a nontrivial
flasque abelian sheaf (the constant sheaf `ℤ_X`) and a non-flasque abelian sheaf (the extension by
zero of `ℤ_X` to a proper nonempty open subset). -/
theorem exists_nontrivial_flasque_and_not_flasque_sheaf :
    ∃ (X : TopCat.{0}), Nontrivial X ∧ NoetherianSpace X ∧ PreirreducibleSpace X ∧
      (∃ F : X.Sheaf AddCommGrpCat.{0}, ¬ IsZero F ∧ _root_.TopCat.Presheaf.IsFlasque F.obj) ∧
      (∃ G : X.Sheaf AddCommGrpCat.{0}, ¬ _root_.TopCat.Presheaf.IsFlasque G.obj) := by
  let X : TopCat.{0} := _root_.TopCat.of Prop
  have hmem_true {s : Set Prop} (hs : IsOpen s) {p : Prop} (hp : p ∈ s) : True ∈ s := by
    by_cases h : p
    · exact eq_true h ▸ hp
    · exact (Filter.mem_top.mp (nhds_false ▸ hs.mem_nhds (eq_false h ▸ hp))) ▸ _root_.trivial
  have : PreirreducibleSpace Prop :=
    PreirreducibleSpace.of_forall_nonempty_inter fun _ _ hU hV ⟨_, hu⟩ ⟨_, hv⟩ ↦
      ⟨True, hmem_true hU hu, hmem_true hV hv⟩
  let C : X.Sheaf AddCommGrpCat.{0} := locallyConstantAddSheaf X (ULift.{0} ℤ)
  have hC_nz : ¬ IsZero C := fun hz ↦ by
    have hsub : Subsingleton (LocallyConstant ↥(⊤ : Opens X) (ULift.{0} ℤ)) :=
      (AddCommGrpCat.isZero_iff_subsingleton).mp
        (((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
          (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op ⊤))).map_isZero hz)
    exact zero_ne_one (ULift.up_inj.mp (DFunLike.congr_fun
      (F := LocallyConstant ↥(⊤ : Opens X) (ULift.{0} ℤ))
      (hsub.elim (LocallyConstant.const _ (ULift.up 0)) (LocallyConstant.const _ (ULift.up 1)))
      ⟨False, Opens.mem_top _⟩))
  let U1 : Opens X := ⟨{True}, isOpen_singleton_true⟩
  let G : X.Sheaf AddCommGrpCat.{0} := Sheaf.openZeroExt U1 C
  have hG_not_fl : ¬ _root_.TopCat.Presheaf.IsFlasque G.obj := fun hfl ↦ by
    have : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{0} (True : X)).map
        (Sheaf.openZeroExtι U1 C).hom) :=
      Sheaf.isIso_stalk_openZeroExtι_of_mem U1 C (Set.mem_singleton _)
    have hG_U1_nontriv : ¬ IsZero (G.obj.obj (op U1)) := fun hzU1 ↦ by
      have hz_stalkG : IsZero ((Presheaf.stalkFunctor AddCommGrpCat.{0}
          (True : X)).obj G.obj) :=
        (Presheaf.isZero_stalk_iff G.obj (True : X)).mpr
          fun V _ hxV ↦ ⟨V ⊓ U1, inf_le_left, ⟨hxV, Set.mem_singleton _⟩, by
            have hVU1 : V ⊓ U1 = U1 := le_antisymm inf_le_right fun _ hz ↦ by
              cases Set.mem_singleton_iff.mp hz; exact ⟨hxV, Set.mem_singleton _⟩
            exact ((AddCommGrpCat.isZero_iff_subsingleton).mp
              (hzU1.of_iso (G.obj.mapIso (eqToIso hVU1.symm).op))).elim _ _⟩
      have hz_Z : IsZero (AddCommGrpCat.of (ULift.{0} ℤ)) :=
        (hz_stalkG.of_iso (asIso ((Presheaf.stalkFunctor AddCommGrpCat.{0}
          (True : X)).map (Sheaf.openZeroExtι U1 C).hom)).symm).of_iso
          (locallyConstantUliftIntStalkIso X (True : X)).symm
      exact zero_ne_one (ULift.up_inj.mp
        (((AddCommGrpCat.isZero_iff_subsingleton).mp hz_Z).elim (ULift.up 0) (ULift.up 1)))
    have hG_top_sub : Subsingleton (G.obj.obj (op ⊤)) := ⟨fun s₁ s₂ ↦ by
      apply (AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp
        ((_root_.CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp
          (Sheaf.mono_openZeroExtι U1 C)) (op ⊤))
      let c₁ : LocallyConstant ↥(⊤ : Opens X) (ULift.{0} ℤ) :=
        (Sheaf.openZeroExtι U1 C).hom.app (op ⊤) s₁
      let c₂ : LocallyConstant ↥(⊤ : Opens X) (ULift.{0} ℤ) :=
        (Sheaf.openZeroExtι U1 C).hom.app (op ⊤) s₂
      have hs0 : G.presheaf.germ ⊤ (False : X) (Opens.mem_top _) s₁ =
          G.presheaf.germ ⊤ (False : X) (Opens.mem_top _) s₂ :=
        ((AddCommGrpCat.isZero_iff_subsingleton).mp (Sheaf.isZero_stalk_openZeroExt_of_notMem U1 C
          fun h ↦ (Set.mem_singleton_iff.mp h).mpr _root_.trivial)).elim _ _
      have hc0_germ : C.presheaf.germ ⊤ (False : X) (Opens.mem_top _) c₁ =
          C.presheaf.germ ⊤ (False : X) (Opens.mem_top _) c₂ := by
        rw [← Presheaf.stalkFunctor_map_germ_apply ⊤ (False : X)
          (Opens.mem_top _) (Sheaf.openZeroExtι U1 C).hom s₁,
          ← Presheaf.stalkFunctor_map_germ_apply ⊤ (False : X)
          (Opens.mem_top _) (Sheaf.openZeroExtι U1 C).hom s₂, hs0]
      have hc0_val : c₁ ⟨False, Opens.mem_top _⟩ = c₂ ⟨False, Opens.mem_top _⟩ := by
        have h1 : c₁ = LocallyConstant.const _ (c₁ ⟨False, Opens.mem_top _⟩) :=
          LocallyConstant.ext fun y ↦ locallyConstant_apply_eq_of_open c₁ y _
        have h2 : c₂ = LocallyConstant.const _ (c₂ ⟨False, Opens.mem_top _⟩) :=
          LocallyConstant.ext fun y ↦ locallyConstant_apply_eq_of_open c₂ y _
        have h1g := locallyConstantUliftIntStalkIso_hom_germ_top_const X
          (False : X) (Opens.mem_top _) (c₁ ⟨False, Opens.mem_top _⟩)
        have h2g := locallyConstantUliftIntStalkIso_hom_germ_top_const X
          (False : X) (Opens.mem_top _) (c₂ ⟨False, Opens.mem_top _⟩)
        change (locallyConstantUliftIntStalkIso X _).hom (C.presheaf.germ ⊤ _ _ _) = _ at h1g h2g
        rw [← h1] at h1g; rw [← h2] at h2g
        exact h1g.symm.trans ((congrArg (locallyConstantUliftIntStalkIso X _).hom hc0_germ).trans
          h2g)
      exact LocallyConstant.ext fun y ↦ (locallyConstant_apply_eq_of_open c₁ y _).trans
        (hc0_val.trans (locallyConstant_apply_eq_of_open c₂ _ y))⟩
    have hsurj := (AddCommGrpCat.epi_iff_surjective (G.obj.map (homOfLE (le_top : U1 ≤ ⊤)).op)).mp
      (hfl.epi _)
    exact hG_U1_nontriv ((AddCommGrpCat.isZero_iff_subsingleton).mpr ⟨fun a b ↦ by
      obtain ⟨ta, rfl⟩ := hsurj a; obtain ⟨tb, rfl⟩ := hsurj b
      exact congrArg _ (hG_top_sub.elim ta tb)⟩)
  exact ⟨X, inferInstance, inferInstance, inferInstance, ⟨C, hC_nz, inferInstance⟩, ⟨G, hG_not_fl⟩⟩

end PaperLib.TopCat
