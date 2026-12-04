module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Functoriality
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.RingTheory.Ideal.Maximal
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic

/-!
# Fpqc Prestack Bridge for Quasi-Coherent Sheaves, Free Sheaves, and Graded Algebras

This module bridges the abelian category `QuasicoherentSheaf S` (with `QuasicoherentSheaf.pullback`
and finite free sheaves `QuasicoherentSheaf.free`), the fpqc prestack and conservativity theory of
`Descent.qcohPseudofunctor` and `Scheme.Modules`, and the category `GradedQuasicoherentAlgebra S`
of nonnegatively graded quasi-coherent `𝒪_S`-algebras with `GradedQuasicoherentAlgebra.pullback`
and `GradedQuasicoherentAlgebra.degree`.

1. **Fpqc conservativity on `QuasicoherentSheaf S`**: transporting fpqc separation, isomorphism
   reflection, monomorphism/epimorphism/vanishing conservativity, and exact/short-exact reflection
   and conservativity from `S.Modules` into the abelian full subcategory `QuasicoherentSheaf S` via
   the exact fully faithful inclusion `QuasicoherentSheaf.inclusionMod S`, together with
   compatibility with the descent-data comparison functor `Descent.qcohPseudofunctor.toDescentData`.
2. **Pullback and canonical descent data of finite free quasi-coherent sheaves**: lifting
   `SheafOfModules.pullbackObjFreeIso` to `QuasicoherentSheaf.free`, proving naturality with
   respect to `SheafOfModules.freeMap`, assembling the explicit canonical descent datum
   `freeQuasicoherentCanonDescentDatum`, and proving its natural isomorphism with
   `(Descent.qcohPseudofunctor.toDescentData f).obj (QuasicoherentSheaf.free S I)`.
3. **Degreewise fpqc conservativity for `GradedQuasicoherentAlgebra S`**: lifting fpqc reflection
   and conservativity of isomorphisms (including reconstruction of the inverse graded algebra
   morphism), monomorphisms, epimorphisms, exactness, and short exactness degree by degree across
   `GradedQuasicoherentAlgebra.pullback` and `GradedQuasicoherentAlgebra.degree` via
   `GradedQuasicoherentAlgebra.pullbackDegreeIso`.
4. **Non-vacuity witness**: exhibiting a concrete nontrivial scheme (`Spec ℤ`), flat two-leg fpqc
   cover, nonzero finite free quasi-coherent sheaf (`Fin 2`), canonical descent isomorphism, and
   nontrivial graded symmetric algebra satisfying all bridge hypotheses simultaneously.

## Main declarations

- `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_hom_ext_of_fpqc`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_reflects_fpqcMono`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_preserves_fpqcMono`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_iff_fpqcMono`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_iff_fpqcEpi`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_iff_fpqcIsZero`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_reflects_fpqcExact`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_exact_iff_of_fpqc`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_reflects_fpqcShortExact`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_shortExact_iff_of_fpqc`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_reflects_fpqcIso`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_iff_fpqcIso`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_isIso_of_descentDataIso`,
  `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_iff_descentDataIso`.
- `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherentPullbackIso`,
  `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherentMap`,
  `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherent_pullback_map_freeMap`,
  `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherentCanonDescentDatum`,
  `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherent_descentDatum_canon`,
  `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherentCanonDescentDatumMap`,
  `AlgebraicGeometry.GradedQcohProjInterop.freeQuasicoherent_descentDatum_naturality`.
- `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_pullbackDegree_hom_ext_of_fpqc`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_isIso_of_degree_isIso`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcIso_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcIso_qcohPullback_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_reflects_fpqcMono_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcMono_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcEpi_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebraDegreeShortComplex`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_pullback_degree_comp_zero`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcExact_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcExact_iff_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcShortExact_degreewise`,
  `AlgebraicGeometry.GradedQcohProjInterop.gradedAlgebra_fpqcShortExact_iff_degreewise`.
- `AlgebraicGeometry.GradedQcohProjInterop.qcohPullback_fpqc_free_and_graded_witness`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry

universe v u

namespace AlgebraicGeometry.GradedQcohProjInterop

noncomputable section

/-! ### 1. Fpqc Conservativity and Exactness on `QuasicoherentSheaf` -/

section QcohFpqcConservativity

private lemma eqToHom_comp_cancel {C : Type*} [Category* C] {A B C' D : C}
    (h₁ : A = B) (h₂ : C' = D) (g : B ⟶ C') :
    (eqToHom h₁ ≫ g ≫ eqToHom h₂) ≫ eqToHom h₂.symm = eqToHom h₁ ≫ g := by
  subst h₁ h₂
  simp

private lemma eqToHom_conj_comm {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ C₁ C₂ : C}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (u : A₂ ⟶ B₂) (v : B₂ ⟶ C₂) (w : A₂ ⟶ C₁) (z : C₁ ⟶ C₂)
    (h : u ≫ v = w ≫ z) :
    (eqToHom hA ≫ u ≫ eqToHom hB.symm) ≫ (eqToHom hB ≫ v) = (eqToHom hA ≫ w) ≫ z := by
  subst hA hB
  simpa using h

private lemma eq_of_eqToHom_conj {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ : C}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {u v : A₂ ⟶ B₂}
    (h : eqToHom hA ≫ u ≫ eqToHom hB.symm = eqToHom hA ≫ v ≫ eqToHom hB.symm) : u = v := by
  subst hA hB
  simpa using h

private lemma isIso_of_eqToHom_conj {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ : C}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {u : A₂ ⟶ B₂}
    (h : IsIso (eqToHom hA ≫ u ≫ eqToHom hB.symm)) : IsIso u := by
  subst hA hB
  simpa using h

private def pullbackInclusionIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    QuasicoherentSheaf.pullback f ⋙ QuasicoherentSheaf.inclusionMod X ≅
      QuasicoherentSheaf.inclusionMod Y ⋙ Scheme.Modules.pullback f :=
  NatIso.ofComponents (fun E ↦ eqToIso (QuasicoherentSheaf.pullback_obj_obj f E)) fun {E F} φ ↦ by
    change ((QuasicoherentSheaf.pullback f).map φ).hom ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f E) ≫ (Scheme.Modules.pullback f).map φ.hom
    rw [QuasicoherentSheaf.pullback_map_hom]
    exact eqToHom_comp_cancel (QuasicoherentSheaf.pullback_obj_obj f E)
      (QuasicoherentSheaf.pullback_obj_obj f F).symm ((Scheme.Modules.pullback f).map φ.hom)

private lemma mono_iff_mono_inclusionMod {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) :
    Mono φ ↔ Mono ((QuasicoherentSheaf.inclusionMod S).map φ) :=
  ⟨fun _ ↦ (QuasicoherentSheaf.inclusionMod S).map_mono φ,
    fun h ↦ CategoryTheory.Functor.mono_of_mono_map (QuasicoherentSheaf.inclusionMod S) h⟩

private lemma epi_iff_epi_inclusionMod {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) :
    Epi φ ↔ Epi ((QuasicoherentSheaf.inclusionMod S).map φ) :=
  ⟨fun _ ↦ (QuasicoherentSheaf.inclusionMod S).map_epi φ,
    fun h ↦ CategoryTheory.Functor.epi_of_epi_map (QuasicoherentSheaf.inclusionMod S) h⟩

private lemma isIso_iff_isIso_inclusionMod {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) :
    IsIso φ ↔ IsIso ((QuasicoherentSheaf.inclusionMod S).map φ) :=
  ⟨fun _ ↦ (QuasicoherentSheaf.inclusionMod S).map_isIso φ, fun h ↦ by
    have : IsIso ((QuasicoherentSheaf.inclusionMod S).map φ) := h
    exact isIso_of_reflects_iso φ (QuasicoherentSheaf.inclusionMod S)⟩

private lemma isZero_iff_isZero_inclusionMod {S : Scheme.{u}} (M : QuasicoherentSheaf S) :
    Limits.IsZero M ↔ Limits.IsZero ((QuasicoherentSheaf.inclusionMod S).obj M) := by
  refine ⟨fun hM ↦ (QuasicoherentSheaf.inclusionMod S).map_isZero hM, fun hM ↦ ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero]
  apply (QuasicoherentSheaf.inclusionMod S).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (Limits.IsZero.iff_id_eq_zero _).mp hM

private lemma pullback_map_eq_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : QuasicoherentSheaf Y} (φ ψ : M ⟶ N) :
    (QuasicoherentSheaf.pullback f).map φ = (QuasicoherentSheaf.pullback f).map ψ ↔
      (Scheme.Modules.pullback f).map ((QuasicoherentSheaf.inclusionMod Y).map φ) =
        (Scheme.Modules.pullback f).map ((QuasicoherentSheaf.inclusionMod Y).map ψ) := by
  let e := pullbackInclusionIso f
  constructor
  · intro h
    have h' : (QuasicoherentSheaf.inclusionMod X).map ((QuasicoherentSheaf.pullback f).map φ) =
        (QuasicoherentSheaf.inclusionMod X).map ((QuasicoherentSheaf.pullback f).map ψ) :=
      congrArg (QuasicoherentSheaf.inclusionMod X).map h
    rw [← cancel_epi (e.hom.app M)]
    exact (e.hom.naturality φ).symm.trans ((congrArg (· ≫ e.hom.app N) h').trans
      (e.hom.naturality ψ))
  · intro h
    refine (QuasicoherentSheaf.inclusionMod X).map_injective ?_
    rw [← cancel_mono (e.hom.app N)]
    exact (e.hom.naturality φ).trans ((congrArg (e.hom.app M ≫ ·) h).trans
      (e.hom.naturality ψ).symm)

private lemma mono_iff_of_iso_comm {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ : C}
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) {u : A₁ ⟶ B₁} {v : A₂ ⟶ B₂}
    (h : u ≫ eB.hom = eA.hom ≫ v) : Mono u ↔ Mono v :=
  ⟨fun _ ↦ (mono_comp_iff_of_isIso eA.hom v).mp (by rw [← h]; exact mono_comp _ _),
    fun _ ↦ by
      have : Mono (u ≫ eB.hom) := by rw [h]; exact mono_comp _ _
      exact mono_of_mono u eB.hom⟩

private lemma epi_iff_of_iso_comm {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ : C}
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) {u : A₁ ⟶ B₁} {v : A₂ ⟶ B₂}
    (h : u ≫ eB.hom = eA.hom ≫ v) : Epi u ↔ Epi v :=
  ⟨fun _ ↦ by
      have : Epi (eA.hom ≫ v) := by rw [← h]; exact epi_comp _ _
      exact epi_of_epi eA.hom v,
    fun _ ↦ (epi_comp_iff_of_isIso u eB.hom).mp (by rw [h]; exact epi_comp _ _)⟩

private lemma isIso_iff_of_iso_comm {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ : C}
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) {u : A₁ ⟶ B₁} {v : A₂ ⟶ B₂}
    (h : u ≫ eB.hom = eA.hom ≫ v) : IsIso u ↔ IsIso v :=
  ⟨fun _ ↦ by
      have : IsIso (eA.hom ≫ v) := by rw [← h]; infer_instance
      exact IsIso.of_isIso_comp_left eA.hom v,
    fun _ ↦ by
      have : IsIso (u ≫ eB.hom) := by rw [h]; infer_instance
      exact IsIso.of_isIso_comp_right u eB.hom⟩

private lemma mono_pullback_map_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : QuasicoherentSheaf Y} (φ : M ⟶ N) :
    Mono ((QuasicoherentSheaf.pullback f).map φ) ↔
      Mono ((Scheme.Modules.pullback f).map ((QuasicoherentSheaf.inclusionMod Y).map φ)) :=
  (mono_iff_mono_inclusionMod _).trans <|
    mono_iff_of_iso_comm ((pullbackInclusionIso f).app M) ((pullbackInclusionIso f).app N)
      ((pullbackInclusionIso f).hom.naturality φ)

private lemma epi_pullback_map_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : QuasicoherentSheaf Y} (φ : M ⟶ N) :
    Epi ((QuasicoherentSheaf.pullback f).map φ) ↔
      Epi ((Scheme.Modules.pullback f).map ((QuasicoherentSheaf.inclusionMod Y).map φ)) :=
  (epi_iff_epi_inclusionMod _).trans <|
    epi_iff_of_iso_comm ((pullbackInclusionIso f).app M) ((pullbackInclusionIso f).app N)
      ((pullbackInclusionIso f).hom.naturality φ)

private lemma isIso_pullback_map_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : QuasicoherentSheaf Y} (φ : M ⟶ N) :
    IsIso ((QuasicoherentSheaf.pullback f).map φ) ↔
      IsIso ((Scheme.Modules.pullback f).map ((QuasicoherentSheaf.inclusionMod Y).map φ)) :=
  (isIso_iff_isIso_inclusionMod _).trans <|
    isIso_iff_of_iso_comm ((pullbackInclusionIso f).app M) ((pullbackInclusionIso f).app N)
      ((pullbackInclusionIso f).hom.naturality φ)

private lemma shortComplex_exact_iff_map_inclusionMod {S : Scheme.{u}}
    (C : ShortComplex (QuasicoherentSheaf S)) :
    C.Exact ↔ (C.map (QuasicoherentSheaf.inclusionMod S)).Exact :=
  (C.exact_map_iff_of_faithful (QuasicoherentSheaf.inclusionMod S)).symm

private lemma shortComplex_shortExact_iff_map_inclusionMod {S : Scheme.{u}}
    (C : ShortComplex (QuasicoherentSheaf S)) :
    C.ShortExact ↔ (C.map (QuasicoherentSheaf.inclusionMod S)).ShortExact := by
  refine ⟨fun hC ↦ hC.map_of_exact (QuasicoherentSheaf.inclusionMod S), fun hC ↦ ?_⟩
  refine ShortComplex.ShortExact.mk'
    ((shortComplex_exact_iff_map_inclusionMod C).mpr hC.exact)
    ((mono_iff_mono_inclusionMod C.f).mpr hC.mono_f)
    ((epi_iff_epi_inclusionMod C.g).mpr hC.epi_g)

private def shortComplexPullbackInclusionIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (C : ShortComplex (QuasicoherentSheaf Y)) :
    (C.map (QuasicoherentSheaf.pullback f)).map (QuasicoherentSheaf.inclusionMod X) ≅
      (C.map (QuasicoherentSheaf.inclusionMod Y)).map (Scheme.Modules.pullback f) :=
  ShortComplex.isoMk
    ((pullbackInclusionIso f).app C.X₁)
    ((pullbackInclusionIso f).app C.X₂)
    ((pullbackInclusionIso f).app C.X₃)
    ((pullbackInclusionIso f).hom.naturality C.f).symm
    ((pullbackInclusionIso f).hom.naturality C.g).symm

private lemma modules_isZero_iff_of_fpqc {S : Scheme.{u}} {M : S.Modules} [M.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Limits.IsZero M ↔ ∀ i, Limits.IsZero ((Scheme.Modules.pullback (f i)).obj M) := by
  refine ⟨fun hM i ↦ (Scheme.Modules.pullback (f i)).map_isZero hM, fun h ↦ ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero]
  refine Scheme.Modules.Hom.ext_of_fpqc (𝟙 M) 0 f hf fun i ↦ ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (Limits.IsZero.iff_id_eq_zero _).mp (h i)

private lemma modules_epi_iff_of_fpqc {S : Scheme.{u}} {M N : S.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Epi φ ↔ ∀ i, Epi ((Scheme.Modules.pullback (f i)).map φ) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have : (Limits.cokernel φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel φ
  refine Abelian.epi_of_cokernel_π_eq_zero φ
    (Scheme.Modules.Hom.ext_of_fpqc (Limits.cokernel.π φ) 0 f hf fun i ↦ ?_)
  have := h i
  rw [CategoryTheory.Functor.map_zero, ← cancel_epi ((Scheme.Modules.pullback (f i)).map φ),
    ← CategoryTheory.Functor.map_comp, Limits.cokernel.condition,
    CategoryTheory.Functor.map_zero, Limits.comp_zero]

private lemma modules_mono_of_fpqc {S : Scheme.{u}} {M N : S.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, Mono ((Scheme.Modules.pullback (f i)).map φ)) : Mono φ :=
  Abelian.mono_of_kernel_ι_eq_zero φ
    (Scheme.Modules.Hom.ext_of_fpqc (Limits.kernel.ι φ) 0 f hf fun i ↦ by
      have := h i
      rw [CategoryTheory.Functor.map_zero, ← cancel_mono ((Scheme.Modules.pullback (f i)).map φ),
        ← CategoryTheory.Functor.map_comp, Limits.kernel.condition,
        CategoryTheory.Functor.map_zero, Limits.zero_comp])

private lemma modules_mono_iff_of_fpqc {S : Scheme.{u}} {M N : S.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Mono φ ↔ ∀ i, Mono ((Scheme.Modules.pullback (f i)).map φ) :=
  ⟨fun _ i ↦ (f i).mono_pullback_map_of_flat φ, modules_mono_of_fpqc φ f hf⟩

private lemma modules_shortComplex_exact_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (C.map (Scheme.Modules.pullback (f i))).Exact) : C.Exact := by
  rw [C.exact_iff_mono_cokernel_desc]
  have : (Limits.cokernel C.f).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel C.f
  refine modules_mono_of_fpqc (Limits.cokernel.desc C.f C.g C.zero) f hf fun i ↦ ?_
  let F := Scheme.Modules.pullback (f i)
  have hdesc : (Limits.PreservesCokernel.iso F C.f).inv ≫
      F.map (Limits.cokernel.desc C.f C.g C.zero) =
      Limits.cokernel.desc (C.map F).f (C.map F).g (C.map F).zero := by
    rw [Limits.PreservesCokernel.iso_inv, ← cancel_epi (Limits.cokernel.π (F.map C.f)),
      Limits.π_comp_cokernelComparison_assoc, ← F.map_comp, Limits.cokernel.π_desc]
    exact (Limits.cokernel.π_desc (C.map F).f (C.map F).g (C.map F).zero).symm
  have : Mono (Limits.cokernel.desc (C.map F).f (C.map F).g (C.map F).zero) :=
    (h i).mono_cokernelDesc
  have : Mono ((Limits.PreservesCokernel.iso F C.f).inv ≫
      F.map (Limits.cokernel.desc C.f C.g C.zero)) := by
    rwa [hdesc]
  exact (mono_comp_iff_of_isIso (Limits.PreservesCokernel.iso F C.f).inv _).mp this

private lemma modules_shortComplex_shortExact_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (C.map (Scheme.Modules.pullback (f i))).ShortExact) : C.ShortExact :=
  ShortComplex.ShortExact.mk' (modules_shortComplex_exact_of_fpqc C f hf fun i ↦ (h i).exact)
    (modules_mono_of_fpqc C.f f hf fun i ↦ (h i).mono_f)
    ((modules_epi_iff_of_fpqc C.g f hf).mpr fun i ↦ (h i).epi_g)

private lemma modules_shortComplex_exact_iff_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    C.Exact ↔ ∀ i, (C.map (Scheme.Modules.pullback (f i))).Exact :=
  ⟨fun hC i ↦ (f i).exact_map_pullback_of_flat C hC, modules_shortComplex_exact_of_fpqc C f hf⟩

private lemma modules_shortComplex_shortExact_iff_of_fpqc {S : Scheme.{u}}
    (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    C.ShortExact ↔ ∀ i, (C.map (Scheme.Modules.pullback (f i))).ShortExact :=
  ⟨fun hC i ↦ (f i).shortExact_map_pullback_of_flat C hC,
    modules_shortComplex_shortExact_of_fpqc C f hf⟩

/-- **Fpqc Separation of Morphisms in `QuasicoherentSheaf S`.** Two morphisms of quasi-coherent
sheaves on `S` coincide if their pullbacks along every member of an fpqc covering family agree. -/
theorem qcohPullback_hom_ext_of_fpqc {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ ψ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (QuasicoherentSheaf.pullback (f i)).map φ =
      (QuasicoherentSheaf.pullback (f i)).map ψ) : φ = ψ := by
  have : ((QuasicoherentSheaf.inclusionMod S).obj N).IsQuasicoherent := N.property
  refine (QuasicoherentSheaf.inclusionMod S).map_injective ?_
  refine Scheme.Modules.Hom.ext_of_fpqc
    ((QuasicoherentSheaf.inclusionMod S).map φ)
    ((QuasicoherentSheaf.inclusionMod S).map ψ) f hf fun i ↦ ?_
  exact (pullback_map_eq_iff (f i) φ ψ).mp (h i)

/-- **Fpqc Reflection of Monomorphisms in `QuasicoherentSheaf S`.** A morphism `φ : M ⟶ N` in
`QuasicoherentSheaf S` is a monomorphism whenever every pullback along an fpqc covering family is a
monomorphism (with no flatness assumption on the legs `f i`). -/
theorem qcohPullback_reflects_fpqcMono {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, Mono ((QuasicoherentSheaf.pullback (f i)).map φ)) : Mono φ := by
  have : ((QuasicoherentSheaf.inclusionMod S).obj M).IsQuasicoherent := M.property
  refine (mono_iff_mono_inclusionMod φ).mpr
    (modules_mono_of_fpqc ((QuasicoherentSheaf.inclusionMod S).map φ) f hf fun i ↦ ?_)
  exact (mono_pullback_map_iff (f i) φ).mp (h i)

/-- **Fpqc Conservativity of Monomorphisms in `QuasicoherentSheaf S`.** Along an fpqc covering
family `f : ∀ i, X i ⟶ S` with flat legs, a morphism `φ : M ⟶ N` in `QuasicoherentSheaf S` is a
monomorphism if and only if every pullback `(QuasicoherentSheaf.pullback (f i)).map φ` is a
monomorphism. -/
theorem qcohPullback_iff_fpqcMono {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Mono φ ↔ ∀ i, Mono ((QuasicoherentSheaf.pullback (f i)).map φ) := by
  have : ((QuasicoherentSheaf.inclusionMod S).obj M).IsQuasicoherent := M.property
  have : ((QuasicoherentSheaf.inclusionMod S).obj N).IsQuasicoherent := N.property
  rw [mono_iff_mono_inclusionMod φ,
    modules_mono_iff_of_fpqc ((QuasicoherentSheaf.inclusionMod S).map φ) f hf]
  exact forall_congr' fun i ↦ (mono_pullback_map_iff (f i) φ).symm

/-- **Fpqc Preservation of Monomorphisms in `QuasicoherentSheaf S`.** Along an fpqc covering family
`f : ∀ i, X i ⟶ S` with flat legs, pullback along each leg preserves monomorphisms of
quasi-coherent sheaves. -/
theorem qcohPullback_preserves_fpqcMono {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) [Mono φ] (i : ι) :
    Mono ((QuasicoherentSheaf.pullback (f i)).map φ) :=
  (qcohPullback_iff_fpqcMono φ f hf).mp inferInstance i

/-- **Fpqc Conservativity of Epimorphisms in `QuasicoherentSheaf S`.** A morphism `φ : M ⟶ N` in
`QuasicoherentSheaf S` is an epimorphism if and only if every pullback along an fpqc covering family
is an epimorphism (with no flatness assumption). -/
theorem qcohPullback_iff_fpqcEpi {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Epi φ ↔ ∀ i, Epi ((QuasicoherentSheaf.pullback (f i)).map φ) := by
  have : ((QuasicoherentSheaf.inclusionMod S).obj M).IsQuasicoherent := M.property
  have : ((QuasicoherentSheaf.inclusionMod S).obj N).IsQuasicoherent := N.property
  rw [epi_iff_epi_inclusionMod φ,
    modules_epi_iff_of_fpqc ((QuasicoherentSheaf.inclusionMod S).map φ) f hf]
  exact forall_congr' fun i ↦ (epi_pullback_map_iff (f i) φ).symm

/-- **Fpqc Conservativity of Vanishing in `QuasicoherentSheaf S`.** A quasi-coherent sheaf `M` on
`S` is a zero object if and only if every pullback along an fpqc covering family is zero. -/
theorem qcohPullback_iff_fpqcIsZero {S : Scheme.{u}} (M : QuasicoherentSheaf S)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Limits.IsZero M ↔ ∀ i, Limits.IsZero ((QuasicoherentSheaf.pullback (f i)).obj M) := by
  have : ((QuasicoherentSheaf.inclusionMod S).obj M).IsQuasicoherent := M.property
  rw [isZero_iff_isZero_inclusionMod M,
    modules_isZero_iff_of_fpqc (M := (QuasicoherentSheaf.inclusionMod S).obj M) f hf]
  refine forall_congr' fun i ↦ ?_
  rw [isZero_iff_isZero_inclusionMod]
  exact ⟨fun h ↦ Limits.IsZero.of_iso h ((pullbackInclusionIso (f i)).app M),
    fun h ↦ Limits.IsZero.of_iso h ((pullbackInclusionIso (f i)).app M).symm⟩

/-- **Fpqc Reflection of Exactness in `QuasicoherentSheaf S`.** A short complex `C` in
`QuasicoherentSheaf S` is exact whenever every pullback along an fpqc covering family is exact
(with no flatness assumption on the legs `f i`). -/
theorem qcohPullback_reflects_fpqcExact {S : Scheme.{u}}
    (C : ShortComplex (QuasicoherentSheaf S)) {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (C.map (QuasicoherentSheaf.pullback (f i))).Exact) : C.Exact := by
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₁.IsQuasicoherent := C.X₁.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₂.IsQuasicoherent := C.X₂.property
  rw [shortComplex_exact_iff_map_inclusionMod]
  refine modules_shortComplex_exact_of_fpqc _ f hf fun i ↦ ?_
  exact (ShortComplex.exact_iff_of_iso (shortComplexPullbackInclusionIso (f i) C)).mp
    ((shortComplex_exact_iff_map_inclusionMod _).mp (h i))

/-- **Fpqc Conservativity of Exactness in `QuasicoherentSheaf S`.** Along an fpqc covering family
with flat legs, a short complex `C` in `QuasicoherentSheaf S` is exact if and only if every
pulled-back short complex `C.map (QuasicoherentSheaf.pullback (f i))` is exact. -/
theorem qcohPullback_exact_iff_of_fpqc {S : Scheme.{u}}
    (C : ShortComplex (QuasicoherentSheaf S)) {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    C.Exact ↔ ∀ i, (C.map (QuasicoherentSheaf.pullback (f i))).Exact := by
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₁.IsQuasicoherent := C.X₁.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₂.IsQuasicoherent := C.X₂.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₃.IsQuasicoherent := C.X₃.property
  rw [shortComplex_exact_iff_map_inclusionMod,
    modules_shortComplex_exact_iff_of_fpqc
      (C.map (QuasicoherentSheaf.inclusionMod S)) f hf]
  refine forall_congr' fun i ↦ ?_
  rw [shortComplex_exact_iff_map_inclusionMod]
  exact (ShortComplex.exact_iff_of_iso (shortComplexPullbackInclusionIso (f i) C)).symm

/-- **Fpqc Reflection of Short Exactness in `QuasicoherentSheaf S`.** A short complex `C` in
`QuasicoherentSheaf S` is short exact whenever every pullback along an fpqc covering family is
short exact (with no flatness assumption on the legs `f i`). -/
theorem qcohPullback_reflects_fpqcShortExact {S : Scheme.{u}}
    (C : ShortComplex (QuasicoherentSheaf S)) {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (C.map (QuasicoherentSheaf.pullback (f i))).ShortExact) : C.ShortExact := by
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₁.IsQuasicoherent := C.X₁.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₂.IsQuasicoherent := C.X₂.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₃.IsQuasicoherent := C.X₃.property
  rw [shortComplex_shortExact_iff_map_inclusionMod]
  refine modules_shortComplex_shortExact_of_fpqc _ f hf fun i ↦ ?_
  exact (ShortComplex.shortExact_iff_of_iso (shortComplexPullbackInclusionIso (f i) C)).mp
    ((shortComplex_shortExact_iff_map_inclusionMod _).mp (h i))

/-- **Fpqc Conservativity of Short Exactness in `QuasicoherentSheaf S`.** Along an fpqc covering
family with flat legs, a short complex `C` in `QuasicoherentSheaf S` is short exact if and only if
every pulled-back short complex `C.map (QuasicoherentSheaf.pullback (f i))` is short exact. -/
theorem qcohPullback_shortExact_iff_of_fpqc {S : Scheme.{u}}
    (C : ShortComplex (QuasicoherentSheaf S)) {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    C.ShortExact ↔ ∀ i, (C.map (QuasicoherentSheaf.pullback (f i))).ShortExact := by
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₁.IsQuasicoherent := C.X₁.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₂.IsQuasicoherent := C.X₂.property
  have : (C.map (QuasicoherentSheaf.inclusionMod S)).X₃.IsQuasicoherent := C.X₃.property
  rw [shortComplex_shortExact_iff_map_inclusionMod,
    modules_shortComplex_shortExact_iff_of_fpqc
      (C.map (QuasicoherentSheaf.inclusionMod S)) f hf]
  refine forall_congr' fun i ↦ ?_
  rw [shortComplex_shortExact_iff_map_inclusionMod]
  exact (ShortComplex.shortExact_iff_of_iso (shortComplexPullbackInclusionIso (f i) C)).symm

/-- **Fpqc Reflection of Isomorphisms in `QuasicoherentSheaf S`.** A morphism `φ : M ⟶ N` in
`QuasicoherentSheaf S` is an isomorphism whenever every pullback along an fpqc covering family is
an isomorphism. -/
theorem qcohPullback_reflects_fpqcIso {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, IsIso ((QuasicoherentSheaf.pullback (f i)).map φ)) : IsIso φ := by
  have : ((QuasicoherentSheaf.inclusionMod S).obj M).IsQuasicoherent := M.property
  have : ((QuasicoherentSheaf.inclusionMod S).obj N).IsQuasicoherent := N.property
  refine (isIso_iff_isIso_inclusionMod φ).mpr
    (Scheme.Modules.Hom.isIso_of_fpqc ((QuasicoherentSheaf.inclusionMod S).map φ) f hf fun i ↦ ?_)
  exact (isIso_pullback_map_iff (f i) φ).mp (h i)

/-- **Fpqc Conservativity of Isomorphisms in `QuasicoherentSheaf S`.** A morphism `φ : M ⟶ N` in
`QuasicoherentSheaf S` is an isomorphism if and only if every pullback along an fpqc covering family
is an isomorphism. -/
theorem qcohPullback_iff_fpqcIso {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    IsIso φ ↔ ∀ i, IsIso ((QuasicoherentSheaf.pullback (f i)).map φ) :=
  ⟨fun _ _ ↦ inferInstance, qcohPullback_reflects_fpqcIso φ f hf⟩

/-- **Isomorphism Reflection from Descent Data.** Along an fpqc covering family `f : ∀ i, X i ⟶ S`,
a morphism `φ : M ⟶ N` of quasi-coherent sheaves is an isomorphism whenever its induced morphism of
descent data `(Descent.qcohPseudofunctor.toDescentData f).map φ` is an isomorphism. -/
theorem qcohPullback_isIso_of_descentDataIso {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : IsIso ((Descent.qcohPseudofunctor.toDescentData f).map φ)) : IsIso φ := by
  let M' : Descent.qcohPseudofunctor.obj (.mk (op S)) := M
  let N' : Descent.qcohPseudofunctor.obj (.mk (op S)) := N
  let φ' : M' ⟶ N' := φ
  let hff := Descent.qcohPseudofunctor.fullyFaithfulToDescentData f hf
  have : IsIso ((Descent.qcohPseudofunctor.toDescentData f).map φ') := h
  exact hff.isIso_of_isIso_map φ'

/-- **Equivalence with Isomorphisms of Descent Data.** Along an fpqc covering family
`f : ∀ i, X i ⟶ S`, a morphism `φ : M ⟶ N` in `QuasicoherentSheaf S` is an isomorphism if and only
if its image under `Descent.qcohPseudofunctor.toDescentData f` is an isomorphism. -/
theorem qcohPullback_iff_descentDataIso {S : Scheme.{u}} {M N : QuasicoherentSheaf S}
    (φ : M ⟶ N) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    IsIso φ ↔ IsIso ((Descent.qcohPseudofunctor.toDescentData f).map φ) :=
  ⟨fun hφ ↦ by
      let M' : Descent.qcohPseudofunctor.obj (.mk (op S)) := M
      let N' : Descent.qcohPseudofunctor.obj (.mk (op S)) := N
      let φ' : M' ⟶ N' := φ
      have : IsIso φ' := hφ
      exact (Descent.qcohPseudofunctor.toDescentData f).map_isIso φ',
    qcohPullback_isIso_of_descentDataIso φ f hf⟩

end QcohFpqcConservativity

/-! ### 2. Finite Free Quasi-Coherent Sheaves, Pullbacks, and Canonical Descent Data -/

section FreeQuasicoherentDescent

/-- **Pullback Isomorphism for Finite Free Quasi-Coherent Sheaves.** For any scheme morphism
`f : X ⟶ Y` and finite index type `I`, the pullback of `QuasicoherentSheaf.free Y I` along `f` is
canonically isomorphic to `QuasicoherentSheaf.free X I`, lifting
`SheafOfModules.pullbackObjFreeIso`. -/
def freeQuasicoherentPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) [Finite I] :
    (QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free Y I) ≅
      QuasicoherentSheaf.free X I :=
  ObjectProperty.isoMk _
    (eqToIso (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free Y I)) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I)

/-- The forward underlying morphism of `freeQuasicoherentPullbackIso` is
`SheafOfModules.pullbackObjFreeIso` conjugated by `QuasicoherentSheaf.pullback_obj_obj`. -/
@[simp]
theorem freeQuasicoherentPullbackIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Type u) [Finite I] :
    (freeQuasicoherentPullbackIso f I).hom.hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free Y I)) ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom :=
  rfl

/-- The inverse underlying morphism of `freeQuasicoherentPullbackIso` is
`(SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).inv` followed by the transport. -/
@[simp]
theorem freeQuasicoherentPullbackIso_inv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Type u) [Finite I] :
    (freeQuasicoherentPullbackIso f I).inv.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).inv ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free Y I)).symm :=
  rfl

/-- The morphism `QuasicoherentSheaf.free X I ⟶ QuasicoherentSheaf.free X J` induced by a map of
finite index sets `u : I → J`, lifting `SheafOfModules.freeMap u`. -/
def freeQuasicoherentMap (X : Scheme.{u}) {I J : Type u} [Finite I] [Finite J] (u : I → J) :
    QuasicoherentSheaf.free X I ⟶ QuasicoherentSheaf.free X J :=
  ObjectProperty.homMk (SheafOfModules.freeMap (R := X.ringCatSheaf) u)

/-- The underlying module morphism of `freeQuasicoherentMap X u` is `SheafOfModules.freeMap u`. -/
@[simp]
theorem freeQuasicoherentMap_hom (X : Scheme.{u}) {I J : Type u} [Finite I] [Finite J]
    (u : I → J) :
    (freeQuasicoherentMap X u).hom = SheafOfModules.freeMap (R := X.ringCatSheaf) u :=
  rfl

/-- Naturality of `freeQuasicoherentPullbackIso` with respect to maps of finite index sets
`u : I → J`. -/
@[reassoc]
theorem freeQuasicoherent_pullback_map_freeMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {I J : Type u} [Finite I] [Finite J] (u : I → J) :
    (QuasicoherentSheaf.pullback f).map (freeQuasicoherentMap Y u) ≫
        (freeQuasicoherentPullbackIso f J).hom =
      (freeQuasicoherentPullbackIso f I).hom ≫ freeQuasicoherentMap X u := by
  apply ObjectProperty.hom_ext
  change ((QuasicoherentSheaf.pullback f).map (freeQuasicoherentMap Y u)).hom ≫
      (freeQuasicoherentPullbackIso f J).hom.hom =
    (freeQuasicoherentPullbackIso f I).hom.hom ≫ (freeQuasicoherentMap X u).hom
  rw [QuasicoherentSheaf.pullback_map_hom, freeQuasicoherentPullbackIso_hom,
    freeQuasicoherentPullbackIso_hom, freeQuasicoherentMap_hom, freeQuasicoherentMap_hom]
  exact eqToHom_conj_comm
    (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free Y I))
    (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free Y J))
    ((Scheme.Modules.pullback f).map (SheafOfModules.freeMap (R := Y.ringCatSheaf) u))
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J).hom
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom
    (SheafOfModules.freeMap (R := X.ringCatSheaf) u)
    (SheafOfModules.pullbackObjFreeIso_hom_naturality f.toRingCatSheafHom u)

private lemma pullbackComp_inv_comp_pullbackObjFreeIso_hom {X Y Z : Scheme.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Z) (I : Type u) :
    let F (W : Scheme.{u}) : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) I
    let e {W₁ W₂ : Scheme.{u}} (h : W₁ ⟶ W₂) :
        (Scheme.Modules.pullback h).obj (F W₂) ≅ F W₁ :=
      SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I
    (Scheme.Modules.pullbackComp g f).inv.app (F Z) ≫
      (Scheme.Modules.pullback g).map (e f).hom ≫ (e g).hom = (e (g ≫ f)).hom := by
  intro F e
  let hcol := isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback (g ≫ f)) _ _
    (SheafOfModules.isColimitFreeCofan (R := Z.ringCatSheaf) I)
  refine Cofan.IsColimit.hom_ext hcol _ _ fun k ↦ ?_
  let ιF (W : Scheme.{u}) : 𝟙_ W.Modules ⟶ F W := SheafOfModules.ιFree k
  change (Scheme.Modules.pullback (g ≫ f)).map (ιF Z) ≫
      (Scheme.Modules.pullbackComp g f).inv.app (F Z) ≫
      (Scheme.Modules.pullback g).map (e f).hom ≫ (e g).hom =
    (Scheme.Modules.pullback (g ≫ f)).map (ιF Z) ≫ (e (g ≫ f)).hom
  have hnat : (Scheme.Modules.pullback (g ≫ f)).map (ιF Z) ≫
      (Scheme.Modules.pullbackComp g f).inv.app (F Z) =
      (Scheme.Modules.pullbackComp g f).inv.app (𝟙_ Z.Modules) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (ιF Z)) :=
    (Scheme.Modules.pullbackComp g f).inv.naturality (ιF Z)
  have hι {W₁ W₂ : Scheme.{u}} (h : W₁ ⟶ W₂) :
      (Scheme.Modules.pullback h).map (ιF W₂) ≫ (e h).hom =
        (Scheme.Modules.pullbackObjUnitIso h).hom ≫ ιF W₁ := by
    rw [Scheme.Modules.pullbackObjUnitIso_hom]
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom h.toRingCatSheafHom k
  rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc]
  have h1 : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (ιF Z)) ≫
      (Scheme.Modules.pullback g).map (e f).hom =
      (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso f).hom ≫
        (Scheme.Modules.pullback g).map (ιF Y) := by
    rw [← (Scheme.Modules.pullback g).map_comp, hι f, (Scheme.Modules.pullback g).map_comp]
  rw [reassoc_of% h1, hι g, hι (g ≫ f)]
  exact (reassoc_of% (Scheme.Modules.pullbackObjUnitIso_comp g f)) (ιF X)

private lemma pullbackObjFreeIso_inv_comp_pullbackComp_hom {X Y Z : Scheme.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Z) (I : Type u) :
    let F (W : Scheme.{u}) : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) I
    let e {W₁ W₂ : Scheme.{u}} (h : W₁ ⟶ W₂) :
        (Scheme.Modules.pullback h).obj (F W₂) ≅ F W₁ :=
      SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I
    (e g).inv ≫ (Scheme.Modules.pullback g).map (e f).inv ≫
      (Scheme.Modules.pullbackComp g f).hom.app (F Z) = (e (g ≫ f)).inv := by
  intro F e
  have hfwd : (Scheme.Modules.pullbackComp g f).inv.app (F Z) ≫
      (Scheme.Modules.pullback g).map (e f).hom ≫ (e g).hom = (e (g ≫ f)).hom :=
    pullbackComp_inv_comp_pullbackObjFreeIso_hom g f I
  rw [← cancel_epi (e (g ≫ f)).hom, Iso.hom_inv_id, ← hfwd]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]

/-- **Canonical Free Descent Datum.** Given a family of morphisms `f : ∀ i, X i ⟶ S` and a finite
index type `I`, the explicit descent datum in `Descent.qcohPseudofunctor.DescentData f` whose
component over `X i` is `QuasicoherentSheaf.free (X i) I` and whose transition isomorphism over
`Y` along `f₁ : Y ⟶ X i₁` and `f₂ : Y ⟶ X i₂` lifts
`(SheafOfModules.pullbackObjFreeIso f₁.toRingCatSheafHom I).hom ≫
 (SheafOfModules.pullbackObjFreeIso f₂.toRingCatSheafHom I).inv`. -/
def freeQuasicoherentCanonDescentDatum (S : Scheme.{u}) {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (I : Type u) [Finite I] :
    Descent.qcohPseudofunctor.DescentData f where
  obj i := QuasicoherentSheaf.free (X i) I
  hom Y _ _ _ f₁ f₂ _ _ :=
    (ObjectProperty.isoMk (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
        (Y := QuasicoherentSheaf.free Y I)
        (SheafOfModules.pullbackObjFreeIso f₁.toRingCatSheafHom I)).hom ≫
      (ObjectProperty.isoMk (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
        (Y := QuasicoherentSheaf.free Y I)
        (SheafOfModules.pullbackObjFreeIso f₂.toRingCatSheafHom I)).inv
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    subst hgf₁ hgf₂
    apply ObjectProperty.hom_ext
    let F (W : Scheme.{u}) : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) I
    let e {W₁ W₂ : Scheme.{u}} (h : W₁ ⟶ W₂) :
        (Scheme.Modules.pullback h).obj (F W₂) ≅ F W₁ :=
      SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I
    have hcomp :
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Descent.qcohPseudofunctor)
          (M₁ := QuasicoherentSheaf.free (X i₁) I) (M₂ := QuasicoherentSheaf.free (X i₂) I)
          ((ObjectProperty.isoMk (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
              (Y := QuasicoherentSheaf.free Y I) (e f₁)).hom ≫
            (ObjectProperty.isoMk (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
              (Y := QuasicoherentSheaf.free Y I) (e f₂)).inv)
          g (g ≫ f₁) (g ≫ f₂) rfl rfl).hom =
        (Scheme.Modules.pullbackComp g f₁).inv.app (F (X i₁)) ≫
          (Scheme.Modules.pullback g).map ((e f₁).hom ≫ (e f₂).inv) ≫
          (Scheme.Modules.pullbackComp g f₂).hom.app (F (X i₂)) := by
      simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
      rfl
    have hfwd : (Scheme.Modules.pullbackComp g f₁).inv.app (F (X i₁)) ≫
        (Scheme.Modules.pullback g).map (e f₁).hom ≫ (e g).hom = (e (g ≫ f₁)).hom :=
      pullbackComp_inv_comp_pullbackObjFreeIso_hom g f₁ I
    have hinv : (e g).inv ≫ (Scheme.Modules.pullback g).map (e f₂).inv ≫
        (Scheme.Modules.pullbackComp g f₂).hom.app (F (X i₂)) = (e (g ≫ f₂)).inv :=
      pullbackObjFreeIso_inv_comp_pullbackComp_hom g f₂ I
    change (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Descent.qcohPseudofunctor)
        (M₁ := QuasicoherentSheaf.free (X i₁) I) (M₂ := QuasicoherentSheaf.free (X i₂) I)
        ((ObjectProperty.isoMk (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
            (Y := QuasicoherentSheaf.free Y I) (e f₁)).hom ≫
          (ObjectProperty.isoMk (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
            (Y := QuasicoherentSheaf.free Y I) (e f₂)).inv)
        g (g ≫ f₁) (g ≫ f₂) rfl rfl).hom = (e (g ≫ f₁)).hom ≫ (e (g ≫ f₂)).inv
    rw [hcomp, CategoryTheory.Functor.map_comp, ← hfwd, ← hinv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  hom_self Y _ _ g _ := by
    apply ObjectProperty.hom_ext
    exact (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).hom_inv_id
  hom_comp Y _ _ _ _ f₁ f₂ f₃ _ _ _ := by
    apply ObjectProperty.hom_ext
    exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      Iso.inv_hom_id_assoc (SheafOfModules.pullbackObjFreeIso f₂.toRingCatSheafHom I) _

/-- The object of `freeQuasicoherentCanonDescentDatum S f I` over index `i` is
`QuasicoherentSheaf.free (X i) I`. -/
@[simp]
theorem freeQuasicoherentCanonDescentDatum_obj (S : Scheme.{u}) {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (I : Type u) [Finite I] (i : ι) :
    (freeQuasicoherentCanonDescentDatum S f I).obj i = QuasicoherentSheaf.free (X i) I :=
  rfl

/-- The underlying module morphism of the transition isomorphism of
`freeQuasicoherentCanonDescentDatum S f I` along `f₁, f₂`. -/
@[simp]
theorem freeQuasicoherentCanonDescentDatum_hom (S : Scheme.{u}) {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (I : Type u) [Finite I]
    {Y : Scheme.{u}} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((freeQuasicoherentCanonDescentDatum S f I).hom q f₁ f₂ hf₁ hf₂).hom =
      (SheafOfModules.pullbackObjFreeIso f₁.toRingCatSheafHom I).hom ≫
        (SheafOfModules.pullbackObjFreeIso f₂.toRingCatSheafHom I).inv :=
  rfl

/-- **Canonical Descent-Datum Comparison for Finite Free Sheaves.** The descent datum of
`QuasicoherentSheaf.free S I` along any family `f : ∀ i, X i ⟶ S` is canonically isomorphic to the
explicit descent datum `freeQuasicoherentCanonDescentDatum S f I`, with underlying component
`SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I` at each index `i`. -/
@[nolint defsWithUnderscore]
def freeQuasicoherent_descentDatum_canon {S : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (I : Type u) [Finite I] :
    (Descent.qcohPseudofunctor.toDescentData f).obj (QuasicoherentSheaf.free S I) ≅
      freeQuasicoherentCanonDescentDatum S f I :=
  Pseudofunctor.DescentData.isoMk
    (fun i ↦ ObjectProperty.isoMk (SheafOfModules.isQuasicoherent (X i).ringCatSheaf)
      (SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I))
    fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      apply ObjectProperty.hom_ext
      let F (W : Scheme.{u}) : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) I
      let e {W₁ W₂ : Scheme.{u}} (h : W₁ ⟶ W₂) :
          (Scheme.Modules.pullback h).obj (F W₂) ≅ F W₁ :=
        SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I
      let c (j : ι) (g : Y ⟶ X j) (hg : g ≫ f j = q) :
          (Scheme.Modules.pullback q).obj (F S) ≅
            (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (f j)).obj (F S)) :=
        (Scheme.Modules.pullbackCongr hg).symm.app (F S) ≪≫
          (Scheme.Modules.pullbackComp g (f j)).symm.app (F S)
      have hleg (j : ι) (g : Y ⟶ X j) (hg : g ≫ f j = q) :
          (c j g hg).hom ≫ (Scheme.Modules.pullback g).map (e (f j)).hom ≫ (e g).hom =
            (e q).hom := by
        subst hg
        simp only [c, Iso.trans_hom, Scheme.Modules.pullbackCongr, eqToIso_refl]
        exact (Category.id_comp _).trans
          (pullbackComp_inv_comp_pullbackObjFreeIso_hom g (f j) I)
      have hc₁ : ((Descent.qcohPseudofunctor.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app (QuasicoherentSheaf.free S I)).hom =
          (c i₁ f₁ hf₁).inv := by
        rw [Descent.qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (f i₁) f₁ q hf₁]
        rfl
      have hc₂ : ((Descent.qcohPseudofunctor.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app (QuasicoherentSheaf.free S I)).hom =
          (c i₂ f₂ hf₂).hom := by
        rw [Descent.qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom (f i₂) f₂ q hf₂]
        rfl
      change (Scheme.Modules.pullback f₁).map (e (f i₁)).hom ≫ ((e f₁).hom ≫ (e f₂).inv) =
        (((Descent.qcohPseudofunctor.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app (QuasicoherentSheaf.free S I)).hom ≫
          ((Descent.qcohPseudofunctor.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app (QuasicoherentSheaf.free S I)).hom) ≫
          (Scheme.Modules.pullback f₂).map (e (f i₂)).hom
      rw [hc₁, hc₂]
      refine (cancel_mono (e f₂).hom).mp ((cancel_epi (c i₁ f₁ hf₁).hom).mp ?_)
      have hrhs : (c i₁ f₁ hf₁).hom ≫
          (((c i₁ f₁ hf₁).inv ≫ (c i₂ f₂ hf₂).hom) ≫
            (Scheme.Modules.pullback f₂).map (e (f i₂)).hom) ≫ (e f₂).hom =
          (c i₂ f₂ hf₂).hom ≫ (Scheme.Modules.pullback f₂).map (e (f i₂)).hom ≫ (e f₂).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (hleg i₁ f₁ hf₁).trans ((hleg i₂ f₂ hf₂).symm.trans hrhs.symm)

/-- The underlying morphism of `(freeQuasicoherent_descentDatum_canon f I).hom` at index `i` is
`(SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I).hom`. -/
@[simp]
theorem freeQuasicoherent_descentDatum_canon_hom {S : Scheme.{u}} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (I : Type u) [Finite I] (i : ι) :
    ((freeQuasicoherent_descentDatum_canon f I).hom.hom i).hom =
      (SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I).hom :=
  rfl

/-- The underlying morphism of `(freeQuasicoherent_descentDatum_canon f I).inv` at index `i` is
`(SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I).inv`. -/
@[simp]
theorem freeQuasicoherent_descentDatum_canon_inv {S : Scheme.{u}} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (I : Type u) [Finite I] (i : ι) :
    ((freeQuasicoherent_descentDatum_canon f I).inv.hom i).hom =
      (SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I).inv :=
  rfl

/-- Morphism of canonical free descent data induced by a map of finite index sets `u : I → J`. -/
def freeQuasicoherentCanonDescentDatumMap (S : Scheme.{u}) {ι : Type v} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) {I J : Type u} [Finite I] [Finite J] (u : I → J) :
    freeQuasicoherentCanonDescentDatum S f I ⟶ freeQuasicoherentCanonDescentDatum S f J where
  hom i := freeQuasicoherentMap (X i) u
  comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
    apply ObjectProperty.hom_ext
    let F (W : Scheme.{u}) (K : Type u) : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) K
    let e {W₁ W₂ : Scheme.{u}} (h : W₁ ⟶ W₂) (K : Type u) :
        (Scheme.Modules.pullback h).obj (F W₂ K) ≅ F W₁ K :=
      SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom K
    let uMap (W : Scheme.{u}) : F W I ⟶ F W J := SheafOfModules.freeMap (R := W.ringCatSheaf) u
    change (Scheme.Modules.pullback f₁).map (uMap (X i₁)) ≫ (e f₁ J).hom ≫ (e f₂ J).inv =
      ((e f₁ I).hom ≫ (e f₂ I).inv) ≫ (Scheme.Modules.pullback f₂).map (uMap (X i₂))
    have h₁ : (Scheme.Modules.pullback f₁).map (uMap (X i₁)) ≫ (e f₁ J).hom =
        (e f₁ I).hom ≫ uMap Y :=
      SheafOfModules.pullbackObjFreeIso_hom_naturality f₁.toRingCatSheafHom u
    have h₂ : (Scheme.Modules.pullback f₂).map (uMap (X i₂)) ≫ (e f₂ J).hom =
        (e f₂ I).hom ≫ uMap Y :=
      SheafOfModules.pullbackObjFreeIso_hom_naturality f₂.toRingCatSheafHom u
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]

/-- The component of `freeQuasicoherentCanonDescentDatumMap S f u` at index `i` is
`freeQuasicoherentMap (X i) u`. -/
@[simp]
theorem freeQuasicoherentCanonDescentDatumMap_hom (S : Scheme.{u}) {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {I J : Type u} [Finite I] [Finite J]
    (u : I → J) (i : ι) :
    (freeQuasicoherentCanonDescentDatumMap S f u).hom i = freeQuasicoherentMap (X i) u :=
  rfl

/-- **Naturality of the Canonical Free Descent Comparison.** The canonical isomorphism
`freeQuasicoherent_descentDatum_canon` commutes with the morphisms induced by any map `u : I → J`
between finite index sets. -/
theorem freeQuasicoherent_descentDatum_naturality {S : Scheme.{u}} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {I J : Type u} [Finite I] [Finite J]
    (u : I → J) :
    (Descent.qcohPseudofunctor.toDescentData f).map (freeQuasicoherentMap S u) ≫
        (freeQuasicoherent_descentDatum_canon f J).hom =
      (freeQuasicoherent_descentDatum_canon f I).hom ≫
        freeQuasicoherentCanonDescentDatumMap S f u := by
  refine Pseudofunctor.DescentData.hom_ext fun i ↦ ?_
  apply ObjectProperty.hom_ext
  change (Scheme.Modules.pullback (f i)).map (SheafOfModules.freeMap (R := S.ringCatSheaf) u) ≫
      (SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom J).hom =
    (SheafOfModules.pullbackObjFreeIso (f i).toRingCatSheafHom I).hom ≫
      SheafOfModules.freeMap (R := (X i).ringCatSheaf) u
  exact SheafOfModules.pullbackObjFreeIso_hom_naturality (f i).toRingCatSheafHom u

end FreeQuasicoherentDescent

/-! ### 3. Degreewise Fpqc Conservativity for `GradedQuasicoherentAlgebra` -/

section GradedAlgebraFpqcConservativity

private lemma pullbackDegreeIso_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : GradedQuasicoherentAlgebra Y} (φ : A ⟶ B) (n : ℕ) :
    (GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback f).map φ) ≫
        (GradedQuasicoherentAlgebra.pullbackDegreeIso f n).hom.app B =
      (GradedQuasicoherentAlgebra.pullbackDegreeIso f n).hom.app A ≫
        (QuasicoherentSheaf.pullback f).map
          ((GradedQuasicoherentAlgebra.degree n).map φ) :=
  (GradedQuasicoherentAlgebra.pullbackDegreeIso f n).hom.naturality φ

private lemma isIso_degree_pullback_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : GradedQuasicoherentAlgebra Y} (φ : A ⟶ B) (n : ℕ) :
    IsIso ((GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback f).map φ)) ↔
      IsIso ((QuasicoherentSheaf.pullback f).map
        ((GradedQuasicoherentAlgebra.degree n).map φ)) :=
  isIso_iff_of_iso_comm ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app A)
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app B)
    (pullbackDegreeIso_naturality f φ n)

private lemma mono_degree_pullback_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : GradedQuasicoherentAlgebra Y} (φ : A ⟶ B) (n : ℕ) :
    Mono ((GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback f).map φ)) ↔
      Mono ((QuasicoherentSheaf.pullback f).map
        ((GradedQuasicoherentAlgebra.degree n).map φ)) :=
  mono_iff_of_iso_comm ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app A)
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app B)
    (pullbackDegreeIso_naturality f φ n)

private lemma epi_degree_pullback_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : GradedQuasicoherentAlgebra Y} (φ : A ⟶ B) (n : ℕ) :
    Epi ((GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback f).map φ)) ↔
      Epi ((QuasicoherentSheaf.pullback f).map
        ((GradedQuasicoherentAlgebra.degree n).map φ)) :=
  epi_iff_of_iso_comm ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app A)
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app B)
    (pullbackDegreeIso_naturality f φ n)

/-- **Fpqc Separation for Graded Quasi-Coherent Algebra Morphisms.** Two morphisms `φ, ψ : A ⟶ B`
in `GradedQuasicoherentAlgebra S` agree whenever their pullbacks along every member of an fpqc
covering family agree in every degree `n : ℕ`. -/
theorem gradedAlgebra_pullbackDegree_hom_ext_of_fpqc {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ ψ : A ⟶ B)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i n, (GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback (f i)).map φ) =
      (GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback (f i)).map ψ)) : φ = ψ := by
  refine GradedQuasicoherentAlgebra.hom_ext φ ψ fun n ↦ ?_
  have hdeg : (GradedQuasicoherentAlgebra.degree n).map φ =
      (GradedQuasicoherentAlgebra.degree n).map ψ := by
    refine qcohPullback_hom_ext_of_fpqc _ _ f hf fun i ↦ ?_
    rw [← cancel_epi ((GradedQuasicoherentAlgebra.pullbackDegreeIso (f i) n).hom.app A),
      ← pullbackDegreeIso_naturality (f i) φ n, ← pullbackDegreeIso_naturality (f i) ψ n, h i n]
  have hhom : ((GradedQuasicoherentAlgebra.degree n).map φ).hom =
      ((GradedQuasicoherentAlgebra.degree n).map ψ).hom :=
    congrArg (QuasicoherentSheaf.inclusionMod S).map hdeg
  rw [GradedQuasicoherentAlgebra.degree_map_hom, GradedQuasicoherentAlgebra.degree_map_hom] at hhom
  exact eq_of_eqToHom_conj (GradedQuasicoherentAlgebra.degree_obj_obj A n)
    (GradedQuasicoherentAlgebra.degree_obj_obj B n) hhom

/-- **Degreewise Isomorphism Criterion for `GradedQuasicoherentAlgebra`.** A morphism `φ : A ⟶ B`
of nonnegatively graded quasi-coherent algebras is an isomorphism whenever its degree-`n` component
`(GradedQuasicoherentAlgebra.degree n).map φ` is an isomorphism in `QuasicoherentSheaf S` for every
`n : ℕ`. -/
theorem gradedAlgebra_isIso_of_degree_isIso {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ : A ⟶ B)
    (h : ∀ n, IsIso ((GradedQuasicoherentAlgebra.degree n).map φ)) : IsIso φ := by
  let φn (n : ℕ) : A.obj.X n ⟶ B.obj.X n := φ.hom.hom.hom n
  have hmod : ∀ n, IsIso (φn n) := fun n ↦ by
    have h₁ : IsIso (((GradedQuasicoherentAlgebra.degree n).map φ).hom) :=
      (isIso_iff_isIso_inclusionMod ((GradedQuasicoherentAlgebra.degree n).map φ)).mp (h n)
    rw [GradedQuasicoherentAlgebra.degree_map_hom] at h₁
    exact isIso_of_eqToHom_conj (GradedQuasicoherentAlgebra.degree_obj_obj A n)
      (GradedQuasicoherentAlgebra.degree_obj_obj B n) h₁
  have hone : (A.obj.toMon.one : 𝟙_ S.Modules ⟶ A.obj.X 0) ≫ φn 0 = B.obj.toMon.one :=
    Mon.one_map φ.hom.hom
  have hmul (i j : ℕ) : (φn i ⊗ₘ φn j) ≫ (B.obj.toMon.mul i j : B.obj.X i ⊗ B.obj.X j ⟶
      B.obj.X (i + j)) = A.obj.toMon.mul i j ≫ φn (i + j) :=
    Mon.map_mul φ.hom.hom i j
  let e (n : ℕ) : A.obj.X n ≅ B.obj.X n := @asIso _ _ _ _ (φn n) (hmod n)
  let ψ : B ⟶ A := GradedQuasicoherentAlgebra.homMk (fun n ↦ (e n).inv)
    (((Iso.comp_inv_eq (e 0)).mpr hone.symm))
    (fun i j ↦ by
      let mA : A.obj.X i ⊗ A.obj.X j ⟶ A.obj.X (i + j) := A.obj.toMon.mul i j
      let mB : B.obj.X i ⊗ B.obj.X j ⟶ B.obj.X (i + j) := B.obj.toMon.mul i j
      change ((e i).inv ⊗ₘ (e j).inv) ≫ mA = mB ≫ (e (i + j)).inv
      rw [Iso.eq_comp_inv (e (i + j)), ← cancel_epi ((e i).hom ⊗ₘ (e j).hom),
        ← Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id,
        id_tensorHom_id, Category.id_comp]
      exact (hmul i j).symm)
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · refine GradedQuasicoherentAlgebra.hom_ext _ _ fun n ↦ ?_
    change (e n).hom ≫ ψ.hom.hom.hom n = 𝟙 (A.obj.X n)
    rw [GradedQuasicoherentAlgebra.homMk_hom_hom_hom]
    exact (e n).hom_inv_id
  · refine GradedQuasicoherentAlgebra.hom_ext _ _ fun n ↦ ?_
    change ψ.hom.hom.hom n ≫ (e n).hom = 𝟙 (B.obj.X n)
    rw [GradedQuasicoherentAlgebra.homMk_hom_hom_hom]
    exact (e n).inv_hom_id

/-- **Degreewise Fpqc Conservativity of Isomorphisms for `GradedQuasicoherentAlgebra`.** A morphism
`φ : A ⟶ B` in `GradedQuasicoherentAlgebra S` is an isomorphism (and every degree-`n` component
`(degree n).map φ` is an isomorphism) if and only if for every leg `f i` of an fpqc covering family
and every degree `n : ℕ`, the degree-`n` component of
`(GradedQuasicoherentAlgebra.pullback (f i)).map φ` is an isomorphism. -/
theorem gradedAlgebra_fpqcIso_degreewise {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ : A ⟶ B)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    IsIso φ ↔ ∀ i n, IsIso ((GradedQuasicoherentAlgebra.degree n).map
      ((GradedQuasicoherentAlgebra.pullback (f i)).map φ)) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  refine gradedAlgebra_isIso_of_degree_isIso φ fun n ↦ ?_
  refine qcohPullback_reflects_fpqcIso ((GradedQuasicoherentAlgebra.degree n).map φ) f hf fun i ↦ ?_
  exact (isIso_degree_pullback_iff (f i) φ n).mp (h i n)

/-- **Degreewise Fpqc Conservativity of Isomorphisms via `QuasicoherentSheaf.pullback`.**
Equivalent form of `gradedAlgebra_fpqcIso_degreewise` checking isomorphism on
`(QuasicoherentSheaf.pullback (f i)).map ((GradedQuasicoherentAlgebra.degree n).map φ)`. -/
theorem gradedAlgebra_fpqcIso_qcohPullback_degreewise {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ : A ⟶ B)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    IsIso φ ↔ ∀ i n, IsIso ((QuasicoherentSheaf.pullback (f i)).map
      ((GradedQuasicoherentAlgebra.degree n).map φ)) := by
  rw [gradedAlgebra_fpqcIso_degreewise φ f hf]
  exact forall₂_congr fun i n ↦ isIso_degree_pullback_iff (f i) φ n

/-- **Degreewise Fpqc Reflection of Monomorphisms for `GradedQuasicoherentAlgebra`.** A morphism
`φ : A ⟶ B` is a monomorphism in every degree `n` whenever its pullback along every leg of an fpqc
covering family is a monomorphism in every degree (with no flatness assumption). -/
theorem gradedAlgebra_reflects_fpqcMono_degreewise {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ : A ⟶ B)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i n, Mono ((GradedQuasicoherentAlgebra.degree n).map
      ((GradedQuasicoherentAlgebra.pullback (f i)).map φ))) :
    ∀ n, Mono ((GradedQuasicoherentAlgebra.degree n).map φ) := fun n ↦
  qcohPullback_reflects_fpqcMono _ f hf fun i ↦ (mono_degree_pullback_iff (f i) φ n).mp (h i n)

/-- **Degreewise Fpqc Conservativity of Monomorphisms for `GradedQuasicoherentAlgebra`.** Along an
fpqc covering family with flat legs, a morphism `φ : A ⟶ B` is a monomorphism in every degree if
and only if its pullback along every leg is a monomorphism in every degree. -/
theorem gradedAlgebra_fpqcMono_degreewise {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ : A ⟶ B)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    (∀ n, Mono ((GradedQuasicoherentAlgebra.degree n).map φ)) ↔
      ∀ i n, Mono ((GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback (f i)).map φ)) := by
  constructor
  · intro h i n
    exact (mono_degree_pullback_iff (f i) φ n).mpr
      ((qcohPullback_iff_fpqcMono _ f hf).mp (h n) i)
  · exact gradedAlgebra_reflects_fpqcMono_degreewise φ f hf

/-- **Degreewise Fpqc Conservativity of Epimorphisms for `GradedQuasicoherentAlgebra`.** A morphism
`φ : A ⟶ B` is an epimorphism in every degree if and only if its pullback along every leg of an
fpqc covering family is an epimorphism in every degree (with no flatness assumption). -/
theorem gradedAlgebra_fpqcEpi_degreewise {S : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra S} (φ : A ⟶ B)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    (∀ n, Epi ((GradedQuasicoherentAlgebra.degree n).map φ)) ↔
      ∀ i n, Epi ((GradedQuasicoherentAlgebra.degree n).map
        ((GradedQuasicoherentAlgebra.pullback (f i)).map φ)) := by
  constructor
  · intro h i n
    exact (epi_degree_pullback_iff (f i) φ n).mpr
      ((qcohPullback_iff_fpqcEpi _ f hf).mp (h n) i)
  · intro h n
    exact (qcohPullback_iff_fpqcEpi _ f hf).mpr fun i ↦
      (epi_degree_pullback_iff (f i) φ n).mp (h i n)

/-- The degree-`n` short complex in `QuasicoherentSheaf S` associated to composable morphisms
`α : A₁ ⟶ A₂` and `β : A₂ ⟶ A₃` of graded quasi-coherent algebras whose composition vanishes in
every degree. -/
def gradedAlgebraDegreeShortComplex {S : Scheme.{u}}
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra S} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0) (n : ℕ) :
    ShortComplex (QuasicoherentSheaf S) :=
  ShortComplex.mk ((GradedQuasicoherentAlgebra.degree n).map α)
    ((GradedQuasicoherentAlgebra.degree n).map β) (hcomp n)

/-- Pullback of a degreewise-zero composable pair in `GradedQuasicoherentAlgebra S` remains
degreewise zero after `GradedQuasicoherentAlgebra.pullback f`. -/
theorem gradedAlgebra_pullback_degree_comp_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra Y} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0) (n : ℕ) :
    (GradedQuasicoherentAlgebra.degree n).map ((GradedQuasicoherentAlgebra.pullback f).map α) ≫
      (GradedQuasicoherentAlgebra.degree n).map ((GradedQuasicoherentAlgebra.pullback f).map β) =
    0 := by
  rw [← cancel_mono ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).hom.app A₃),
    Category.assoc, pullbackDegreeIso_naturality f β n,
    ← Category.assoc, pullbackDegreeIso_naturality f α n, Category.assoc,
    ← (QuasicoherentSheaf.pullback f).map_comp, hcomp n, CategoryTheory.Functor.map_zero,
    Limits.comp_zero, Limits.zero_comp]

private def gradedAlgebraPullbackDegreeShortComplexIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra Y} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0) (n : ℕ) :
    gradedAlgebraDegreeShortComplex ((GradedQuasicoherentAlgebra.pullback f).map α)
        ((GradedQuasicoherentAlgebra.pullback f).map β)
        (gradedAlgebra_pullback_degree_comp_zero f α β hcomp) n ≅
      (gradedAlgebraDegreeShortComplex α β hcomp n).map (QuasicoherentSheaf.pullback f) :=
  ShortComplex.isoMk
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app A₁)
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app A₂)
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso f n).app A₃)
    (pullbackDegreeIso_naturality f α n).symm
    (pullbackDegreeIso_naturality f β n).symm

/-- **Degreewise Fpqc Exactness Reflection for `GradedQuasicoherentAlgebra`.** Given composable
morphisms `α : A₁ ⟶ A₂` and `β : A₂ ⟶ A₃` of graded quasi-coherent algebras whose composition
vanishes in every degree, if for every leg `f i` of an fpqc covering family and every degree `n` the
pulled-back degree-`n` short complex is exact, then the degree-`n` short complex on `S` is exact for
every `n : ℕ` (with no flatness assumption). -/
theorem gradedAlgebra_fpqcExact_degreewise {S : Scheme.{u}}
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra S} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i n, (gradedAlgebraDegreeShortComplex
      ((GradedQuasicoherentAlgebra.pullback (f i)).map α)
      ((GradedQuasicoherentAlgebra.pullback (f i)).map β)
      (gradedAlgebra_pullback_degree_comp_zero (f i) α β hcomp) n).Exact) :
    ∀ n, (gradedAlgebraDegreeShortComplex α β hcomp n).Exact := fun n ↦
  qcohPullback_reflects_fpqcExact _ f hf fun i ↦
    (ShortComplex.exact_iff_of_iso
      (gradedAlgebraPullbackDegreeShortComplexIso (f i) α β hcomp n)).mp (h i n)

/-- **Degreewise Fpqc Conservativity of Exactness for `GradedQuasicoherentAlgebra`.** Along an fpqc
covering family with flat legs, a degreewise-zero composable pair `A₁ ⟶ A₂ ⟶ A₃` is exact in every
degree if and only if its pullback along every leg is exact in every degree. -/
theorem gradedAlgebra_fpqcExact_iff_degreewise {S : Scheme.{u}}
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra S} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    (∀ n, (gradedAlgebraDegreeShortComplex α β hcomp n).Exact) ↔
      ∀ i n, (gradedAlgebraDegreeShortComplex
        ((GradedQuasicoherentAlgebra.pullback (f i)).map α)
        ((GradedQuasicoherentAlgebra.pullback (f i)).map β)
        (gradedAlgebra_pullback_degree_comp_zero (f i) α β hcomp) n).Exact := by
  constructor
  · intro h i n
    exact (ShortComplex.exact_iff_of_iso
      (gradedAlgebraPullbackDegreeShortComplexIso (f i) α β hcomp n)).mpr
        ((qcohPullback_exact_iff_of_fpqc _ f hf).mp (h n) i)
  · exact gradedAlgebra_fpqcExact_degreewise α β hcomp f hf

/-- **Degreewise Fpqc Short-Exactness Reflection for `GradedQuasicoherentAlgebra`.** If every
pulled-back degree-`n` short complex along an fpqc covering family is short exact, then the
degree-`n` short complex on `S` is short exact for every `n : ℕ` (with no flatness assumption). -/
theorem gradedAlgebra_fpqcShortExact_degreewise {S : Scheme.{u}}
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra S} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i n, (gradedAlgebraDegreeShortComplex
      ((GradedQuasicoherentAlgebra.pullback (f i)).map α)
      ((GradedQuasicoherentAlgebra.pullback (f i)).map β)
      (gradedAlgebra_pullback_degree_comp_zero (f i) α β hcomp) n).ShortExact) :
    ∀ n, (gradedAlgebraDegreeShortComplex α β hcomp n).ShortExact := fun n ↦
  qcohPullback_reflects_fpqcShortExact _ f hf fun i ↦
    (ShortComplex.shortExact_iff_of_iso
      (gradedAlgebraPullbackDegreeShortComplexIso (f i) α β hcomp n)).mp (h i n)

/-- **Degreewise Fpqc Conservativity of Short Exactness for `GradedQuasicoherentAlgebra`.** Along
an fpqc covering family with flat legs, a degreewise-zero composable pair `A₁ ⟶ A₂ ⟶ A₃` is short
exact in every degree if and only if its pullback along every leg is short exact in every degree. -/
theorem gradedAlgebra_fpqcShortExact_iff_degreewise {S : Scheme.{u}}
    {A₁ A₂ A₃ : GradedQuasicoherentAlgebra S} (α : A₁ ⟶ A₂) (β : A₂ ⟶ A₃)
    (hcomp : ∀ n, (GradedQuasicoherentAlgebra.degree n).map α ≫
      (GradedQuasicoherentAlgebra.degree n).map β = 0)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    (∀ n, (gradedAlgebraDegreeShortComplex α β hcomp n).ShortExact) ↔
      ∀ i n, (gradedAlgebraDegreeShortComplex
        ((GradedQuasicoherentAlgebra.pullback (f i)).map α)
        ((GradedQuasicoherentAlgebra.pullback (f i)).map β)
        (gradedAlgebra_pullback_degree_comp_zero (f i) α β hcomp) n).ShortExact := by
  constructor
  · intro h i n
    exact (ShortComplex.shortExact_iff_of_iso
      (gradedAlgebraPullbackDegreeShortComplexIso (f i) α β hcomp n)).mpr
        ((qcohPullback_shortExact_iff_of_fpqc _ f hf).mp (h n) i)
  · exact gradedAlgebra_fpqcShortExact_degreewise α β hcomp f hf

end GradedAlgebraFpqcConservativity

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma not_isZero_free_of_nonempty {S : Scheme.{u}} [Nonempty S]
    {I : Type u} [Finite I] [Nonempty I] :
    ¬ Limits.IsZero (QuasicoherentSheaf.free S I) := by
  intro hF
  have hFobj : Limits.IsZero ((QuasicoherentSheaf.inclusionMod S).obj
      (QuasicoherentSheaf.free S I)) :=
    (isZero_iff_isZero_inclusionMod _).mp hF
  have hid0 : 𝟙 (SheafOfModules.free (R := S.ringCatSheaf) I) = 0 :=
    (Limits.IsZero.iff_id_eq_zero _).mp hFobj
  let O := SheafOfModules.unit S.ringCatSheaf
  let π : SheafOfModules.free (R := S.ringCatSheaf) I ⟶ O :=
    (O.freeHomEquiv (I := I)).symm (fun _ ↦ O.unitHomEquiv (𝟙 O))
  let i₀ : I := Classical.arbitrary I
  have hret : SheafOfModules.ιFree (R := S.ringCatSheaf) i₀ ≫ π = 𝟙 O := by
    rw [← O.unitHomEquiv_symm_freeHomEquiv_apply π i₀]
    change O.unitHomEquiv.symm (O.freeHomEquiv ((O.freeHomEquiv).symm _) i₀) = 𝟙 O
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hO0 : 𝟙 O = 0 := by
    calc 𝟙 O = SheafOfModules.ιFree (R := S.ringCatSheaf) i₀ ≫
          𝟙 (SheafOfModules.free (R := S.ringCatSheaf) I) ≫ π := by
            rw [Category.id_comp, hret]
      _ = SheafOfModules.ιFree (R := S.ringCatSheaf) i₀ ≫ 0 ≫ π := by rw [hid0]
      _ = 0 := by simp
  have h10 := congr($(hO0).val.app (op ⊤) (1 : Γ(S, ⊤)))
  have : Nonempty (⊤ : S.Opens) := ⟨⟨Classical.arbitrary S, trivial⟩⟩
  have hzero : (0 : O ⟶ O).val = 0 := rfl
  simp only [SheafOfModules.id_val, hzero, PresheafOfModules.zero_app] at h10
  exact one_ne_zero (α := Γ(S, ⊤)) h10

/-- **Non-Vacuity Witness for the Fpqc Prestack Bridge.** On `S = Spec ℤ` with a nontrivial
two-leg flat fpqc cover `f : ∀ b : Bool, X b ⟶ S`, the rank-two free quasi-coherent sheaf
`F = QuasicoherentSheaf.free S (Fin 2)` and its graded symmetric algebra `A = Sym F` are
simultaneously nontrivial (nonzero `F` and nonzero degree-one component `(degree 1).obj A`), with
canonical descent isomorphism `freeQuasicoherent_descentDatum_canon f (Fin 2)` and degreewise fpqc
isomorphism conservation on `𝟙 A`. -/
theorem qcohPullback_fpqc_free_and_graded_witness :
    ∃ (S : Scheme.{0}) (X : Bool → Scheme.{0}) (f : ∀ b, X b ⟶ S)
      (A : GradedQuasicoherentAlgebra S),
      Sieve.ofArrows X f ∈ Scheme.fpqcTopology S ∧
        (∀ b, Flat (f b)) ∧
        ¬ Limits.IsZero (QuasicoherentSheaf.free S (Fin 2)) ∧
        Nonempty ((Descent.qcohPseudofunctor.toDescentData f).obj
          (QuasicoherentSheaf.free S (Fin 2)) ≅
          freeQuasicoherentCanonDescentDatum S f (Fin 2)) ∧
        ¬ Limits.IsZero ((GradedQuasicoherentAlgebra.degree 1).obj A) ∧
        (∀ b n, IsIso ((GradedQuasicoherentAlgebra.degree n).map
          ((GradedQuasicoherentAlgebra.pullback (f b)).map (𝟙 A)))) := by
  let S : Scheme.{0} := Spec (.of ℤ)
  have hS_ne : Nonempty S := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal ℤ
    exact ⟨⟨m, hm.isPrime⟩⟩
  let X : Bool → Scheme.{0} := fun _ ↦ S
  let f : ∀ b, X b ⟶ S := fun _ ↦ 𝟙 S
  have hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S := by
    have htop : Sieve.ofArrows X f = ⊤ :=
      top_unique fun Y g _ ↦ ⟨S, g, 𝟙 S, ⟨false⟩, Category.comp_id g⟩
    rw [htop]
    exact Scheme.fpqcTopology.top_mem S
  let F : QuasicoherentSheaf S := QuasicoherentSheaf.free S (Fin 2)
  let A : GradedQuasicoherentAlgebra S := (gradedSymmetricAlgebra S).obj F
  have hF_ne : ¬ Limits.IsZero F := not_isZero_free_of_nonempty
  have hA1_ne : ¬ Limits.IsZero ((GradedQuasicoherentAlgebra.degree 1).obj A) := fun h0 ↦
    hF_ne (Limits.IsZero.of_iso h0 ((gradedSymmetricAlgebraDegreeOneIso S).app F).symm)
  refine ⟨S, X, f, A, hf, fun _ ↦ inferInstance, hF_ne,
    ⟨freeQuasicoherent_descentDatum_canon f (Fin 2)⟩, hA1_ne, ?_⟩
  exact (gradedAlgebra_fpqcIso_degreewise (𝟙 A) f hf).mp inferInstance

end NonVacuityWitness

end

end AlgebraicGeometry.GradedQcohProjInterop
