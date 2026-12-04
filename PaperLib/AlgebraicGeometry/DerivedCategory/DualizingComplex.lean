module

public import PaperLib.AlgebraicGeometry.DerivedCategory.CoherentSubcategory
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
public import TauCeti.Algebra.Category.FGModuleCat.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-!
# Ring Dualizing Complexes and Scheme Grothendieck Duality Equivalences

This module develops finite injective dimension in `DerivedCategory C` and ring dualizing complexes
over commutative rings (with positive and negative witnesses on `k[0]`, `ℤ[0]`, `0`, and
`(R ⊞ R)[0]`), scheme-level Grothendieck duality equivalences `DualizingEquiv` on `Dᵇ_coh(X)` over
locally Noetherian schemes (including self-duality/biduality, finite injective dimension, and
compatibility with derived internal Hom `Rℋom_{𝒪_X}(-, ω)`), together with ring-level Grothendieck
duality equivalences `RingDualizingEquiv` on `Dᵇ_fg(R)` over commutative Noetherian rings (including
`R`-linearity, biduality, `RHom_R(-, ω)` compatibility, and the theorem that the dualizing object
satisfies `IsRingDualizingComplex`).

## Main declarations

* **Section 1 — Finite injective dimension and ring dualizing complexes**
  (`PaperLib.DerivedCategory`):
  `PaperLib.DerivedCategory.HasFiniteInjectiveDimension`,
  `PaperLib.DerivedCategory.HasFiniteInjectiveDimension.of_iso`,
  `PaperLib.DerivedCategory.hasFiniteInjectiveDimension_shift_iff`,
  `PaperLib.DerivedCategory.hasFiniteInjectiveDimension_single_of_injective`,
  `PaperLib.DerivedCategory.hasFiniteInjectiveDimension_of_distTriang_ext₃`,
  `PaperLib.DerivedCategory.exists_iso_Q_mapHomologicalComplex_of_injective_resolutions`,
  `PaperLib.DerivedCategory.IsRingDualizingComplex`,
  `PaperLib.DerivedCategory.isRingDualizingComplex_iff_of_iso`,
  `PaperLib.DerivedCategory.isRingDualizingComplex_shift_iff`,
  `PaperLib.DerivedCategory.not_isZero_of_isRingDualizingComplex`,
  `PaperLib.DerivedCategory.isRingDualizingComplex_field`,
  `PaperLib.DerivedCategory.isRingDualizingComplex_int`,
  `PaperLib.DerivedCategory.not_isRingDualizingComplex_zero`,
  `PaperLib.DerivedCategory.not_isRingDualizingComplex_biprod_self`.
* **Section 2 — Grothendieck duality equivalences on schemes**
  (`PaperLib.AlgebraicGeometry.Scheme.Modules`):
  `PaperLib.AlgebraicGeometry.Scheme.Modules.derivedSingleObj`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.derivedStructureSheafObj`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.derivedIhomObj`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.dualObj`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.dualMap`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.dualRetract`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.isIso_iff_dual`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.dualObjShiftIso`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.bidualIso`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.dualUnitIso`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.homDualEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.homShiftDualizingEquiv`.
* **Section 3 — Ring-level `Dᵇ_fg(R)` and Grothendieck duality equivalences**
  (`PaperLib.DerivedCategory`):
  `PaperLib.DerivedCategory.derivedFiniteBounded`,
  `PaperLib.DerivedCategory.derivedModuleObj`,
  `PaperLib.DerivedCategory.derivedRingObj`,
  `PaperLib.DerivedCategory.moduleHomFunctor`,
  `PaperLib.DerivedCategory.derivedRHomObj`,
  `PaperLib.DerivedCategory.RingDualizingEquiv`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.dualObj`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.dualMap`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.dualMap_smul`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.dualRetract`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.isIso_iff_dual`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.dualObjShiftIso`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.bidualIso`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.dualUnitIso`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.homDualEquiv`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.homShiftDualizingEquiv`,
  `PaperLib.DerivedCategory.RingDualizingEquiv.isRingDualizingComplex`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.Pretriangulated Opposite ZeroObject
open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory.Pretriangulated.Opposite

universe w w' v v' u u'

/-! ### Section 1: Finite Injective Dimension and Ring Dualizing Complexes -/

namespace PaperLib.DerivedCategory
section FiniteInjectiveDimension
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object `K` of `DerivedCategory C` has *finite injective dimension* if `K` is isomorphic in
`DerivedCategory C` to `Q.obj I` for a strictly bounded cochain complex `I` of injectives in `C`. -/
@[expose] def HasFiniteInjectiveDimension (K : DerivedCategory C) : Prop :=
  ∃ (I : CochainComplex C ℤ) (a b : ℤ),
    (∀ n : ℤ, Injective (I.X n)) ∧ (∀ n : ℤ, n < a → IsZero (I.X n)) ∧
      (∀ n : ℤ, b < n → IsZero (I.X n)) ∧ Nonempty (K ≅ DerivedCategory.Q.obj I)

/-- Characterization of `PaperLib.DerivedCategory.HasFiniteInjectiveDimension`. -/
@[grind =] lemma hasFiniteInjectiveDimension_iff (K : DerivedCategory C) :
    HasFiniteInjectiveDimension K ↔
      ∃ (I : CochainComplex C ℤ) (a b : ℤ),
        (∀ n : ℤ, Injective (I.X n)) ∧ (∀ n : ℤ, n < a → IsZero (I.X n)) ∧
          (∀ n : ℤ, b < n → IsZero (I.X n)) ∧ Nonempty (K ≅ DerivedCategory.Q.obj I) := Iff.rfl

/-- `HasFiniteInjectiveDimension` is invariant under isomorphisms in `DerivedCategory C`. -/
theorem HasFiniteInjectiveDimension.of_iso {K L : DerivedCategory C} (e : K ≅ L)
    (hK : HasFiniteInjectiveDimension K) : HasFiniteInjectiveDimension L :=
  let ⟨I, a, b, hInj, ha, hb, ⟨eI⟩⟩ := hK; ⟨I, a, b, hInj, ha, hb, ⟨e.symm ≪≫ eI⟩⟩

/-- Isomorphic objects in `DerivedCategory C` have the same `HasFiniteInjectiveDimension` status. -/
theorem hasFiniteInjectiveDimension_iff_of_iso {K L : DerivedCategory C} (e : K ≅ L) :
    HasFiniteInjectiveDimension K ↔ HasFiniteInjectiveDimension L :=
  ⟨HasFiniteInjectiveDimension.of_iso e, HasFiniteInjectiveDimension.of_iso e.symm⟩

/-- Any zero object in `DerivedCategory C` has finite injective dimension. -/
theorem hasFiniteInjectiveDimension_zero {Z : DerivedCategory C} (hZ : IsZero Z) :
    HasFiniteInjectiveDimension Z :=
  ⟨0, 0, 0,
    fun n ↦ ((HomologicalComplex.eval C (.up ℤ) n).map_isZero (isZero_zero _)).injective,
    fun n _ ↦ (HomologicalComplex.eval C (.up ℤ) n).map_isZero (isZero_zero _),
    fun n _ ↦ (HomologicalComplex.eval C (.up ℤ) n).map_isZero (isZero_zero _),
    ⟨hZ.iso (DerivedCategory.Q.map_isZero (isZero_zero _))⟩⟩

/-- `HasFiniteInjectiveDimension` is preserved under cohomological shifts `K⟦m⟧`. -/
theorem HasFiniteInjectiveDimension.shift {K : DerivedCategory C}
    (hK : HasFiniteInjectiveDimension K) (m : ℤ) : HasFiniteInjectiveDimension (K⟦m⟧) := by
  obtain ⟨I, a, b, hInj, ha, hb, ⟨eI⟩⟩ := hK
  exact ⟨I⟦m⟧, a - m, b - m, fun n ↦ hInj (n + m),
    fun n _ ↦ ha (n + m) (by lia), fun n _ ↦ hb (n + m) (by lia),
    ⟨(shiftFunctor _ m).mapIso eI ≪≫ (DerivedCategory.Q.commShiftIso m).symm.app I⟩⟩

/-- Shift invariance of `PaperLib.DerivedCategory.HasFiniteInjectiveDimension`. -/
@[simp, grind =] theorem hasFiniteInjectiveDimension_shift_iff (K : DerivedCategory C) (m : ℤ) :
    HasFiniteInjectiveDimension (K⟦m⟧) ↔ HasFiniteInjectiveDimension K :=
  ⟨fun h ↦ (h.shift (-m)).of_iso ((shiftEquiv (DerivedCategory C) m).unitIso.symm.app K),
    fun h ↦ h.shift m⟩

/-- A single-degree object `(singleFunctor C m).obj M` with `[Injective M]` has finite injective
dimension. -/
theorem hasFiniteInjectiveDimension_single_of_injective (M : C) [Injective M] (m : ℤ) :
    HasFiniteInjectiveDimension ((DerivedCategory.singleFunctor C m).obj M) := by
  refine ⟨(CochainComplex.singleFunctor C m).obj M, m, m, fun n ↦ ?_,
    fun n _ ↦ HomologicalComplex.isZero_single_obj_X (.up ℤ) m M n (by lia),
    fun n _ ↦ HomologicalComplex.isZero_single_obj_X (.up ℤ) m M n (by lia),
    ⟨(DerivedCategory.singleFunctorIsoCompQ C m).app M⟩⟩
  by_cases hnm : n = m
  · subst hnm; exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) n M).symm ‹_›
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) m M n hnm).injective

/-- Third-vertex closure of `HasFiniteInjectiveDimension` along distinguished triangles in
`DerivedCategory C`. -/
theorem hasFiniteInjectiveDimension_of_distTriang_ext₃ {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang (DerivedCategory C))
    (h₁ : HasFiniteInjectiveDimension T.obj₁) (h₂ : HasFiniteInjectiveDimension T.obj₂) :
    HasFiniteInjectiveDimension T.obj₃ := by
  obtain ⟨I₁, a₁, b₁, hInj₁, ha₁, hb₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨I₂, a₂, b₂, hInj₂, ha₂, hb₂, ⟨e₂⟩⟩ := h₂
  have : I₂.IsStrictlyGE a₂ := (CochainComplex.isStrictlyGE_iff _ _).2 ha₂
  have : I₂.IsKInjective := CochainComplex.isKInjective_of_injective I₂ a₂
  obtain ⟨φ, hφ⟩ :=
    _root_.CochainComplex.IsKInjective.Q_map_surjective I₁ I₂ (e₁.inv ≫ T.mor₁ ≫ e₂.hom)
  have hcone := DerivedCategory.Qh.map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  let e₁' := e₁ ≪≫ (DerivedCategory.quotientCompQhIso C).symm.app I₁
  let e₂' := e₂ ≪≫ (DerivedCategory.quotientCompQhIso C).symm.app I₂
  have eTri := isoTriangleOfIso₁₂ _ _ hT hcone e₁' e₂' (by
    have hnat : DerivedCategory.Q.map φ ≫ (DerivedCategory.quotientCompQhIso C).inv.app I₂ =
        (DerivedCategory.quotientCompQhIso C).inv.app I₁ ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map φ) :=
      (DerivedCategory.quotientCompQhIso C).inv.naturality φ
    dsimp [e₁', e₂', CochainComplex.mappingCone.triangleh]
    rw [Category.assoc, ← hnat, ← Category.assoc, hφ]; simp)
  let e₃ : T.obj₃ ≅ (HomotopyCategory.quotient C (.up ℤ) ⋙ DerivedCategory.Qh).obj
      (CochainComplex.mappingCone φ) :=
    ⟨eTri.hom.hom₃, eTri.inv.hom₃,
      Iso.hom_inv_id_triangle_hom₃ eTri, Iso.inv_hom_id_triangle_hom₃ eTri⟩
  refine ⟨CochainComplex.mappingCone φ, min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun n ↦ ?_,
    fun n _ ↦ (CochainComplex.mappingCone.isZero_X_iff _ _).2
      ⟨ha₁ (n + 1) (by lia), ha₂ n (by lia)⟩,
    fun n _ ↦ (CochainComplex.mappingCone.isZero_X_iff _ _).2
      ⟨hb₁ (n + 1) (by lia), hb₂ n (by lia)⟩,
    ⟨e₃ ≪≫ (DerivedCategory.quotientCompQhIso C).app (CochainComplex.mappingCone φ)⟩⟩
  have : Injective (I₁.X (n + 1) ⊞ I₂.X n) :=
    have := hInj₁ (n + 1); have := hInj₂ n; inferInstance
  exact Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm this

/-- Given a short exact sequence `0 ⟶ M ⟶ I₀ ⟶ I₁ ⟶ 0` in `C` with `Injective I₀` and
`Injective I₁`, `(singleFunctor C 0).obj M` has finite injective dimension. -/
theorem hasFiniteInjectiveDimension_single_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] [Injective S.X₃] :
    HasFiniteInjectiveDimension ((DerivedCategory.singleFunctor C 0).obj S.X₁) := by
  rw [← hasFiniteInjectiveDimension_shift_iff _ 1]
  exact hasFiniteInjectiveDimension_of_distTriang_ext₃
    (rot_of_distTriang _ hS.singleTriangle_distinguished)
    (hasFiniteInjectiveDimension_single_of_injective S.X₂ 0)
    (hasFiniteInjectiveDimension_single_of_injective S.X₃ 0)

/-- Any additive functor `G : C ⥤ D` between abelian categories sends derived-isomorphic
bounded-below cochain complexes of injectives to isomorphic objects in `DerivedCategory D`. -/
theorem exists_iso_Q_mapHomologicalComplex_of_injective_resolutions
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (G : C ⥤ D) [G.Additive]
    {I₁ I₂ : CochainComplex C ℤ} {a₁ a₂ : ℤ}
    (hInj₁ : ∀ n : ℤ, Injective (I₁.X n)) (ha₁ : ∀ n : ℤ, n < a₁ → IsZero (I₁.X n))
    (hInj₂ : ∀ n : ℤ, Injective (I₂.X n)) (ha₂ : ∀ n : ℤ, n < a₂ → IsZero (I₂.X n))
    (e : DerivedCategory.Q.obj I₁ ≅ DerivedCategory.Q.obj I₂) :
    Nonempty (DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I₁) ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I₂)) := by
  have : I₁.IsStrictlyGE a₁ := (CochainComplex.isStrictlyGE_iff _ _).2 ha₁
  have : I₂.IsStrictlyGE a₂ := (CochainComplex.isStrictlyGE_iff _ _).2 ha₂
  have : I₁.IsKInjective := CochainComplex.isKInjective_of_injective I₁ a₁
  have : I₂.IsKInjective := CochainComplex.isKInjective_of_injective I₂ a₂
  let qC := HomotopyCategory.quotient C (.up ℤ)
  let qD := HomotopyCategory.quotient D (.up ℤ)
  let eQh : DerivedCategory.Qh.obj (qC.obj I₁) ≅ DerivedCategory.Qh.obj (qC.obj I₂) :=
    (DerivedCategory.quotientCompQhIso C).app I₁ ≪≫ e ≪≫
      (DerivedCategory.quotientCompQhIso C).symm.app I₂
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I₁) I₂).2 eQh.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I₂) I₁).2 eQh.inv
  have hfg : f ≫ g = 𝟙 (qC.obj I₁) :=
    (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I₁) I₁).1 (by
      rw [DerivedCategory.Qh.map_comp, hf, hg, eQh.hom_inv_id, DerivedCategory.Qh.map_id])
  have hgf : g ≫ f = 𝟙 (qC.obj I₂) :=
    (CochainComplex.IsKInjective.Qh_map_bijective (qC.obj I₂) I₂).1 (by
      rw [DerivedCategory.Qh.map_comp, hg, hf, eQh.inv_hom_id, DerivedCategory.Qh.map_id])
  let eH : qC.obj I₁ ≅ qC.obj I₂ := ⟨f, g, hfg, hgf⟩
  let G_h := G.mapHomotopyCategory (.up ℤ)
  let eGH : DerivedCategory.Qh.obj (G_h.obj (qC.obj I₁)) ≅
      DerivedCategory.Qh.obj (G_h.obj (qC.obj I₂)) :=
    (G_h ⋙ DerivedCategory.Qh).mapIso eH
  let fac : G.mapHomologicalComplex (.up ℤ) ⋙ qD ≅ qC ⋙ G_h :=
    G.mapHomotopyCategoryFactors (.up ℤ)
  exact ⟨(DerivedCategory.quotientCompQhIso D).symm.app _ ≪≫
    DerivedCategory.Qh.mapIso (fac.app I₁) ≪≫ eGH ≪≫
    DerivedCategory.Qh.mapIso (fac.symm.app I₂) ≪≫
    (DerivedCategory.quotientCompQhIso D).app _⟩
end FiniteInjectiveDimension

section RingDualizingComplex
/-- An object `ω` in `DerivedCategory (ModuleCat.{u} R)` over a commutative ring `R` is a
*ring dualizing complex* if `ω` has finite injective dimension, bounded finitely generated
cohomology, bijective scalar homothety `R → (ω ⟶ ω)`, and vanishing `Hom(ω, ω⟦n⟧)` for `n ≠ 0`.
Over a Noetherian commutative ring `R`, this recovers the classical Grothendieck–Hartshorne notion
of a dualizing complex. -/
@[expose] def IsRingDualizingComplex (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (ω : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  HasFiniteInjectiveDimension ω ∧
    ((DerivedCategory.TStructure.t (C := ModuleCat.{u} R)).bounded ω ∧
      ∀ n : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj ω)) ∧
    Function.Bijective (fun r : R ↦ (r • 𝟙 ω : ω ⟶ ω)) ∧
    ∀ n : ℤ, n ≠ 0 → Subsingleton (ω ⟶ ω⟦n⟧)

/-- Characterization of `PaperLib.DerivedCategory.IsRingDualizingComplex`. -/
@[grind =] lemma isRingDualizingComplex_iff (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (ω : DerivedCategory (ModuleCat.{u} R)) :
    IsRingDualizingComplex R ω ↔
      HasFiniteInjectiveDimension ω ∧
        ((DerivedCategory.TStructure.t (C := ModuleCat.{u} R)).bounded ω ∧
          ∀ n : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj ω)) ∧
        Function.Bijective (fun r : R ↦ (r • 𝟙 ω : ω ⟶ ω)) ∧
        ∀ n : ℤ, n ≠ 0 → Subsingleton (ω ⟶ ω⟦n⟧) := Iff.rfl

/-- `IsRingDualizingComplex` is preserved under isomorphism in `D(ModuleCat.{u} R)`. -/
theorem IsRingDualizingComplex.of_iso {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {ω₁ ω₂ : DerivedCategory (ModuleCat.{u} R)}
    (e : ω₁ ≅ ω₂) (h₁ : IsRingDualizingComplex R ω₁) : IsRingDualizingComplex R ω₂ := by
  obtain ⟨hInj, ⟨hBd, hFin⟩, hEnd, hExt⟩ := h₁
  refine ⟨hInj.of_iso e, ⟨(DerivedCategory.TStructure.t (C := ModuleCat.{u} R)).bounded.prop_of_iso
    e hBd, fun n ↦ ?_⟩, ?_, fun n hn ↦ ?_⟩
  · have := hFin n
    exact Module.Finite.equiv
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso e).toLinearEquiv)
  · let conj : (ω₁ ⟶ ω₁) ≃ (ω₂ ⟶ ω₂) := Iso.homCongr e e
    have hcomp : (fun r : R ↦ (r • 𝟙 ω₂ : ω₂ ⟶ ω₂)) =
        conj ∘ (fun r : R ↦ (r • 𝟙 ω₁ : ω₁ ⟶ ω₁)) := by ext r; simp [conj]
    exact hcomp ▸ conj.bijective.comp hEnd
  · have := hExt n hn
    exact Equiv.subsingleton (Iso.homCongr e ((shiftFunctor _ n).mapIso e)).symm

/-- Isomorphic objects in `D(ModuleCat.{u} R)` have the same `IsRingDualizingComplex` status. -/
theorem isRingDualizingComplex_iff_of_iso {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {ω₁ ω₂ : DerivedCategory (ModuleCat.{u} R)}
    (e : ω₁ ≅ ω₂) : IsRingDualizingComplex R ω₁ ↔ IsRingDualizingComplex R ω₂ :=
  ⟨IsRingDualizingComplex.of_iso e, IsRingDualizingComplex.of_iso e.symm⟩

/-- `IsRingDualizingComplex` is preserved under cohomological shifts `ω⟦m⟧`. -/
theorem IsRingDualizingComplex.shift {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {ω : DerivedCategory (ModuleCat.{u} R)}
    (hω : IsRingDualizingComplex R ω) (m : ℤ) : IsRingDualizingComplex R (ω⟦m⟧) := by
  obtain ⟨hInj, ⟨hBd, hFin⟩, hEnd, hExt⟩ := hω
  refine ⟨hInj.shift m,
    ⟨(DerivedCategory.TStructure.t (C := ModuleCat.{u} R)).bounded.le_shift m _ hBd,
      (DerivedCategory.cohomological_shift_iff (ModuleCat.isFG R) ω m).2 hFin⟩,
    ?_, fun n hn ↦ ?_⟩
  · let shEquiv := (shiftEquiv (DerivedCategory (ModuleCat.{u} R)) m).fullyFaithfulFunctor.homEquiv
      (X := ω) (Y := ω)
    have hcomp : (fun r : R ↦ (r • 𝟙 (ω⟦m⟧) : ω⟦m⟧ ⟶ ω⟦m⟧)) =
        shEquiv ∘ (fun r : R ↦ (r • 𝟙 ω : ω ⟶ ω)) := by
      ext r; change r • 𝟙 (ω⟦m⟧) = (shiftFunctor _ m).map (r • 𝟙 ω)
      rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
    exact hcomp ▸ shEquiv.bijective.comp hEnd
  · have := hExt n hn
    let eSh : (ω⟦m⟧)⟦n⟧ ≅ (ω⟦n⟧)⟦m⟧ :=
      (shiftFunctorAdd (DerivedCategory (ModuleCat.{u} R)) m n).symm.app ω ≪≫
        eqToIso (by rw [add_comm]) ≪≫
        (shiftFunctorAdd (DerivedCategory (ModuleCat.{u} R)) n m).app ω
    exact Equiv.subsingleton
      (((shiftEquiv (DerivedCategory (ModuleCat.{u} R)) m).fullyFaithfulFunctor.homEquiv).trans
        (Iso.homCongr (Iso.refl _) eSh.symm)).symm

/-- Shift invariance of `PaperLib.DerivedCategory.IsRingDualizingComplex`. -/
@[simp, grind =] theorem isRingDualizingComplex_shift_iff (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (ω : DerivedCategory (ModuleCat.{u} R)) (m : ℤ) :
    IsRingDualizingComplex R (ω⟦m⟧) ↔ IsRingDualizingComplex R ω :=
  ⟨fun h ↦ (h.shift (-m)).of_iso
      ((shiftEquiv (DerivedCategory (ModuleCat.{u} R)) m).unitIso.symm.app ω),
    fun h ↦ h.shift m⟩

/-- Over a nontrivial commutative ring `R`, no ring dualizing complex is zero. -/
theorem not_isZero_of_isRingDualizingComplex {R : CommRingCat.{u}}
    [Nontrivial R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {ω : DerivedCategory (ModuleCat.{u} R)} (hω : IsRingDualizingComplex R ω) : ¬ IsZero ω :=
  fun hZ ↦ zero_ne_one (hω.2.2.1.1 (hZ.eq_of_src _ _))

/-- Morphisms in `DerivedCategory C` from `(singleFunctor C 0).obj P` (`[Projective P]`) to
`(singleFunctor C 0).obj M⟦n⟧` vanish whenever `n ≠ 0`. -/
theorem subsingleton_hom_singleFunctor_shift_of_projective {C : Type u} [Category.{v} C]
    [Abelian C] [HasDerivedCategory.{w} C] (P M : C) [Projective P] {n : ℤ} (hn : n ≠ 0) :
    Subsingleton
      ((DerivedCategory.singleFunctor C 0).obj P ⟶
        ((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧) := by
  let P₀ : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj P
  let M₀ : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj M
  have : ∀ i : ℤ, Projective (P₀.X i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).symm ‹_›
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P i hi).projective
  have : P₀.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun i _ ↦
    HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P i (by lia)
  have : P₀.IsKProjective := CochainComplex.isKProjective_of_projective P₀ 0
  have : Subsingleton
      ((HomotopyCategory.quotient C (.up ℤ) ⋙ DerivedCategory.Qh).obj P₀ ⟶
        (HomotopyCategory.quotient C (.up ℤ) ⋙ DerivedCategory.Qh).obj (M₀⟦n⟧)) := ⟨fun f g ↦ by
    obtain ⟨f', rfl⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P₀ _).2 f
    obtain ⟨g', rfl⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P₀ _).2 g
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective f'
    obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g'
    congr 2; apply HomologicalComplex.hom_ext; intro i
    by_cases hi : i = 0
    · subst hi
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M (0 + n) (by lia)).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P i hi).eq_of_src _ _⟩
  let eSrc := (DerivedCategory.singleFunctorIsoCompQ C 0).app P ≪≫
    (DerivedCategory.quotientCompQhIso C).symm.app P₀
  let eTgt := (shiftFunctor _ n).mapIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app M) ≪≫
    (DerivedCategory.Q.commShiftIso n).symm.app M₀ ≪≫
    (DerivedCategory.quotientCompQhIso C).symm.app (M₀⟦n⟧)
  exact Equiv.subsingleton (Iso.homCongr eSrc eTgt)

/-- Over any commutative ring `R`, if `R[0]` has finite injective dimension in
`DerivedCategory (ModuleCat.{u} R)`, then `R[0]` is a ring dualizing complex. -/
theorem isRingDualizingComplex_single_self_of_hasFiniteInjectiveDimension (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (hInj : HasFiniteInjectiveDimension
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) :
    IsRingDualizingComplex R
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) := by
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let ω := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M
  refine ⟨hInj, ⟨⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, fun n ↦ ?_⟩, ?_,
    fun n hn ↦ subsingleton_hom_singleFunctor_shift_of_projective M M hn⟩
  · by_cases hn : n = 0
    · subst hn
      have : Module.Finite R ((𝟭 (ModuleCat.{u} R)).obj M) := inferInstanceAs (Module.Finite R R)
      exact Module.Finite.equiv
        (((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app
          M).symm.toLinearEquiv)
    · have hZ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj ω) := by
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · exact (DerivedCategory.isGE_iff ω 0).1 inferInstance n hlt
        · exact (DerivedCategory.isLE_iff ω 0).1 inferInstance n hgt
      have := ModuleCat.isZero_iff_subsingleton.1 hZ; infer_instance
  · have hEndM : Function.Bijective (fun r : R ↦ (r • 𝟙 M : M ⟶ M)) := by
      refine ⟨fun r₁ r₂ hr ↦ by simpa using ConcreteCategory.congr_hom hr (1 : R),
        fun φ ↦ ⟨φ.hom (1 : R), ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_⟩⟩
      change (φ.hom (1 : R)) • x = φ.hom x
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← φ.hom.map_smul, smul_eq_mul, mul_one]
    let ffEquiv := (Functor.FullyFaithful.ofFullyFaithful
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0)).homEquiv (X := M) (Y := M)
    have hcomp : (fun r : R ↦ (r • 𝟙 ω : ω ⟶ ω)) = ffEquiv ∘ (fun r : R ↦ (r • 𝟙 M : M ⟶ M)) := by
      ext r; change r • 𝟙 ω = (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map (r • 𝟙 M)
      rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
    exact hcomp ▸ ffEquiv.bijective.comp hEndM

/-- **Positive witness (fields)**: for any field `k`, `k[0]` in
`DerivedCategory (ModuleCat.{u} (CommRingCat.of k))` is a ring dualizing complex. -/
theorem isRingDualizingComplex_field (k : Type u) [Field k]
    [HasDerivedCategory.{w} (ModuleCat.{u} (CommRingCat.of k))] :
    IsRingDualizingComplex (CommRingCat.of k)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (CommRingCat.of k)) 0).obj
        (ModuleCat.of (CommRingCat.of k) k)) := by
  let V : ModuleCat.{u} (CommRingCat.of k) := ModuleCat.of (CommRingCat.of k) k
  have : Module.Injective (CommRingCat.of k) k := Module.injective_of_isSemisimpleRing (R := k) k
  have : Injective V := Module.injective_object_of_injective_module (CommRingCat.of k) k
  exact isRingDualizingComplex_single_self_of_hasFiniteInjectiveDimension (CommRingCat.of k)
    (hasFiniteInjectiveDimension_single_of_injective V 0)

/-- **Positive witness (integers)**: `ℤ[0]` in `DerivedCategory (ModuleCat.{0} (CommRingCat.of ℤ))`
is a ring dualizing complex, resolved by `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`. -/
theorem isRingDualizingComplex_int
    [HasDerivedCategory.{w} (ModuleCat.{0} (CommRingCat.of ℤ))] :
    IsRingDualizingComplex (CommRingCat.of ℤ)
      ((DerivedCategory.singleFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 0).obj
        (ModuleCat.of (CommRingCat.of ℤ) ℤ)) := by
  let L : Submodule ℤ ℚ := LinearMap.range (Algebra.linearMap ℤ ℚ)
  let ι : ModuleCat.of (CommRingCat.of ℤ) ℤ ⟶ ModuleCat.of (CommRingCat.of ℤ) ℚ :=
    ModuleCat.ofHom (Algebra.linearMap ℤ ℚ)
  let π : ModuleCat.of (CommRingCat.of ℤ) ℚ ⟶ ModuleCat.of (CommRingCat.of ℤ) (ℚ ⧸ L) :=
    ModuleCat.ofHom L.mkQ
  have hcomp : ι ≫ π = 0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero L).2 ⟨x, rfl⟩
  let S : ShortComplex (ModuleCat.{0} (CommRingCat.of ℤ)) := ShortComplex.mk ι π hcomp
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).2 (Submodule.ker_mkQ L).symm
      mono_f := (ModuleCat.mono_iff_injective S.f).2 (FaithfulSMul.algebraMap_injective ℤ ℚ)
      epi_g := (ModuleCat.epi_iff_surjective S.g).2 (Submodule.mkQ_surjective L) }
  have : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  have : Injective S.X₂ := Module.injective_object_of_injective_module (CommRingCat.of ℤ) ℚ
  have : Module.Injective ℤ (ℚ ⧸ L) := inferInstance
  have : Injective S.X₃ := Module.injective_object_of_injective_module (CommRingCat.of ℤ) (ℚ ⧸ L)
  exact isRingDualizingComplex_single_self_of_hasFiniteInjectiveDimension (CommRingCat.of ℤ)
    (hasFiniteInjectiveDimension_single_of_shortExact hS)

/-- **Negative witness (`0` complex)**: over any nontrivial commutative ring `R`, `0` in
`DerivedCategory (ModuleCat.{u} R)` is not a ring dualizing complex. -/
theorem not_isRingDualizingComplex_zero (R : CommRingCat.{u}) [Nontrivial R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    ¬ IsRingDualizingComplex R (0 : DerivedCategory (ModuleCat.{u} R)) :=
  fun h ↦ not_isZero_of_isRingDualizingComplex h (isZero_zero _)

/-- **Negative witness (rank-`2` split sum)**: over any nontrivial commutative ring `R`,
`(R ⊞ R)[0]` fails `IsRingDualizingComplex` because the projection onto the first summand is not a
scalar homothety. -/
theorem not_isRingDualizingComplex_biprod_self (R : CommRingCat.{u}) [Nontrivial R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let M : ModuleCat.{u} R := ModuleCat.of R R
    ¬ IsRingDualizingComplex R
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (M ⊞ M)) := by
  intro M h
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  let p : M ⊞ M ⟶ M ⊞ M := biprod.fst ≫ biprod.inl
  obtain ⟨r, hr⟩ := h.2.2.1.2 (F.map p)
  have hM : r • 𝟙 (M ⊞ M) = p := F.map_injective
    (by simpa only [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id] using hr)
  have h1 : r = 1 := by
    have hcomp := biprod.inl ≫= hM =≫ biprod.fst
    simp only [p, Linear.comp_smul, Linear.smul_comp, Category.id_comp, biprod.inl_fst,
      Category.assoc, Category.comp_id] at hcomp
    simpa using ConcreteCategory.congr_hom hcomp (1 : R)
  have h0 : r = 0 := by
    have hcomp := biprod.inr ≫= hM =≫ biprod.snd
    simp only [p, Linear.comp_smul, Linear.smul_comp, Category.id_comp, biprod.inr_snd,
      Category.assoc, biprod.inl_snd, comp_zero] at hcomp
    simpa using ConcreteCategory.congr_hom hcomp (1 : R)
  exact one_ne_zero (h1.symm.trans h0)
end RingDualizingComplex
end PaperLib.DerivedCategory

/-! ### Section 2: Grothendieck Duality Equivalences on Schemes -/

namespace PaperLib.AlgebraicGeometry.Scheme.Modules
section GrothendieckDualityEquiv

/-- The monoidal unit `𝟙_ X.Modules` (`𝒪_X`) is of finite presentation on any scheme `X`. -/
instance instIsFinitePresentationUnit (X : Scheme.{u}) : (𝟙_ X.Modules).IsFinitePresentation :=
  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj
    ⟨𝟙_ X.Modules, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X⟩).property.2

/-- A finitely presented `𝒪_X`-module `F` viewed as the single-degree object `F[0]` in
`Dᵇ_coh(X)`. -/
@[expose] noncomputable def derivedSingleObj (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] (F : X.Modules) [F.IsFinitePresentation] :
    (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj F,
    (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded_singleFunctor_obj_iff
      X 0 F).2 inferInstance⟩

/-- Underlying object of `derivedSingleObj X F` in `DerivedCategory X.Modules`. -/
@[simp, grind =] lemma derivedSingleObj_obj (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] (F : X.Modules) [F.IsFinitePresentation] :
    (derivedSingleObj X F).obj = (DerivedCategory.singleFunctor X.Modules 0).obj F := rfl

/-- The structure sheaf `𝒪_X[0]` viewed as an object of `Dᵇ_coh(X)`. -/
@[expose] noncomputable def derivedStructureSheafObj (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory :=
  derivedSingleObj X (𝟙_ X.Modules)

/-- Underlying object of `derivedStructureSheafObj X` in `DerivedCategory X.Modules`. -/
@[simp, grind =] lemma derivedStructureSheafObj_obj (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] :
    (derivedStructureSheafObj X).obj =
      (DerivedCategory.singleFunctor X.Modules 0).obj (𝟙_ X.Modules) := rfl

/-- Termwise internal Hom `ℋom_{𝒪_X}(F, -)` applied to a cochain complex `I` in `X.Modules` and
localized into `DerivedCategory X.Modules`. When `I` is a bounded-below complex of injectives
resolving `ω`, this computes the derived internal Hom `Rℋom_{𝒪_X}(F, ω)`. -/
@[expose] noncomputable def derivedIhomObj {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] (F : X.Modules) (I : CochainComplex X.Modules ℤ) :
    DerivedCategory X.Modules :=
  let _ : PreservesLimits (ihom F) := (ihom.adjunction F).rightAdjoint_preservesLimits
  let _ : (ihom F).Additive := (ihom F).additive_of_preserves_binary_products
  DerivedCategory.Q.obj (((ihom F).mapHomologicalComplex (.up ℤ)).obj I)

/-- Independence of `derivedIhomObj F I` from the choice of bounded-below injective resolution
`I`. -/
theorem derivedIhomObj_iso_of_injective_resolutions {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] (F : X.Modules)
    {I₁ I₂ : CochainComplex X.Modules ℤ} {a₁ a₂ : ℤ}
    (hInj₁ : ∀ n : ℤ, Injective (I₁.X n)) (ha₁ : ∀ n : ℤ, n < a₁ → IsZero (I₁.X n))
    (hInj₂ : ∀ n : ℤ, Injective (I₂.X n)) (ha₂ : ∀ n : ℤ, n < a₂ → IsZero (I₂.X n))
    (e : DerivedCategory.Q.obj I₁ ≅ DerivedCategory.Q.obj I₂) :
    Nonempty (derivedIhomObj F I₁ ≅ derivedIhomObj F I₂) := by
  let _ : PreservesLimits (ihom F) := (ihom.adjunction F).rightAdjoint_preservesLimits
  let _ : (ihom F).Additive := (ihom F).additive_of_preserves_binary_products
  exact PaperLib.DerivedCategory.exists_iso_Q_mapHomologicalComplex_of_injective_resolutions
    (ihom F) hInj₁ ha₁ hInj₂ ha₂ e

/-- A *Grothendieck duality equivalence* on a locally Noetherian scheme `X` normalized by
`ω ∈ Dᵇ_coh(X)` is an involutive contravariant `ℤ`-shift-commuting triangulated equivalence
`Dᵇ_coh(X) ≌ Dᵇ_coh(X)ᵒᵖ` sending `𝒪_X[0]` to `ω`, where `ω` has finite injective dimension and
the duality agrees on coherent sheaves `F[0]` with the derived internal Hom `Rℋom_{𝒪_X}(F, ω)`. -/
structure DualizingEquiv (X : Scheme.{u}) [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules]
    (ω : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory)
    where
  /-- The underlying contravariant equivalence `Dᵇ_coh(X) ≌ Dᵇ_coh(X)ᵒᵖ`. -/
  equiv :
    (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory ≌
      ((AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory)ᵒᵖ
  /-- Shift compatibility of the forward contravariant duality functor. -/
  commShift : equiv.functor.CommShift ℤ
  /-- Triangulatedness of the forward contravariant duality functor. -/
  isTriangulated : equiv.functor.IsTriangulated
  /-- Self-duality (involution) identifying `opOp ⋙ equiv.inverse.op` with `equiv.functor`. -/
  selfDualIso : opOp _ ⋙ equiv.inverse.op ≅ equiv.functor
  /-- Normalization isomorphism identifying the dual of `𝒪_X[0]` with `ω`. -/
  unitIso : (equiv.functor.obj (derivedStructureSheafObj X)).unop ≅ ω
  /-- The dualizing complex `ω` has finite injective dimension in `DerivedCategory X.Modules`. -/
  hasFiniteInjectiveDimension : PaperLib.DerivedCategory.HasFiniteInjectiveDimension ω.obj
  /-- Compatibility with derived internal Hom `Rℋom_{𝒪_X}(F, ω)` on coherent sheaves `F[0]`. -/
  rhomSingleIso :
    ∀ (I : CochainComplex X.Modules ℤ) (a : ℤ),
      (∀ n : ℤ, Injective (I.X n)) →
      (∀ n : ℤ, n < a → IsZero (I.X n)) →
      (ω.obj ≅ DerivedCategory.Q.obj I) →
      ∀ (F : X.Modules) [F.IsFinitePresentation],
        Nonempty (((equiv.functor.obj (derivedSingleObj X F)).unop).obj ≅ derivedIhomObj F I)

attribute [instance] DualizingEquiv.commShift DualizingEquiv.isTriangulated

namespace DualizingEquiv
variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
  {ω : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory}

/-- The dual object `D(A) ∈ Dᵇ_coh(X)` associated to `A ∈ Dᵇ_coh(X)`. -/
@[expose] noncomputable def dualObj (D : DualizingEquiv X ω)
    (A : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory) :
    (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory :=
  (D.equiv.functor.obj A).unop

/-- Definitional unfolding of `DualizingEquiv.dualObj`. -/
@[grind =] lemma dualObj_def (D : DualizingEquiv X ω)
    (A : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory) :
    D.dualObj A = (D.equiv.functor.obj A).unop := rfl

/-- Contravariant action `D(f) : D(B) ⟶ D(A)` of a `DualizingEquiv` on a morphism `f : A ⟶ B`. -/
@[expose] noncomputable def dualMap (D : DualizingEquiv X ω)
    {A B : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory}
    (f : A ⟶ B) : D.dualObj B ⟶ D.dualObj A := (D.equiv.functor.map f).unop

/-- `DualizingEquiv.dualMap` preserves identity morphisms. -/
@[simp] lemma dualMap_id (D : DualizingEquiv X ω)
    (A : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory) :
    D.dualMap (𝟙 A) = 𝟙 (D.dualObj A) := by simp [dualMap, dualObj]

/-- `DualizingEquiv.dualMap` reverses composition of morphisms. -/
@[simp] lemma dualMap_comp (D : DualizingEquiv X ω)
    {A B C : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    D.dualMap (f ≫ g) = D.dualMap g ≫ D.dualMap f := by simp [dualMap]; rfl

/-- Contravariant Grothendieck duality maps any retract `Retract A B` in `Dᵇ_coh(X)` to a retract
`Retract (D.dualObj A) (D.dualObj B)`. -/
@[expose] noncomputable def dualRetract (D : DualizingEquiv X ω)
    {A B : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory}
    (r : Retract A B) : Retract (D.dualObj A) (D.dualObj B) where
  i := D.dualMap r.r
  r := D.dualMap r.i
  retract := by rw [← dualMap_comp, r.retract, dualMap_id]

/-- A morphism `f : A ⟶ B` in `Dᵇ_coh(X)` is an isomorphism iff `D.dualMap f` is an isomorphism. -/
@[grind =] theorem isIso_iff_dual (D : DualizingEquiv X ω)
    {A B : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory}
    (f : A ⟶ B) : IsIso (D.dualMap f) ↔ IsIso f := by
  change IsIso (D.equiv.functor.map f).unop ↔ IsIso f; rw [isIso_unop_iff]
  exact ⟨fun _ ↦ isIso_of_fully_faithful D.equiv.functor f, fun _ ↦ inferInstance⟩

/-- Contravariant shift compatibility `D.dualObj (B⟦n⟧) ≅ (D.dualObj B)⟦-n⟧` in `Dᵇ_coh(X)`. -/
@[expose] noncomputable def dualObjShiftIso (D : DualizingEquiv X ω)
    (B : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory)
    (n : ℤ) : D.dualObj (B⟦n⟧) ≅ (D.dualObj B)⟦-n⟧ :=
  ((D.equiv.functor.commShiftIso n).app B ≪≫
    (CategoryTheory.Pretriangulated.shiftFunctorOpIso _ n (-n) (add_neg_cancel n)).app
      (D.equiv.functor.obj B)).unop.symm

/-- Canonical biduality isomorphism `A ≅ D(D(A))` in `Dᵇ_coh(X)`. -/
@[expose] noncomputable def bidualIso (D : DualizingEquiv X ω)
    (A : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory) :
    A ≅ D.dualObj (D.dualObj A) :=
  D.equiv.unitIso.app A ≪≫ (D.selfDualIso.app (D.dualObj A)).unop.symm

/-- Duality identifies `D(ω)` with the structure sheaf complex `𝒪_X[0]` in `Dᵇ_coh(X)`. -/
@[expose] noncomputable def dualUnitIso (D : DualizingEquiv X ω) :
    D.dualObj ω ≅ derivedStructureSheafObj X :=
  (D.equiv.functor.mapIso D.unitIso).unop ≪≫ (D.bidualIso (derivedStructureSheafObj X)).symm

/-- Contravariant self-adjunction `(A ⟶ D(B)) ≃ (B ⟶ D(A))` in `Dᵇ_coh(X)`. -/
noncomputable def homDualEquiv (D : DualizingEquiv X ω)
    (A B : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory) :
    (A ⟶ D.dualObj B) ≃ (B ⟶ D.dualObj A) :=
  (D.equiv.fullyFaithfulFunctor.homEquiv (X := A) (Y := D.dualObj B)).trans
    ((Equiv.ofBijective _ ⟨fun _ _ h ↦ Quiver.Hom.unop_inj h,
      fun f ↦ ⟨f.op, rfl⟩⟩).trans
      (Iso.homCongr (D.bidualIso B).symm (Iso.refl (D.dualObj A))))

/-- Cohomological `Rℋom(-, ω)` compatibility: for any `A ∈ Dᵇ_coh(X)` and `n : ℤ`,
`Hom_{D(X)}(A, ω⟦n⟧) ≃ Hom_{D(X)}(𝒪_X[0], D(A)⟦n⟧)`. -/
noncomputable def homShiftDualizingEquiv (D : DualizingEquiv X ω)
    (A : (AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory)
    (n : ℤ) :
    (A.obj ⟶ ω.obj⟦n⟧) ≃ ((derivedStructureSheafObj X).obj ⟶ (D.dualObj A).obj⟦n⟧) := by
  let P := AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X
  let eω : ω⟦n⟧ ≅ D.dualObj ((derivedStructureSheafObj X)⟦-n⟧) :=
    (shiftFunctor _ n).mapIso D.unitIso.symm ≪≫
      eqToIso (by rw [neg_neg]; rfl) ≪≫
      (D.dualObjShiftIso (derivedStructureSheafObj X) (-n)).symm
  let eShift : ((derivedStructureSheafObj X)⟦-n⟧ ⟶ D.dualObj A) ≃
      (derivedStructureSheafObj X ⟶ (D.dualObj A)⟦n⟧) :=
    ((shiftEquiv P.FullSubcategory n).fullyFaithfulFunctor.homEquiv).trans
      (Iso.homCongr ((shiftFunctorAdd P.FullSubcategory (-n) n).symm.app _ ≪≫
        eqToIso (by rw [neg_add_cancel]; rfl) ≪≫ (shiftFunctorZero P.FullSubcategory ℤ).app _)
        (Iso.refl _))
  exact (Iso.homCongr (Iso.refl A.obj) ((P.ι.commShiftIso n).symm.app ω)).trans
    ((P.fullyFaithfulι.homEquiv (X := A) (Y := ω⟦n⟧)).symm.trans
      ((Iso.homCongr (Iso.refl A) eω).trans
        ((D.homDualEquiv A ((derivedStructureSheafObj X)⟦-n⟧)).trans
          (eShift.trans ((P.fullyFaithfulι.homEquiv
            (X := derivedStructureSheafObj X) (Y := (D.dualObj A)⟦n⟧)).trans
            (Iso.homCongr (Iso.refl _) ((P.ι.commShiftIso n).app (D.dualObj A))))))))
end DualizingEquiv
end GrothendieckDualityEquiv
end PaperLib.AlgebraicGeometry.Scheme.Modules

/-! ### Section 3: Ring-Level `Dᵇ_fg(R)` and Grothendieck Duality Equivalences -/

namespace PaperLib.DerivedCategory
section RingFiniteBounded

variable (R : CommRingCat.{u})

/-- Kernel closure of `ModuleCat.isFG.{u} R` over any commutative Noetherian ring `R`. -/
instance instIsClosedUnderKernelsIsFG [IsNoetherianRing R] :
    (ModuleCat.isFG.{u} R).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, -⟩; rename_i M N
    have : Module.Finite R M := (ModuleCat.isFG_iff M).mp hM
    let eK := (limit.isoLimitCone ⟨k, hk⟩).symm ≪≫ ModuleCat.kernelIsoKer f
    exact (ModuleCat.isFG_iff _).mpr (Module.Finite.equiv eK.symm.toLinearEquiv)

/-- Cokernel closure of `ModuleCat.isFG.{u} R` over any commutative ring `R`. -/
instance instIsClosedUnderCokernelsIsFG :
    (ModuleCat.isFG.{u} R).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, -, hN⟩; rename_i M N
    have : Module.Finite R N := (ModuleCat.isFG_iff N).mp hN
    let eC := (ModuleCat.cokernelIsoRangeQuotient f).symm ≪≫ colimit.isoColimitCocone ⟨c, hc⟩
    exact (ModuleCat.isFG_iff _).mpr (Module.Finite.equiv eC.toLinearEquiv)

/-- Extension closure of `ModuleCat.isFG.{u} R` over any commutative ring `R`. -/
instance instIsClosedUnderExtensionsIsFG :
    (ModuleCat.isFG.{u} R).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Module.Finite R S.X₁ := (ModuleCat.isFG_iff S.X₁).mp h₁
    have : Module.Finite R S.X₃ := (ModuleCat.isFG_iff S.X₃).mp h₃
    have hsurj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
    have hex : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
    refine (ModuleCat.isFG_iff S.X₂).mpr ⟨Submodule.fg_of_fg_map_of_fg_inf_ker S.g.hom ?_ ?_⟩
    · rw [Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
      exact Module.Finite.fg_top
    · rw [top_inf_eq, LinearMap.exact_iff.1 hex, ← Submodule.map_top]
      exact Submodule.FG.map S.f.hom Module.Finite.fg_top

/-- Over a commutative Noetherian ring `R`, finitely generated `R`-modules form a weak Serre
subcategory of `ModuleCat.{u} R`. -/
instance instIsWeakSerreClassIsFG [IsNoetherianRing R] :
    (ModuleCat.isFG.{u} R).IsWeakSerreClass where

/-- The bounded finitely generated derived category `Dᵇ_fg(R) ⊆ D(ModuleCat.{u} R)`. -/
@[expose] def derivedFiniteBounded [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.cohomologicalBounded (ModuleCat.isFG.{u} R)

/-- Characterization of `PaperLib.DerivedCategory.derivedFiniteBounded`. -/
@[grind =] lemma derivedFiniteBounded_iff [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    derivedFiniteBounded R K ↔
      (∀ n : ℤ, ModuleCat.isFG.{u} R
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K)) ∧
        (DerivedCategory.TStructure.t (C := ModuleCat.{u} R)).bounded K := Iff.rfl

/-- Over a Noetherian ring `R`, `derivedFiniteBounded R` is a triangulated subcategory. -/
instance instIsTriangulatedDerivedFiniteBounded [IsNoetherianRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (derivedFiniteBounded R).IsTriangulated :=
  DerivedCategory.instIsTriangulatedCohomologicalBounded
    (C := ModuleCat.{u} R) (ModuleCat.isFG.{u} R)

/-- Over any commutative ring `R`, `derivedFiniteBounded R` is stable under retracts. -/
instance instIsStableUnderRetractsDerivedFiniteBounded
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (derivedFiniteBounded R).IsStableUnderRetracts :=
  DerivedCategory.instIsStableUnderRetractsCohomologicalBounded
    (C := ModuleCat.{u} R) (ModuleCat.isFG.{u} R)

/-- A single-degree object `M[n]` belongs to `derivedFiniteBounded R` iff `Module.Finite R M`. -/
@[simp, grind =] theorem derivedFiniteBounded_singleFunctor_obj_iff
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (n : ℤ) (M : ModuleCat.{u} R) :
    derivedFiniteBounded R ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj M) ↔
      Module.Finite R M := by
  refine ⟨fun h ↦ (ModuleCat.isFG_iff _).1 <| (ModuleCat.isFG.{u} R).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) n).app M) (h.1 n),
    fun hfin ↦ ⟨fun m ↦ ?_, ⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩⟩
  by_cases hm : m = n
  · subst hm
    exact (ModuleCat.isFG.{u} R).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) m).app M).symm
      ((ModuleCat.isFG_iff M).2 hfin)
  · have hZ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) m).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj M)) := by
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact DerivedCategory.isZero_of_isGE _ n m hlt
      · exact DerivedCategory.isZero_of_isLE _ n m hgt
    exact (ModuleCat.isFG.{u} R).prop_of_isZero hZ

/-- A finitely generated `R`-module `M` viewed as the single-degree object `M[0]` in
`Dᵇ_fg(R)`. -/
@[expose] noncomputable def derivedModuleObj [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    (derivedFiniteBounded R).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M,
    (derivedFiniteBounded_singleFunctor_obj_iff R 0 M).2 inferInstance⟩

/-- Underlying object of `derivedModuleObj R M` in `DerivedCategory (ModuleCat.{u} R)`. -/
@[simp, grind =] lemma derivedModuleObj_obj [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    (derivedModuleObj R M).obj =
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M := rfl

/-- The free rank-`1` module `R[0]` viewed as an object of `Dᵇ_fg(R)`. -/
@[expose] noncomputable def derivedRingObj [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (derivedFiniteBounded R).FullSubcategory :=
  derivedModuleObj R (ModuleCat.of R R)

/-- Underlying object of `derivedRingObj R` in `DerivedCategory (ModuleCat.{u} R)`. -/
@[simp, grind =] lemma derivedRingObj_obj [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (derivedRingObj R).obj =
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) := rfl

/-- The internal-Hom functor `Hom_R(M, -) : ModuleCat.{u} R ⥤ ModuleCat.{u} R`. -/
@[expose] def moduleHomFunctor {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj N := ModuleCat.of R (M →ₗ[R] N)
  map {N₁ N₂} f := ModuleCat.ofHom (LinearMap.llcomp R M N₁ N₂ f.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- `moduleHomFunctor M` is an additive functor. -/
instance instAdditiveModuleHomFunctor {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    (moduleHomFunctor M).Additive where
  map_add := by intros; ext; rfl

/-- Termwise `Hom_R(M, -)` applied to a cochain complex `I` in `ModuleCat.{u} R` and localized
into `DerivedCategory (ModuleCat.{u} R)`. When `I` is a bounded-below complex of injectives
resolving `ω`, this computes `RHom_R(M, ω)`. -/
@[expose] noncomputable def derivedRHomObj {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
    (I : CochainComplex (ModuleCat.{u} R) ℤ) : DerivedCategory (ModuleCat.{u} R) :=
  DerivedCategory.Q.obj (((moduleHomFunctor M).mapHomologicalComplex (.up ℤ)).obj I)

/-- Independence of `derivedRHomObj M I` from the choice of bounded-below injective resolution
`I`. -/
theorem derivedRHomObj_iso_of_injective_resolutions {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
    {I₁ I₂ : CochainComplex (ModuleCat.{u} R) ℤ} {a₁ a₂ : ℤ}
    (hInj₁ : ∀ n : ℤ, Injective (I₁.X n)) (ha₁ : ∀ n : ℤ, n < a₁ → IsZero (I₁.X n))
    (hInj₂ : ∀ n : ℤ, Injective (I₂.X n)) (ha₂ : ∀ n : ℤ, n < a₂ → IsZero (I₂.X n))
    (e : DerivedCategory.Q.obj I₁ ≅ DerivedCategory.Q.obj I₂) :
    Nonempty (derivedRHomObj M I₁ ≅ derivedRHomObj M I₂) :=
  exists_iso_Q_mapHomologicalComplex_of_injective_resolutions (moduleHomFunctor M)
    hInj₁ ha₁ hInj₂ ha₂ e

end RingFiniteBounded

section RingGrothendieckDualityEquiv

/-- A *ring-level Grothendieck duality equivalence* over a commutative Noetherian ring `R`
normalized by `ω ∈ Dᵇ_fg(R)` is an `R`-linear involutive contravariant `ℤ`-shift-commuting
triangulated equivalence `Dᵇ_fg(R) ≌ Dᵇ_fg(R)ᵒᵖ` sending `R[0]` to `ω`, where `ω` has finite
injective dimension and the duality agrees on finitely generated modules `M[0]` with
`RHom_R(M, ω)`. -/
structure RingDualizingEquiv (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (ω : (derivedFiniteBounded R).FullSubcategory) where
  /-- The underlying contravariant equivalence `Dᵇ_fg(R) ≌ Dᵇ_fg(R)ᵒᵖ`. -/
  equiv : (derivedFiniteBounded R).FullSubcategory ≌
    ((derivedFiniteBounded R).FullSubcategory)ᵒᵖ
  /-- Shift compatibility of the forward contravariant duality functor. -/
  commShift : equiv.functor.CommShift ℤ
  /-- Triangulatedness of the forward contravariant duality functor. -/
  isTriangulated : equiv.functor.IsTriangulated
  /-- `R`-linearity of the contravariant duality functor on morphisms in `Dᵇ_fg(R)`. -/
  map_smul : ∀ {A B : (derivedFiniteBounded R).FullSubcategory} (r : R) (f : A ⟶ B),
    ((equiv.functor.map (ObjectProperty.homMk (r • f.hom) : A ⟶ B)).unop).hom =
      r • ((equiv.functor.map f).unop).hom
  /-- Self-duality (involution) identifying `opOp ⋙ equiv.inverse.op` with `equiv.functor`. -/
  selfDualIso : opOp _ ⋙ equiv.inverse.op ≅ equiv.functor
  /-- Normalization isomorphism identifying the dual of `R[0]` with `ω`. -/
  unitIso : (equiv.functor.obj (derivedRingObj R)).unop ≅ ω
  /-- The dualizing complex `ω` has finite injective dimension in `D(ModuleCat.{u} R)`. -/
  hasFiniteInjectiveDimension : HasFiniteInjectiveDimension ω.obj
  /-- Compatibility with `RHom_R(M, ω)` on finitely generated modules `M[0]`. -/
  rhomSingleIso :
    ∀ (I : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ),
      (∀ n : ℤ, Injective (I.X n)) →
      (∀ n : ℤ, n < a → IsZero (I.X n)) →
      (ω.obj ≅ DerivedCategory.Q.obj I) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
        Nonempty (((equiv.functor.obj (derivedModuleObj R M)).unop).obj ≅ derivedRHomObj M I)

attribute [instance] RingDualizingEquiv.commShift RingDualizingEquiv.isTriangulated

namespace RingDualizingEquiv
variable {R : CommRingCat.{u}} [IsNoetherianRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {ω : (derivedFiniteBounded R).FullSubcategory}

/-- The dual object `D(A) ∈ Dᵇ_fg(R)` associated to `A ∈ Dᵇ_fg(R)`. -/
@[expose] noncomputable def dualObj (D : RingDualizingEquiv R ω)
    (A : (derivedFiniteBounded R).FullSubcategory) :
    (derivedFiniteBounded R).FullSubcategory := (D.equiv.functor.obj A).unop

/-- Definitional unfolding of `RingDualizingEquiv.dualObj`. -/
@[grind =] lemma dualObj_def (D : RingDualizingEquiv R ω)
    (A : (derivedFiniteBounded R).FullSubcategory) :
    D.dualObj A = (D.equiv.functor.obj A).unop := rfl

/-- Contravariant action `D(f) : D(B) ⟶ D(A)` of a `RingDualizingEquiv` on `f : A ⟶ B`. -/
@[expose] noncomputable def dualMap (D : RingDualizingEquiv R ω)
    {A B : (derivedFiniteBounded R).FullSubcategory} (f : A ⟶ B) :
    D.dualObj B ⟶ D.dualObj A := (D.equiv.functor.map f).unop

/-- `RingDualizingEquiv.dualMap` preserves identity morphisms. -/
@[simp] lemma dualMap_id (D : RingDualizingEquiv R ω)
    (A : (derivedFiniteBounded R).FullSubcategory) :
    D.dualMap (𝟙 A) = 𝟙 (D.dualObj A) := by simp [dualMap, dualObj]

/-- `RingDualizingEquiv.dualMap` reverses composition of morphisms. -/
@[simp] lemma dualMap_comp (D : RingDualizingEquiv R ω)
    {A B C : (derivedFiniteBounded R).FullSubcategory} (f : A ⟶ B) (g : B ⟶ C) :
    D.dualMap (f ≫ g) = D.dualMap g ≫ D.dualMap f := by simp [dualMap]; rfl

/-- `RingDualizingEquiv.dualMap` is `R`-linear on underlying derived morphisms. -/
@[simp] lemma dualMap_smul (D : RingDualizingEquiv R ω)
    {A B : (derivedFiniteBounded R).FullSubcategory} (r : R) (f : A ⟶ B) :
    (D.dualMap (ObjectProperty.homMk (r • f.hom) : A ⟶ B)).hom = r • (D.dualMap f).hom :=
  D.map_smul r f

/-- Contravariant Grothendieck duality maps any retract `Retract A B` in `Dᵇ_fg(R)` to a retract
`Retract (D.dualObj A) (D.dualObj B)`. -/
@[expose] noncomputable def dualRetract (D : RingDualizingEquiv R ω)
    {A B : (derivedFiniteBounded R).FullSubcategory} (r : Retract A B) :
    Retract (D.dualObj A) (D.dualObj B) where
  i := D.dualMap r.r
  r := D.dualMap r.i
  retract := by rw [← dualMap_comp, r.retract, dualMap_id]

/-- A morphism `f : A ⟶ B` in `Dᵇ_fg(R)` is an isomorphism iff `D.dualMap f` is an isomorphism. -/
@[grind =] theorem isIso_iff_dual (D : RingDualizingEquiv R ω)
    {A B : (derivedFiniteBounded R).FullSubcategory} (f : A ⟶ B) :
    IsIso (D.dualMap f) ↔ IsIso f := by
  change IsIso (D.equiv.functor.map f).unop ↔ IsIso f; rw [isIso_unop_iff]
  exact ⟨fun _ ↦ isIso_of_fully_faithful D.equiv.functor f, fun _ ↦ inferInstance⟩

/-- Contravariant shift compatibility `D.dualObj (B⟦n⟧) ≅ (D.dualObj B)⟦-n⟧` in `Dᵇ_fg(R)`. -/
@[expose] noncomputable def dualObjShiftIso (D : RingDualizingEquiv R ω)
    (B : (derivedFiniteBounded R).FullSubcategory) (n : ℤ) :
    D.dualObj (B⟦n⟧) ≅ (D.dualObj B)⟦-n⟧ :=
  ((D.equiv.functor.commShiftIso n).app B ≪≫
    (CategoryTheory.Pretriangulated.shiftFunctorOpIso _ n (-n) (add_neg_cancel n)).app
      (D.equiv.functor.obj B)).unop.symm

/-- Canonical biduality isomorphism `A ≅ D(D(A))` in `Dᵇ_fg(R)`. -/
@[expose] noncomputable def bidualIso (D : RingDualizingEquiv R ω)
    (A : (derivedFiniteBounded R).FullSubcategory) :
    A ≅ D.dualObj (D.dualObj A) :=
  D.equiv.unitIso.app A ≪≫ (D.selfDualIso.app (D.dualObj A)).unop.symm

/-- Duality identifies `D(ω)` with `R[0]` in `Dᵇ_fg(R)`. -/
@[expose] noncomputable def dualUnitIso (D : RingDualizingEquiv R ω) :
    D.dualObj ω ≅ derivedRingObj R :=
  (D.equiv.functor.mapIso D.unitIso).unop ≪≫ (D.bidualIso (derivedRingObj R)).symm

/-- Contravariant self-adjunction `(A ⟶ D(B)) ≃ (B ⟶ D(A))` in `Dᵇ_fg(R)`. -/
noncomputable def homDualEquiv (D : RingDualizingEquiv R ω)
    (A B : (derivedFiniteBounded R).FullSubcategory) :
    (A ⟶ D.dualObj B) ≃ (B ⟶ D.dualObj A) :=
  (D.equiv.fullyFaithfulFunctor.homEquiv (X := A) (Y := D.dualObj B)).trans
    ((Equiv.ofBijective _ ⟨fun _ _ h ↦ Quiver.Hom.unop_inj h,
      fun f ↦ ⟨f.op, rfl⟩⟩).trans
      (Iso.homCongr (D.bidualIso B).symm (Iso.refl (D.dualObj A))))

/-- Cohomological `RHom_R(-, ω)` compatibility: for any `A ∈ Dᵇ_fg(R)` and `n : ℤ`,
`Hom_{D(R)}(A, ω⟦n⟧) ≃ Hom_{D(R)}(R[0], D(A)⟦n⟧)`. -/
noncomputable def homShiftDualizingEquiv (D : RingDualizingEquiv R ω)
    (A : (derivedFiniteBounded R).FullSubcategory) (n : ℤ) :
    (A.obj ⟶ ω.obj⟦n⟧) ≃ ((derivedRingObj R).obj ⟶ (D.dualObj A).obj⟦n⟧) := by
  let P := derivedFiniteBounded R
  let eω : ω⟦n⟧ ≅ D.dualObj ((derivedRingObj R)⟦-n⟧) :=
    (shiftFunctor _ n).mapIso D.unitIso.symm ≪≫
      eqToIso (by rw [neg_neg]; rfl) ≪≫ (D.dualObjShiftIso (derivedRingObj R) (-n)).symm
  let eShift : ((derivedRingObj R)⟦-n⟧ ⟶ D.dualObj A) ≃
      (derivedRingObj R ⟶ (D.dualObj A)⟦n⟧) :=
    ((shiftEquiv P.FullSubcategory n).fullyFaithfulFunctor.homEquiv).trans
      (Iso.homCongr ((shiftFunctorAdd P.FullSubcategory (-n) n).symm.app _ ≪≫
        eqToIso (by rw [neg_add_cancel]; rfl) ≪≫ (shiftFunctorZero P.FullSubcategory ℤ).app _)
        (Iso.refl _))
  exact (Iso.homCongr (Iso.refl A.obj) ((P.ι.commShiftIso n).symm.app ω)).trans
    ((P.fullyFaithfulι.homEquiv (X := A) (Y := ω⟦n⟧)).symm.trans
      ((Iso.homCongr (Iso.refl A) eω).trans
        ((D.homDualEquiv A ((derivedRingObj R)⟦-n⟧)).trans
          (eShift.trans ((P.fullyFaithfulι.homEquiv
            (X := derivedRingObj R) (Y := (D.dualObj A)⟦n⟧)).trans
            (Iso.homCongr (Iso.refl _) ((P.ι.commShiftIso n).app (D.dualObj A))))))))

/-- The normalizing object `ω` of any ring-level Grothendieck duality equivalence
`D : RingDualizingEquiv R ω` is automatically a ring dualizing complex in `D(ModuleCat.{u} R)`. -/
theorem isRingDualizingComplex (D : RingDualizingEquiv R ω) :
    IsRingDualizingComplex R ω.obj := by
  let P := derivedFiniteBounded R
  refine ⟨D.hasFiniteInjectiveDimension, ⟨ω.property.2, fun n ↦ (ModuleCat.isFG_iff _).1
    (ω.property.1 n)⟩, ?_, fun n hn ↦ ?_⟩
  · let M : ModuleCat.{u} R := ModuleCat.of R R
    have hEndM : Function.Bijective (fun r : R ↦ (r • 𝟙 M : M ⟶ M)) := by
      refine ⟨fun r₁ r₂ hr ↦ by simpa using ConcreteCategory.congr_hom hr (1 : R),
        fun φ ↦ ⟨φ.hom (1 : R), ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_⟩⟩
      change (φ.hom (1 : R)) • x = φ.hom x
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← φ.hom.map_smul, smul_eq_mul, mul_one]
    let ffSingle := (Functor.FullyFaithful.ofFullyFaithful
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0)).homEquiv (X := M) (Y := M)
    let eR : (M ⟶ M) ≃ ((derivedRingObj R) ⟶ (derivedRingObj R)) :=
      ffSingle.trans
        (P.fullyFaithfulι.homEquiv (X := derivedRingObj R) (Y := derivedRingObj R)).symm
    let eDual : ((derivedRingObj R) ⟶ (derivedRingObj R)) ≃
        (D.dualObj (derivedRingObj R) ⟶ D.dualObj (derivedRingObj R)) :=
      (D.equiv.fullyFaithfulFunctor.homEquiv (X := derivedRingObj R) (Y := derivedRingObj R)).trans
        (Equiv.ofBijective _ ⟨fun _ _ h ↦ Quiver.Hom.unop_inj h, fun f ↦ ⟨f.op, rfl⟩⟩)
    let uIso : D.dualObj (derivedRingObj R) ≅ ω := D.unitIso
    let eEnd : (M ⟶ M) ≃ (ω.obj ⟶ ω.obj) :=
      eR.trans (eDual.trans ((Iso.homCongr uIso uIso).trans
        (P.fullyFaithfulι.homEquiv (X := ω) (Y := ω))))
    have hcomp : (fun r : R ↦ (r • 𝟙 ω.obj : ω.obj ⟶ ω.obj)) =
        eEnd ∘ (fun r : R ↦ (r • 𝟙 M : M ⟶ M)) := by
      ext r
      have h1 : (eR (r • 𝟙 M)).hom = r • 𝟙 (derivedRingObj R).obj := by
        have h' : (eR (r • 𝟙 M)).hom =
            (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map (r • 𝟙 M) := rfl
        rw [h', CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]; rfl
      have h2 : (eDual (eR (r • 𝟙 M))).hom = r • 𝟙 (D.dualObj (derivedRingObj R)).obj := by
        have hEq : eR (r • 𝟙 M) =
            ObjectProperty.homMk (r • (𝟙 (derivedRingObj R) : derivedRingObj R ⟶ _).hom) :=
          P.hom_ext h1
        have hd : (eDual (eR (r • 𝟙 M))).hom = (D.dualMap (eR (r • 𝟙 M))).hom := rfl
        rw [hd, hEq, D.dualMap_smul, D.dualMap_id]; rfl
      have h3 : (eEnd (r • 𝟙 M)) =
          uIso.inv.hom ≫ (eDual (eR (r • 𝟙 M))).hom ≫ uIso.hom.hom := rfl
      rw [Function.comp_apply, h3, h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
      have hinv : uIso.inv.hom ≫ uIso.hom.hom = 𝟙 ω.obj := (P.ι.mapIso uIso).inv_hom_id
      rw [hinv]
    exact hcomp ▸ eEnd.bijective.comp hEndM
  · have hSub : Subsingleton ((derivedRingObj R).obj ⟶ (derivedRingObj R).obj⟦n⟧) :=
      subsingleton_hom_singleFunctor_shift_of_projective (ModuleCat.of R R) (ModuleCat.of R R) hn
    let eIso : (D.dualObj ω).obj ≅ (derivedRingObj R).obj := P.ι.mapIso D.dualUnitIso
    let eSh : (D.dualObj ω).obj⟦n⟧ ≅ (derivedRingObj R).obj⟦n⟧ := (shiftFunctor _ n).mapIso eIso
    have hSub' : Subsingleton ((derivedRingObj R).obj ⟶ (D.dualObj ω).obj⟦n⟧) :=
      Equiv.subsingleton (Iso.homCongr (Iso.refl _) eSh)
    exact Equiv.subsingleton (D.homShiftDualizingEquiv ω n)
end RingDualizingEquiv
end RingGrothendieckDualityEquiv
end PaperLib.DerivedCategory
