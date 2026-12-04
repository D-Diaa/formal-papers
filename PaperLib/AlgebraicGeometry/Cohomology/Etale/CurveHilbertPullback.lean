/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.CechPullback
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjectiveLinePicard
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.Exact
public import TauCeti.Topology.Sheaves.InjectiveImage

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.Topology.Sheaves.Cech.DegreeOne
import TauCeti.Topology.Sheaves.Cech.Functoriality
import TauCeti.Topology.Sheaves.Cech.LocallyZero
import TauCeti.Topology.Sheaves.Cohomology.Pullback

/-! # Pullback-Functorial Étale Hilbert 90

Constructs transparent degree-`1` Čech-to-sheaf and Picard-to-Čech cohomology isomorphisms
(`cechOneAddEquivSheafH1`, `picAddEquivCechOneUnits`) and proves their contravariant pullback
naturality along arbitrary scheme morphisms, yielding pullback-functorial étale Hilbert 90
`etaleH1GmEquivPic : H¹_ét(X, 𝔾_m) ≃+ Pic(X)` (`etaleH1GmEquivPic_pullback`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory TauCeti.Topology
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Pullback-Natural Degree-`1` Čech-to-Sheaf Isomorphism -/

section CechToSheafH1

/-- The image inclusion `im(I → Q) ↪ Q` induces an isomorphism on degree-`0` Čech cohomology for
every sheaf of abelian groups `F` on a topological space `X`. -/
theorem isIso_cechZero_injectiveImage {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    IsIso ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) := by
  let S₂ := ShortComplex.cokernelSequence (Limits.image.ι (cokernel.π (Injective.ι F)).hom)
  have hS₂ (U : PointOpenCover X) : (S₂.map (cechComplexFunctor U.opens)).ShortExact :=
    shortExact_map_cechComplexFunctor _ _ fun _ _ ↦
      (TauCeti.cokernelSequence_shortExact _).map_of_exact _
  have hloc : IsZero ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).obj S₂.X₃) :=
    isZero_cechCohomology_zero_obj_of_locally_eq_zero S₂.X₃ fun W s x hx ↦ by
      obtain ⟨q, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (S₂.g.app (op W))).mp inferInstance s
      obtain ⟨V, -, hxV, hVW, t, ht⟩ := TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
        (fun _ _ V _ x hx ↦ ⟨V, trivial, hx, le_rfl⟩) (cokernel.π (Injective.ι F))
        (Set.mem_univ W) q x hx
      refine ⟨V, hVW, hxV, ?_⟩
      rw [← NatTrans.naturality_apply]
      have hcomp : (cokernel.π (Injective.ι F)).hom ≫ S₂.g = 0 := by
        rw [← Limits.image.fac (cokernel.π (Injective.ι F)).hom]
        dsimp only [S₂, ShortComplex.cokernelSequence]
        rw [Category.assoc, cokernel.condition, comp_zero]; rfl
      exact (congrArg (S₂.g.app (op V)) ht).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op V)) t)
  have _ : Mono ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map S₂.f) :=
    mono_cechCohomology_map_zero PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hS₂
  have _ : Epi ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map S₂.f) :=
    (ShortComplex.exact_iff_epi _ (hloc.eq_zero_of_tgt _)).mp
      (cechCohomology_exact₂ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hS₂ 0)
  exact isIso_of_mono_of_epi ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map S₂.f)

/-- The injective-image presheaf sequence `0 ⟶ F ⟶ I ⟶ im(I → Q) ⟶ 0` stays short exact on Čech
complexes of every point-neighborhood cover `U`. -/
theorem cechInjectiveImage_shortExact {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : PointOpenCover X) :
    (F.injectiveImageSequence.map (cechComplexFunctor U.opens)).ShortExact :=
  shortExact_map_cechComplexFunctor _ _ fun _ _ ↦ F.injectiveImageSequence_map_shortExact _

/-- The degree-`0` to degree-`1` connecting map `Q(X) →+ ČH¹(X, F)` from the injective embedding
of `F` into `I` is surjective with kernel `im(I(X) → Q(X))`. -/
theorem cechCokernelMap_surjective_and_ker {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    have _ := isIso_cechZero_injectiveImage F
    let φ := ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫
      inv ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
        (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) ≫
      cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImage_shortExact F) 0).hom
    Function.Surjective φ ∧ φ.ker = ((cokernel.π (Injective.ι F)).hom.app (op ⊤)).hom.range := by
  have _ := isIso_cechZero_injectiveImage F
  constructor
  · have hI0 : IsZero ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj
        (Injective.under F).obj) := by
      rw [IsZero.iff_id_eq_zero]; apply cechCohomology_obj_hom_ext; intro U
      exact (exactAt_cechComplexFunctor_obj_obj_of_injective U.opens
        (Injective.under F) 0).isZero_homology.eq_of_src _ _
    have hepi : Epi (cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImage_shortExact F) 0) :=
      (ShortComplex.exact_iff_epi _ (hI0.eq_zero_of_tgt _)).mp
        (cechCohomology_exact₁ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (cechInjectiveImage_shortExact F) 0)
    rw [← AddCommGrpCat.epi_iff_surjective]
    exact epi_comp' inferInstance (epi_comp' inferInstance hepi)
  · let eGQ := asIso ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (Limits.image.ι (cokernel.π (Injective.ι F)).hom))
    let S := ShortComplex.mk
      ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map F.injectiveImageSequence.g)
      (cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImage_shortExact F) 0)
      (cechCohomology_comp_δ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImage_shortExact F) 0)
    have hex : S.Exact := cechCohomology_exact₃ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImage_shortExact F) 0
    have hnat : ((cokernel.π (Injective.ι F)).hom.app (op ⊤)) ≫
        (cechCohomologyZeroIso (cokernel (Injective.ι F))).hom =
        (cechCohomologyZeroIso (Injective.under F)).hom ≫
          (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
            F.injectiveImageSequence.g ≫ eGQ.hom := by
      rw [TauCeti.Topology.cechCohomologyZeroIso_hom_naturality]
      change _ ≫ (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map _ =
        _ ≫ (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map _ ≫
          (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map _
      rw [← Functor.map_comp]; congr 2
      exact (Limits.image.fac (cokernel.π (Injective.ι F)).hom).symm
    ext q; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change (cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImage_shortExact F) 0).hom (eGQ.inv.hom
        ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom.hom q)) = 0 ↔ _
    refine ⟨fun hq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff S).mp hex _ hq
      refine ⟨(cechCohomologyZeroIso (Injective.under F)).inv.hom a,
        (AddCommGrpCat.mono_iff_injective (cechCohomologyZeroIso (cokernel (Injective.ι F))).hom).mp
          inferInstance ?_⟩
      have h1 := ConcreteCategory.congr_hom hnat
        ((cechCohomologyZeroIso (Injective.under F)).inv.hom a)
      simp only [ConcreteCategory.comp_apply] at h1
      rw [h1, show (cechCohomologyZeroIso (Injective.under F)).hom.hom
          ((cechCohomologyZeroIso (Injective.under F)).inv.hom a) = a from
          ConcreteCategory.congr_hom (cechCohomologyZeroIso (Injective.under F)).inv_hom_id a, ha]
      exact ConcreteCategory.congr_hom eGQ.inv_hom_id _
    · subst hs; have h1 := ConcreteCategory.congr_hom hnat s
      simp only [ConcreteCategory.comp_apply] at h1
      rw [h1, show eGQ.inv.hom (eGQ.hom.hom _) = _ from
        ConcreteCategory.congr_hom eGQ.hom_inv_id _]
      exact ConcreteCategory.congr_hom S.zero
        ((cechCohomologyZeroIso (Injective.under F)).hom.hom s)

/-- The sheaf-cohomology connecting map `Q(X) →+ H¹(X, F)` from the injective embedding of `F`
into `I` is surjective with kernel `im(I(X) → Q(X))`. -/
theorem sheafCokernelMap_surjective_and_ker {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    let ψ := (Sheaf.H.δ (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl).comp
      (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm.toAddMonoidHom
    Function.Surjective ψ ∧ ψ.ker = ((cokernel.π (Injective.ι F)).hom.app (op ⊤)).hom.range := by
  constructor
  · intro c
    have _ : Subsingleton ((Injective.under F).H 1) := Subsingleton.intro fun x y ↦
      (Abelian.Ext.eq_zero_of_injective x).trans (Abelian.Ext.eq_zero_of_injective y).symm
    obtain ⟨q, hq⟩ := Sheaf.H.longSequence_exact₁ (TauCeti.injectiveCokernelSequence_shortExact F)
      c (Subsingleton.elim _ _) rfl
    exact ⟨Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop q, by
      simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply] using hq⟩
  · ext q; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change Sheaf.H.δ (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl
        ((Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm q) = 0 ↔ _
    refine ⟨fun hq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₃ (TauCeti.injectiveCokernelSequence_shortExact F)
        ((Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm q) rfl hq
      exact ⟨Sheaf.H.equiv₀ (Injective.under F) isTerminalTop a, by
        rw [Sheaf.H.equiv₀_naturality isTerminalTop (cokernel.π (Injective.ι F)) a, ha,
          AddEquiv.apply_symm_apply]⟩
    · subst hs; let a := (Sheaf.H.equiv₀ (Injective.under F) isTerminalTop).symm s
      have ha : (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm
          ((cokernel.π (Injective.ι F)).hom.app (op ⊤) s) =
          Sheaf.H.map (cokernel.π (Injective.ι F)) 0 a :=
        (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).injective <| by
          rw [AddEquiv.apply_symm_apply, ← Sheaf.H.equiv₀_naturality isTerminalTop]
          exact congrArg ((cokernel.π (Injective.ι F)).hom.app (op ⊤))
            ((Sheaf.H.equiv₀ (Injective.under F) isTerminalTop).apply_symm_apply s).symm
      rw [ha]; exact congr($((Sheaf.H.longSequence_exact
        (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl).zero 1) a)

/-- Transparent degree-`1` Čech-to-sheaf cohomology isomorphism `ČH¹(X, F) ≃+ H¹(X, F)`. -/
@[expose] def cechOneAddEquivSheafH1 (X : TopCat.{u})
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj F.obj : Type u) ≃+ F.H 1 :=
  have _ := isIso_cechZero_injectiveImage F
  ((QuotientAddGroup.quotientKerEquivOfSurjective
      ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫
        inv ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
          (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) ≫
        cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (cechInjectiveImage_shortExact F) 0).hom
      (cechCokernelMap_surjective_and_ker F).1).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq
      ((cechCokernelMap_surjective_and_ker F).2.trans
        (sheafCokernelMap_surjective_and_ker F).2.symm))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      ((Sheaf.H.δ (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl).comp
        (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm.toAddMonoidHom)
      (sheafCokernelMap_surjective_and_ker F).1)

private lemma cechOneAddEquivSheafH1_apply_cokernel {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (q : (cokernel (Injective.ι F)).obj.obj (op ⊤)) :
    have _ := isIso_cechZero_injectiveImage F
    cechOneAddEquivSheafH1 X F (((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫
      inv ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
        (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) ≫
      cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImage_shortExact F) 0).hom q) =
      Sheaf.H.δ (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl
        ((Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm q) := by
  have _ := isIso_cechZero_injectiveImage F
  let φ := ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫
    inv ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) ≫
    cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImage_shortExact F) 0).hom
  dsimp only [cechOneAddEquivSheafH1, AddEquiv.trans_apply]
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective φ
      (cechCokernelMap_surjective_and_ker F).1).symm (φ q) = QuotientAddGroup.mk q :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ
      (cechCokernelMap_surjective_and_ker F).1).injective
      (by rw [AddEquiv.apply_symm_apply]; rfl)
  change (QuotientAddGroup.quotientKerEquivOfSurjective _ _)
      ((QuotientAddGroup.quotientAddEquivOfEq _)
        ((QuotientAddGroup.quotientKerEquivOfSurjective φ _).symm (φ q))) = _
  rw [h1, QuotientAddGroup.quotientAddEquivOfEq_mk]; rfl

private lemma cechCohomologyPullback_comp_δ {X Y : TopCat.{u}} (f : X ⟶ Y)
    {SY : ShortComplex ((Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{u})}
    {SX : ShortComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})}
    (hSY : ∀ U : PointOpenCover Y, (SY.map (cechComplexFunctor U.opens)).ShortExact)
    (hSX : ∀ V : PointOpenCover X, (SX.map (cechComplexFunctor V.opens)).ShortExact)
    (hSX_cov : ∀ {ι : Type u} (W : ι → Opens X), (SX.map (cechComplexFunctor W)).ShortExact)
    (α₁ : SY.X₁ ⟶ (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj SX.X₁)
    (α₂ : SY.X₂ ⟶ (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj SX.X₂)
    (α₃ : SY.X₃ ⟶ (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj SX.X₃)
    (h12 : SY.f ≫ α₂ = α₁ ≫ (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map SX.f)
    (h23 : SY.g ≫ α₃ = α₂ ≫ (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map SX.g) :
    cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSY 0 ≫
        f.cechCohomologyPullback 1 α₁ =
      f.cechCohomologyPullback 0 α₃ ≫
        cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSX 0 := by
  apply cechCohomology_obj_hom_ext; intro U
  have hrel : (ComplexShape.up ℕ).Rel 0 1 := by simp
  rw [← toCechCohomology_opens AddCommGrpCat.{u} 0 U]
  have hι : (toCechCohomology AddCommGrpCat.{u} 0 U.opens U.isOpenCover).app SY.X₃ ≫
      cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSY 0 =
      (hSY U).δ 0 1 hrel ≫
        (toCechCohomology AddCommGrpCat.{u} 1 U.opens U.isOpenCover).app SY.X₁ := by
    rw [toCechCohomology_opens, toCechCohomology_opens]
    exact cechCohomologyι_app_δ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSY 0 U
  let W : Y → Opens X := fun i ↦ (Opens.map f).obj (U.opens i)
  have hW : IsOpenCover W := U.isOpenCover.comap f.hom
  obtain ⟨V, ⟨φ⟩⟩ := PointOpenCover.exists_refinement W hW
  let Φ_pb : SY.map (cechComplexFunctor U.opens) ⟶ SX.map (cechComplexFunctor W) :=
    { τ₁ := f.cechComplexPullback U.opens α₁, τ₂ := f.cechComplexPullback U.opens α₂
      τ₃ := f.cechComplexPullback U.opens α₃
      comm₁₂ := (f.cechComplexPullback_naturality U.opens α₁ α₂ SY.f SX.f h12).symm
      comm₂₃ := (f.cechComplexPullback_naturality U.opens α₂ α₃ SY.g SX.g h23).symm }
  let Φ_ref : SX.map (cechComplexFunctor W) ⟶ SX.map (cechComplexFunctor V.opens) :=
    { τ₁ := cechComplexMap SX.X₁ φ, τ₂ := cechComplexMap SX.X₂ φ, τ₃ := cechComplexMap SX.X₃ φ
      comm₁₂ := (cechComplexMap_naturality SX.X₁ SX.f φ).symm
      comm₂₃ := (cechComplexMap_naturality SX.X₂ SX.g φ).symm }
  have hδ1 := HomologicalComplex.HomologySequence.δ_naturality Φ_pb (hSY U) (hSX_cov W) 0 1 hrel
  have hδ2 := HomologicalComplex.HomologySequence.δ_naturality Φ_ref (hSX_cov W) (hSX V) 0 1 hrel
  have htoW (k : ℕ) (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
      (toCechCohomology AddCommGrpCat.{u} k W hW).app P =
        HomologicalComplex.homologyMap (cechComplexMap P φ) k ≫
          (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) k V).app P := by
    have hq := NatTrans.congr_app (toCechCohomology_eq AddCommGrpCat.{u} k W hW V φ) P
    exact hq.trans (cechComplexHomologyMap_app AddCommGrpCat.{u} k φ P =≫ _)
  have hιV : (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 0 V).app SX.X₃ ≫
      cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSX 0 =
      (hSX V).δ 0 1 hrel ≫
        (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1 V).app SX.X₁ :=
    cechCohomologyι_app_δ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSX 0 V
  have h1 : (toCechCohomology AddCommGrpCat.{u} 0 U.opens U.isOpenCover).app SY.X₃ ≫
      cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSY 0 ≫
      f.cechCohomologyPullback 1 α₁ =
      ((hSY U).δ 0 1 hrel ≫ HomologicalComplex.homologyMap Φ_pb.τ₁ 1) ≫
        (toCechCohomology AddCommGrpCat.{u} 1 W hW).app SX.X₁ := by
    rw [← Category.assoc, hι, Category.assoc,
      f.toCechCohomology_app_comp_cechCohomologyPullback 1 α₁ U.opens U.isOpenCover,
      ← Category.assoc]
  have h2 : ((hSY U).δ 0 1 hrel ≫ HomologicalComplex.homologyMap Φ_pb.τ₁ 1) ≫
      (toCechCohomology AddCommGrpCat.{u} 1 W hW).app SX.X₁ =
      HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫
        ((hSX_cov W).δ 0 1 hrel ≫ HomologicalComplex.homologyMap Φ_ref.τ₁ 1) ≫
        (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1 V).app SX.X₁ := by
    rw [hδ1, htoW 1 SX.X₁]
    exact (Category.assoc _ _ _).trans
      (HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫= (Category.assoc _ _ _).symm)
  have h3 : HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫
      ((hSX_cov W).δ 0 1 hrel ≫ HomologicalComplex.homologyMap Φ_ref.τ₁ 1) ≫
      (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1 V).app SX.X₁ =
      HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫ HomologicalComplex.homologyMap Φ_ref.τ₃ 0 ≫
        (hSX V).δ 0 1 hrel ≫
        (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1 V).app SX.X₁ := by
    rw [hδ2]
    exact HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫= Category.assoc _ _ _
  have h4 : HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫ HomologicalComplex.homologyMap Φ_ref.τ₃ 0 ≫
      (hSX V).δ 0 1 hrel ≫
      (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1 V).app SX.X₁ =
      (toCechCohomology AddCommGrpCat.{u} 0 U.opens U.isOpenCover).app SY.X₃ ≫
        f.cechCohomologyPullback 0 α₃ ≫
        cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hSX 0 := by
    rw [← hιV]
    refine (HomologicalComplex.homologyMap Φ_pb.τ₃ 0 ≫= (Category.assoc _ _ _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← htoW 0 SX.X₃, ← f.toCechCohomology_app_comp_cechCohomologyPullback 0 α₃ U.opens
      U.isOpenCover, Category.assoc]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Pullback naturality of `cechOneAddEquivSheafH1` along any continuous map `f : X ⟶ Y` and
sheaf morphism `α : G ⟶ f_* F`. -/
theorem cechOneAddEquivSheafH1_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (α : G ⟶ ((Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F)
    (x : (TauCeti.Topology.cechCohomology Y AddCommGrpCat.{u} 1).obj G.obj) :
    cechOneAddEquivSheafH1 X F ((f.cechCohomologyPullback 1 α.hom).hom x) =
      Sheaf.H.map ((((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).homEquiv G F).symm α) 1
        (f.cohomologyPullback G 1 (cechOneAddEquivSheafH1 Y G x)) := by
  let push := (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let pull := (Opens.map f).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let adj := (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have _ : Injective (push.obj (Injective.under F)) :=
    ⟨fun {A B} g i _ ↦ ⟨adj.homEquiv _ _ (Injective.factorThru ((adj.homEquiv _ _).symm g)
      (pull.map i)), by
      rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]⟩⟩
  let β : Injective.under G ⟶ push.obj (Injective.under F) :=
    Injective.factorThru (α ≫ push.map (Injective.ι F)) (Injective.ι G)
  have hβ : Injective.ι G ≫ β = α ≫ push.map (Injective.ι F) :=
    Injective.comp_factorThru _ _
  let γ : cokernel (Injective.ι G) ⟶ push.obj (cokernel (Injective.ι F)) :=
    cokernel.desc (Injective.ι G) (β ≫ push.map (cokernel.π (Injective.ι F))) (by
      rw [← Category.assoc, hβ, Category.assoc, ← push.map_comp, cokernel.condition, push.map_zero,
        comp_zero])
  have hγ : cokernel.π (Injective.ι G) ≫ γ = β ≫ push.map (cokernel.π (Injective.ι F)) :=
    cokernel.π_desc _ _ _
  let fP := TopCat.Presheaf.pushforward AddCommGrpCat.{u} f
  let αH : G.obj ⟶ fP.obj F.obj := α.hom
  let βH : (Injective.under G).obj ⟶ fP.obj (Injective.under F).obj := β.hom
  let γH : (cokernel (Injective.ι G)).obj ⟶ fP.obj (cokernel (Injective.ι F)).obj := γ.hom
  have hsq_im : (cokernel.π (Injective.ι G)).hom ≫ γH =
      βH ≫ fP.map (cokernel.π (Injective.ι F)).hom := congrArg (fun k ↦ k.hom) hγ
  have _ (U : (Opens Y)ᵒᵖ) :
      Mono ((fP.map (Limits.image.ι (cokernel.π (Injective.ι F)).hom)).app U) :=
    inferInstanceAs (Mono ((Limits.image.ι (cokernel.π (Injective.ι F)).hom).app _))
  have _ : Mono (fP.map (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) :=
    NatTrans.mono_of_mono_app _
  let sq : CommSq (βH ≫ fP.map (factorThruImage (cokernel.π (Injective.ι F)).hom))
      (factorThruImage (cokernel.π (Injective.ι G)).hom)
      (fP.map (Limits.image.ι (cokernel.π (Injective.ι F)).hom))
      (Limits.image.ι (cokernel.π (Injective.ι G)).hom ≫ γH) :=
    ⟨by rw [Category.assoc, ← fP.map_comp, Limits.image.fac, ← Category.assoc,
          Limits.image.fac, hsq_im]⟩
  let γ_im : G.injectiveImageSequence.X₃ ⟶ fP.obj F.injectiveImageSequence.X₃ := sq.lift
  have hγ_im_ι : γ_im ≫ fP.map (Limits.image.ι (cokernel.π (Injective.ι F)).hom) =
      Limits.image.ι (cokernel.π (Injective.ι G)).hom ≫ γH := sq.fac_right
  have hγ_im_fac : G.injectiveImageSequence.g ≫ γ_im =
      βH ≫ fP.map F.injectiveImageSequence.g := sq.fac_left
  have _ := isIso_cechZero_injectiveImage G; have _ := isIso_cechZero_injectiveImage F
  obtain ⟨q, rfl⟩ := (cechCokernelMap_surjective_and_ker G).1 x
  rw [cechOneAddEquivSheafH1_apply_cokernel]
  have hLHS : (f.cechCohomologyPullback 1 αH).hom
      (((cechCohomologyZeroIso (cokernel (Injective.ι G))).hom ≫
        inv ((TauCeti.Topology.cechCohomology Y AddCommGrpCat.{u} 0).map
          (Limits.image.ι (cokernel.π (Injective.ι G)).hom)) ≫
        cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (cechInjectiveImage_shortExact G) 0).hom q) =
      ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫
        inv ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
          (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) ≫
        cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (cechInjectiveImage_shortExact F) 0).hom (γH.app (op ⊤) q) := by
    let eG := asIso ((TauCeti.Topology.cechCohomology Y AddCommGrpCat.{u} 0).map
      (Limits.image.ι (cokernel.π (Injective.ι G)).hom))
    let eF := asIso ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (Limits.image.ι (cokernel.π (Injective.ι F)).hom))
    have h0 : (cechCohomologyZeroIso (cokernel (Injective.ι G))).hom ≫
        f.cechCohomologyPullback 0 γH =
        γH.app (op ⊤) ≫ (cechCohomologyZeroIso (cokernel (Injective.ι F))).hom := by
      let UG : PointOpenCover Y := ⟨fun _ ↦ ⊤, fun _ ↦ trivial⟩
      let W : Y → Opens X := fun i ↦ (Opens.map f).obj (UG.opens i)
      have hW : IsOpenCover W := UG.isOpenCover.comap f.hom
      obtain ⟨VF, ⟨φ⟩⟩ := PointOpenCover.exists_refinement W hW
      have htoW : (toCechCohomology AddCommGrpCat.{u} 0 W hW).app (cokernel (Injective.ι F)).obj =
          HomologicalComplex.homologyMap (cechComplexMap (cokernel (Injective.ι F)).obj φ) 0 ≫
            (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 0 VF).app
              (cokernel (Injective.ι F)).obj :=
        (NatTrans.congr_app (toCechCohomology_eq AddCommGrpCat.{u} 0 W hW VF φ)
          (cokernel (Injective.ι F)).obj).trans
          (cechComplexHomologyMap_app AddCommGrpCat.{u} 0 φ _ =≫ _)
      have hcomp1 : HomologicalComplex.homologyMap
          (cechAugmentation UG.opens isTerminalTop (cokernel (Injective.ι G)).obj ≫
            f.cechComplexPullback UG.opens γH) 0 =
          HomologicalComplex.homologyMap
            ((CochainComplex.single₀ AddCommGrpCat.{u}).map (γH.app (op ⊤))) 0 ≫
          HomologicalComplex.homologyMap
            (cechAugmentation W isTerminalTop (cokernel (Injective.ι F)).obj) 0 := by
        rw [f.cechAugmentation_comp_cechComplexPullback UG.opens γH]
        exact HomologicalComplex.homologyMap_comp _ _ 0
      have hW_assoc : (HomologicalComplex.homologyMap
            ((CochainComplex.single₀ AddCommGrpCat.{u}).map (γH.app (op ⊤))) 0 ≫
          HomologicalComplex.homologyMap
            (cechAugmentation W isTerminalTop (cokernel (Injective.ι F)).obj) 0) ≫
          (toCechCohomology AddCommGrpCat.{u} 0 W hW).app (cokernel (Injective.ι F)).obj =
          HomologicalComplex.homologyMap
            ((CochainComplex.single₀ AddCommGrpCat.{u}).map (γH.app (op ⊤))) 0 ≫
          (HomologicalComplex.homologyMap
            (cechAugmentation W isTerminalTop (cokernel (Injective.ι F)).obj) 0 ≫
          (toCechCohomology AddCommGrpCat.{u} 0 W hW).app (cokernel (Injective.ι F)).obj) :=
        Category.assoc _ _ _
      have hcomp2 : HomologicalComplex.homologyMap
            (cechAugmentation W isTerminalTop (cokernel (Injective.ι F)).obj) 0 ≫
          HomologicalComplex.homologyMap (cechComplexMap (cokernel (Injective.ι F)).obj φ) 0 =
          HomologicalComplex.homologyMap
            (cechAugmentation VF.opens isTerminalTop (cokernel (Injective.ι F)).obj) 0 := by
        rw [← HomologicalComplex.homologyMap_comp,
          cechAugmentation_comp_cechComplexMap isTerminalTop (cokernel (Injective.ι F)).obj φ]
      rw [cechCohomologyZeroIso_hom (cokernel (Injective.ι G)) UG,
        cechCohomologyZeroIso_hom (cokernel (Injective.ι F)) VF,
        ← toCechCohomology_opens AddCommGrpCat.{u} 0 UG, Category.assoc, Category.assoc,
        f.toCechCohomology_app_comp_cechCohomologyPullback 0 γH UG.opens UG.isOpenCover,
        ← Category.assoc (HomologicalComplex.homologyMap _ 0),
        ← HomologicalComplex.homologyMap_comp, hcomp1, hW_assoc, htoW]
      refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomp2)))).trans ?_
      exact HomologicalComplex.singleObjHomologySelfIso_inv_naturality_assoc (ComplexShape.up ℕ) 0
        (γH.app (op ⊤)) _
    have him0 : eG.inv ≫ f.cechCohomologyPullback 0 γ_im =
        f.cechCohomologyPullback 0 γH ≫ eF.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (f.cechCohomologyPullback_naturality 0 γ_im γH
        (Limits.image.ι (cokernel.π (Injective.ι G)).hom)
        (Limits.image.ι (cokernel.π (Injective.ι F)).hom) hγ_im_ι.symm).symm
    have hδ := cechCohomologyPullback_comp_δ f (cechInjectiveImage_shortExact G)
      (cechInjectiveImage_shortExact F) (fun W ↦ shortExact_map_cechComplexFunctor _ _ fun _ _ ↦
        F.injectiveImageSequence_map_shortExact _) αH βH γ_im
      (congrArg (fun k ↦ k.hom) hβ) hγ_im_fac
    have htot : ((cechCohomologyZeroIso (cokernel (Injective.ι G))).hom ≫ eG.inv ≫
        cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (cechInjectiveImage_shortExact G) 0) ≫ f.cechCohomologyPullback 1 αH =
        γH.app (op ⊤) ≫ ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫ eF.inv ≫
          cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
            (cechInjectiveImage_shortExact F) 0) := by
      rw [Category.assoc, Category.assoc, hδ, ← Category.assoc eG.inv, him0, Category.assoc,
        ← Category.assoc _ (f.cechCohomologyPullback 0 γH), h0]
      exact Category.assoc _ _ _
    exact ConcreteCategory.congr_hom htot q
  rw [hLHS]
  refine (cechOneAddEquivSheafH1_apply_cokernel F ((γH.app (op ⊤)).hom q)).trans ?_
  let Φ : (TauCeti.injectiveCokernelSequence G).map pull ⟶ TauCeti.injectiveCokernelSequence F :=
    { τ₁ := (adj.homEquiv _ _).symm α, τ₂ := (adj.homEquiv _ _).symm β
      τ₃ := (adj.homEquiv _ _).symm γ
      comm₁₂ := (adj.homEquiv _ _).injective (by
        dsimp only [ShortComplex.map_f, pull]
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact hβ.symm)
      comm₂₃ := (adj.homEquiv _ _).injective (by
        dsimp only [ShortComplex.map_g, pull]
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact hγ.symm) }
  rw [f.cohomologyPullback_δ (TauCeti.injectiveCokernelSequence_shortExact G) rfl,
    ← Sheaf.H.δ_naturality 0 1 rfl
      ((TauCeti.injectiveCokernelSequence_shortExact G).map_of_exact pull)
      (TauCeti.injectiveCokernelSequence_shortExact F) Φ]
  congr 1
  apply (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).injective
  refine ((Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).apply_symm_apply _).trans ?_
  symm
  refine (Sheaf.H.equiv₀_naturality isTerminalTop Φ.τ₃ _).symm.trans ?_
  refine (congrArg (Φ.τ₃.hom.app (op ⊤)).hom
    ((f.cohomologyPullback_zero (cokernel (Injective.ι G)) _).trans
      (congrArg ((adj.unit.app (cokernel (Injective.ι G))).hom.app (op ⊤)).hom
        ((Sheaf.H.equiv₀ (cokernel (Injective.ι G)) isTerminalTop).apply_symm_apply q)))).trans ?_
  have hunit := congrArg (fun η ↦ η.hom.app (op ⊤) q) ((adj.homEquiv _ _).apply_symm_apply γ)
  rw [Adjunction.homEquiv_unit] at hunit; exact hunit

end CechToSheafH1

/-! ### Section 2: Pullback-Natural Picard-to-Čech and Étale Hilbert 90 Isomorphisms -/

section PicToEtaleH1

private def evAddCommGrpHom {A B : AddCommGrpCat.{u}} (x : A) : (A ⟶ B) →+ B :=
  ⟨⟨fun f ↦ f.hom x, rfl⟩, fun _ _ ↦ rfl⟩

private lemma addCommGrpPi_ext {α : Type u} {F : α → AddCommGrpCat.{u}}
    {x y : (∏ᶜ F : AddCommGrpCat.{u})}
    (h : ∀ a : α, (Pi.π F a).hom x = (Pi.π F a).hom y) : x = y := by
  let zHom (z : (∏ᶜ F : AddCommGrpCat.{u})) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ∏ᶜ F :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • z
        map_zero' := zero_smul ℤ z
        map_add' := fun m n ↦ add_smul m.down n.down z }
  have hz : zHom x = zHom y := Pi.hom_ext _ _ fun a ↦ by
    ext ⟨n⟩; change (Pi.π F a).hom (n • x) = (Pi.π F a).hom (n • y)
    rw [map_zsmul, map_zsmul, h a]
  simpa [zHom] using ConcreteCategory.congr_hom hz ⟨1⟩

private abbrev cechTerm {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) (n : ℕ)
    (k : Fin (n + 1) → ι) : AddCommGrpCat.{u} :=
  X.additiveUnitSheaf.obj.obj (op (∏ᶜ fun m : Fin (n + 1) ↦ U (k m)))

private def cechXIso {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) (n : ℕ) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n ≅ ∏ᶜ (cechTerm U n) := Iso.refl _

private def cechπ {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) (n : ℕ)
    (k : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n ⟶ cechTerm U n k :=
  (cechXIso U n).hom ≫ Pi.π (cechTerm U n) k

private lemma cechX_ext {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) {n : ℕ}
    {x y : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n : Type u)}
    (h : ∀ k : Fin (n + 1) → ι, (cechπ U n k).hom x = (cechπ U n k).hom y) : x = y :=
  addCommGrpPi_ext h

private lemma cechD_comp_π {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) (n : ℕ)
    (k : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).d n (n + 1) ≫ cechπ U (n + 1) k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        (cechπ U n (k ∘ m.succAbove) ≫ X.additiveUnitSheaf.obj.map
          (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op) :=
  (_ ≫= Category.id_comp _).trans <|
    (cechComplexFunctor_obj_d_comp_π U X.additiveUnitSheaf.obj n k).trans <|
      Finset.sum_congr rfl fun _ _ ↦
        congrArg _ (Category.id_comp (obj := AddCommGrpCat.{u}) _).symm

private lemma ofMul_resUnits_toMul {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (z : (X.additiveUnitSheaf.obj.obj (op U) : Type u)) :
    Additive.ofMul (Scheme.resUnits h (Additive.toMul z)) =
      (X.additiveUnitSheaf.obj.map (homOfLE h).op).hom z := by
  rw [Scheme.resUnits_def]; rfl

private lemma ofMul_resUnits {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (u : Γ(X, U)ˣ) :
    Additive.ofMul (Scheme.resUnits h u) =
      (X.additiveUnitSheaf.obj.map (homOfLE h).op).hom (Additive.ofMul u) := by
  rw [Scheme.resUnits_def]; rfl

private lemma pi_fin_two_le {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) (k : Fin 2 → ι) :
    (∏ᶜ fun j : Fin 2 ↦ U (k j)) ≤ U (k 0) ⊓ U (k 1) :=
  le_inf (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0)) (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 1))

private lemma le_pi_pair {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) (i j : ι) :
    U i ⊓ U j ≤ ∏ᶜ fun m : Fin 2 ↦ U (![i, j] m) :=
  leOfHom (Pi.lift (Fin.cases (homOfLE inf_le_left)
    (Fin.cases (homOfLE inf_le_right) fun m ↦ Fin.elim0 m)))

private lemma addUnit_map_comp_apply {X : Scheme.{u}} {V₁ V₂ V₃ : X.Opens} (f : V₁ ⟶ V₂)
    (g : V₂ ⟶ V₃) (h : V₁ ⟶ V₃) (x : X.additiveUnitSheaf.obj.obj (op V₃)) :
    (X.additiveUnitSheaf.obj.map f.op).hom ((X.additiveUnitSheaf.obj.map g.op).hom x) =
      (X.additiveUnitSheaf.obj.map h.op).hom x :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans <|
    (ConcreteCategory.congr_hom (X.additiveUnitSheaf.obj.map_comp g.op f.op).symm x).trans
      (by rw [← op_comp, show f ≫ g = h from Subsingleton.elim _ _])

private lemma addUnit_map_ofMul_resUnits {X : Scheme.{u}} {U V W : X.Opens} (h1 : W ≤ V)
    (h2 : V ≤ U) (u : Γ(X, U)ˣ) :
    (X.additiveUnitSheaf.obj.map (homOfLE h1).op).hom (Additive.ofMul (Scheme.resUnits h2 u)) =
      (X.additiveUnitSheaf.obj.map (homOfLE (h1.trans h2)).op).hom (Additive.ofMul u) :=
  (congrArg (X.additiveUnitSheaf.obj.map (homOfLE h1).op).hom (ofMul_resUnits h2 u)).trans
    (addUnit_map_comp_apply (homOfLE h1) (homOfLE h2) (homOfLE (h1.trans h2)) _)

/-- Cochain-level map sending a multiplicative Čech `1`-cocycle on `U` to a `1`-cochain in
`Č¹(U, 𝒪_X^×)`. -/
@[expose] def unitCocycleToCechOne {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) :
    Additive (UnitOneCocycle U) →+
      (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X 1 : Type u) :=
  (Pi.lift fun k : Fin 2 → ι ↦
    AddCommGrpCat.ofHom
      ({ toFun := fun g : Additive (UnitOneCocycle U) ↦ Additive.ofMul (g.toMul.1 (k 0) (k 1))
         map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        Additive (UnitOneCocycle U) →+ X.additiveUnitSheaf.obj.obj (op (U (k 0) ⊓ U (k 1)))) ≫
      X.additiveUnitSheaf.obj.map (homOfLE (le_inf
        (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0))
        (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 1)))).op).hom

private lemma cechπ_unitCocycleToCechOne {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (k : Fin 2 → ι) (g : Additive (UnitOneCocycle U)) :
    (cechπ U 1 k).hom (unitCocycleToCechOne U g) =
      (X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op).hom
        (Additive.ofMul (g.toMul.1 (k 0) (k 1))) := by
  let fn : ∀ k' : Fin 2 → ι, AddCommGrpCat.of (Additive (UnitOneCocycle U)) ⟶ cechTerm U 1 k' :=
    fun k' ↦ AddCommGrpCat.ofHom
      ({ toFun := fun g' : Additive (UnitOneCocycle U) ↦ Additive.ofMul (g'.toMul.1 (k' 0) (k' 1))
         map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        Additive (UnitOneCocycle U) →+ X.additiveUnitSheaf.obj.obj (op (U (k' 0) ⊓ U (k' 1)))) ≫
      X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k')).op
  have h : Pi.lift fn ≫ cechπ U 1 k = fn k := by
    change Pi.lift fn ≫ 𝟙 _ ≫ Pi.π (cechTerm U 1) k = fn k
    rw [Category.id_comp, Pi.lift_comp_π]
  exact (ConcreteCategory.comp_apply (Pi.lift fn) (cechπ U 1 k) g).symm.trans
    (ConcreteCategory.congr_hom h g)

/-- Every multiplicative Čech `1`-cocycle maps to a `1`-cocycle in `Č•(U, 𝒪_X^×)`. -/
theorem unitCocycleToCechOne_mem_ker {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (g : Additive (UnitOneCocycle U)) :
    unitCocycleToCechOne U g ∈ AddMonoidHom.ker
      (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).g.hom := by
  let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  rw [AddMonoidHom.mem_ker]; change (C.d 1 2).hom (unitCocycleToCechOne U g) = 0
  apply cechX_ext U; intro k; rw [map_zero]
  have hd := congrArg (evAddCommGrpHom (unitCocycleToCechOne U g)) (cechD_comp_π U 1 k)
  change (cechπ U 2 k).hom ((C.d 1 2).hom (unitCocycleToCechOne U g)) = _ at hd
  rw [hd, map_sum, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, map_neg]
  have hπ (m : Fin 3) (a b : Fin 3) (ha : m.succAbove 0 = a) (hb : m.succAbove 1 = b) :
      evAddCommGrpHom (unitCocycleToCechOne U g)
        (cechπ U 1 (k ∘ m.succAbove) ≫ X.additiveUnitSheaf.obj.map
          (Pi.lift fun x : Fin 2 ↦ Pi.π (fun j : Fin 3 ↦ U (k j)) (m.succAbove x)).op) =
      (X.additiveUnitSheaf.obj.map (homOfLE (le_inf
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) a))
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) b)))).op).hom
        (Additive.ofMul (g.toMul.1 (k a) (k b))) := by
    subst ha; subst hb
    change (X.additiveUnitSheaf.obj.map _).hom
      ((cechπ U 1 (k ∘ m.succAbove)).hom (unitCocycleToCechOne U g)) = _
    rw [cechπ_unitCocycleToCechOne]; exact addUnit_map_comp_apply _ _ _ _
  rw [hπ 0 1 2 rfl rfl, hπ 1 0 2 rfl rfl, hπ 2 0 1 rfl rfl]
  have hmul : (X.additiveUnitSheaf.obj.map (homOfLE (le_inf
      (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 0))
      (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 2)))).op).hom
      (Additive.ofMul (g.toMul.1 (k 0) (k 2))) =
      (X.additiveUnitSheaf.obj.map (homOfLE (le_inf
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 0))
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 1)))).op).hom
        (Additive.ofMul (g.toMul.1 (k 0) (k 1))) +
      (X.additiveUnitSheaf.obj.map (homOfLE (le_inf
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 1))
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 2)))).op).hom
        (Additive.ofMul (g.toMul.1 (k 1) (k 2))) := by
    let hle3 : (∏ᶜ fun j : Fin 3 ↦ U (k j)) ≤ (U (k 0) ⊓ U (k 1)) ⊓ U (k 2) :=
      le_inf (le_inf (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 0))
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 1)))
        (leOfHom (Pi.π (fun j : Fin 3 ↦ U (k j)) 2))
    have hmul' : Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U (k 2)) inf_le_left)
          (g.toMul.1 (k 0) (k 2))) =
        Additive.ofMul (Scheme.resUnits inf_le_left (g.toMul.1 (k 0) (k 1))) +
        Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U (k 2)) inf_le_right)
          (g.toMul.1 (k 1) (k 2))) :=
      congrArg Additive.ofMul
        ((mem_unitOneCocycleSubgroup_iff U).mp g.toMul.2 (k 0) (k 1) (k 2))
    have hcoc' : (X.additiveUnitSheaf.obj.map (homOfLE hle3).op).hom
          (Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U (k 2)) inf_le_left)
            (g.toMul.1 (k 0) (k 2)))) =
        (X.additiveUnitSheaf.obj.map (homOfLE hle3).op).hom
          (Additive.ofMul (Scheme.resUnits inf_le_left (g.toMul.1 (k 0) (k 1)))) +
        (X.additiveUnitSheaf.obj.map (homOfLE hle3).op).hom
          (Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U (k 2)) inf_le_right)
            (g.toMul.1 (k 1) (k 2)))) :=
      (congrArg (X.additiveUnitSheaf.obj.map (homOfLE hle3).op).hom hmul').trans (map_add _ _ _)
    exact (addUnit_map_ofMul_resUnits hle3 (inf_le_inf_right (U (k 2)) inf_le_left) _).symm.trans <|
      hcoc'.trans <| congrArg₂ (· + ·) (addUnit_map_ofMul_resUnits hle3 inf_le_left _)
        (addUnit_map_ofMul_resUnits hle3 (inf_le_inf_right (U (k 2)) inf_le_right) _)
  rw [hmul]; abel

/-- Every multiplicative Čech `1`-coboundary maps to a `1`-coboundary in `Č•(U, 𝒪_X^×)`. -/
theorem unitCocycleToCechOne_coboundary_eq_zero {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (g : UnitOneCocycle U) (hg : g ∈ (unitCoboundaryHom U).range) :
    let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
    (((C.sc' 0 1 2).abHomologyIso.inv ≫
      (ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp) (by simp))).inv).hom.comp
      ((QuotientAddGroup.mk' _).comp
        (AddMonoidHom.codRestrict (unitCocycleToCechOne U) _
          (unitCocycleToCechOne_mem_ker U)))).toMultiplicative g = 1 := by
  let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hg
  change ((C.sc' 0 1 2).abHomologyIso.inv ≫
    (ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp) (by simp))).inv).hom
      (QuotientAddGroup.mk ⟨unitCocycleToCechOne U (Additive.ofMul (unitCoboundaryHom U u)),
        unitCocycleToCechOne_mem_ker U _⟩) = 0
  suffices hq : QuotientAddGroup.mk (s := AddMonoidHom.range (C.sc' 0 1 2).abToCycles)
      ⟨unitCocycleToCechOne U (Additive.ofMul (unitCoboundaryHom U u)),
        unitCocycleToCechOne_mem_ker U _⟩ = 0 by rw [hq, map_zero]
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  let v (i : ι) : Γ(X, U i)ˣ := (u i)⁻¹
  let fn0 : ∀ a : Fin 1 → ι, AddCommGrpCat.of (ULift.{u} ℤ) ⟶ cechTerm U 0 a := fun a ↦
    AddCommGrpCat.ofHom
      { toFun := fun n : ULift.{u} ℤ ↦ n.down • (Additive.ofMul (v (a 0)) : Additive _)
        map_zero' := zero_zsmul _
        map_add' := fun m n ↦ add_zsmul _ m.down n.down } ≫
      X.additiveUnitSheaf.obj.map (homOfLE (leOfHom (Pi.π (fun j : Fin 1 ↦ U (a j)) 0))).op
  let x0 : (C.X 0 : Type u) := (Pi.lift fn0).hom ⟨1⟩
  refine ⟨x0, Subtype.ext <| cechX_ext U fun k ↦ ?_⟩
  change (cechπ U 1 k).hom ((C.d 0 1).hom x0) =
    (cechπ U 1 k).hom (unitCocycleToCechOne U (Additive.ofMul (unitCoboundaryHom U u)))
  have hd := congrArg (evAddCommGrpHom x0) (cechD_comp_π U 0 k)
  change (cechπ U 1 k).hom ((C.d 0 1).hom x0) = _ at hd
  rw [hd, map_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, map_neg]
  have hx (m : Fin 2) (a : Fin 2) (ha : m.succAbove 0 = a) :
      evAddCommGrpHom x0 (cechπ U 0 (k ∘ m.succAbove) ≫
        X.additiveUnitSheaf.obj.map
          (Pi.lift fun x : Fin 1 ↦ Pi.π (fun j : Fin 2 ↦ U (k j)) (m.succAbove x)).op) =
      (X.additiveUnitSheaf.obj.map
        (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) a))).op).hom
        (Additive.ofMul (v (k a))) := by
    subst ha
    change (X.additiveUnitSheaf.obj.map _).hom ((cechπ U 0 (k ∘ m.succAbove)).hom x0) = _
    have hcomp : Pi.lift fn0 ≫ cechπ U 0 (k ∘ m.succAbove) = fn0 (k ∘ m.succAbove) := by
      change Pi.lift fn0 ≫ 𝟙 _ ≫ Pi.π (cechTerm U 0) (k ∘ m.succAbove) = fn0 (k ∘ m.succAbove)
      rw [Category.id_comp, Pi.lift_comp_π]
    have hp : (cechπ U 0 (k ∘ m.succAbove)).hom x0 =
        (X.additiveUnitSheaf.obj.map
          (homOfLE (leOfHom (Pi.π (fun j : Fin 1 ↦ U (k (m.succAbove j))) 0))).op).hom
          ((1 : ℤ) • Additive.ofMul (v (k (m.succAbove 0)))) :=
      (ConcreteCategory.comp_apply (Pi.lift fn0) (cechπ U 0 _) ⟨1⟩).symm.trans
        (ConcreteCategory.congr_hom hcomp ⟨1⟩)
    rw [hp, one_zsmul]; exact addUnit_map_comp_apply _ _ _ _
  rw [hx 0 1 rfl, hx 1 0 rfl, cechπ_unitCocycleToCechOne]
  change (X.additiveUnitSheaf.obj.map _).hom (Additive.ofMul (v (k 1))) +
    -(X.additiveUnitSheaf.obj.map _).hom (Additive.ofMul (v (k 0))) =
    (X.additiveUnitSheaf.obj.map _).hom (Additive.ofMul ((unitCoboundaryHom U u).1 (k 0) (k 1)))
  have hcb : (X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op).hom
        (Additive.ofMul ((unitCoboundaryHom U u).1 (k 0) (k 1))) =
      (X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op).hom
        (Additive.ofMul (Scheme.resUnits inf_le_left (u (k 0)))) +
      -(X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op).hom
        (Additive.ofMul (Scheme.resUnits inf_le_right (u (k 1)))) := by
    have h1 : Additive.ofMul ((unitCoboundaryHom U u).1 (k 0) (k 1)) =
        Additive.ofMul (Scheme.resUnits inf_le_left (u (k 0))) +
        -(Additive.ofMul (Scheme.resUnits inf_le_right (u (k 1)))) := by
      rw [unitCoboundaryHom_apply_coe]; rfl
    exact (congrArg (X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op).hom h1).trans
      ((map_add _ _ _).trans (congrArg (_ + ·) (map_neg _ _)))
  have hv1 : (X.additiveUnitSheaf.obj.map
        (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 1))).op).hom
        (Additive.ofMul (v (k 1))) =
      -((X.additiveUnitSheaf.obj.map
        (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 1))).op).hom
        (Additive.ofMul (u (k 1)))) :=
    map_neg (X.additiveUnitSheaf.obj.map _).hom (Additive.ofMul (u (k 1)))
  have hv0 : -((X.additiveUnitSheaf.obj.map
        (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0))).op).hom
        (Additive.ofMul (v (k 0)))) =
      (X.additiveUnitSheaf.obj.map
        (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0))).op).hom
        (Additive.ofMul (u (k 0))) := by
    have h0 : (X.additiveUnitSheaf.obj.map
          (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0))).op).hom
          (Additive.ofMul (v (k 0))) =
        -((X.additiveUnitSheaf.obj.map
          (homOfLE (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0))).op).hom
          (Additive.ofMul (u (k 0)))) :=
      map_neg (X.additiveUnitSheaf.obj.map _).hom (Additive.ofMul (u (k 0)))
    exact (congrArg Neg.neg h0).trans (neg_neg _)
  refine (congrArg₂ (· + ·) hv1 hv0).trans <| (add_comm _ _).trans <|
    (congrArg₂ (· + ·) (addUnit_map_ofMul_resUnits (pi_fin_two_le U k) inf_le_left _).symm
      (congrArg Neg.neg
        (addUnit_map_ofMul_resUnits (pi_fin_two_le U k) inf_le_right _).symm)).trans hcb.symm

/-- Cover-level Čech homomorphism `CoverUnitCechH1 U →* H¹(Č•(U, 𝒪_X^×))`. -/
@[expose] def coverUnitCechH1ToCechH1 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) :
    Additive (CoverUnitCechH1 U) →+
      (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).homology 1 : Type u) :=
  let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  (QuotientGroup.lift (unitCoboundaryHom U).range
    ((((C.sc' 0 1 2).abHomologyIso.inv ≫
      (ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp) (by simp))).inv).hom.comp
      ((QuotientAddGroup.mk' _).comp
        (AddMonoidHom.codRestrict (unitCocycleToCechOne U) _
          (unitCocycleToCechOne_mem_ker U)))).toMultiplicative)
    (unitCocycleToCechOne_coboundary_eq_zero U)).toAdditive

private lemma abHomologyIso_inv_naturality_apply {S₁ S₂ : ShortComplex AddCommGrpCat.{u}}
    (ψ : S₁ ⟶ S₂) (z : AddMonoidHom.ker S₁.g.hom) :
    (ShortComplex.homologyMap ψ).hom (S₁.abHomologyIso.inv.hom (QuotientAddGroup.mk z)) =
      S₂.abHomologyIso.inv.hom (QuotientAddGroup.mk
        ⟨ψ.τ₂.hom z.1, (ConcreteCategory.comp_apply _ _ _).symm.trans
          ((ConcreteCategory.congr_hom ψ.comm₂₃ z.1).trans
            ((ConcreteCategory.comp_apply _ _ _).trans
              ((congrArg ψ.τ₃.hom z.2).trans (map_zero _))))⟩) := by
  let fK : AddMonoidHom.ker S₁.g.hom →+ AddMonoidHom.ker S₂.g.hom :=
    AddMonoidHom.mk' (fun w ↦ ⟨ψ.τ₂.hom w.1, (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom ψ.comm₂₃ w.1).trans
        ((ConcreteCategory.comp_apply _ _ _).trans
          ((congrArg ψ.τ₃.hom w.2).trans (map_zero _))))⟩) fun _ _ ↦ Subtype.ext (map_add _ _ _)
  have hfK : ∀ w ∈ AddMonoidHom.range S₁.abToCycles, fK w ∈ AddMonoidHom.range S₂.abToCycles := by
    rintro _ ⟨a, rfl⟩
    refine ⟨ψ.τ₁.hom a, Subtype.ext ?_⟩
    change S₂.f.hom (ψ.τ₁.hom a) = ψ.τ₂.hom (S₁.f.hom a)
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom ψ.comm₁₂ a).trans (ConcreteCategory.comp_apply _ _ _))
  let γ : ShortComplex.LeftHomologyMapData ψ S₁.abLeftHomologyData S₂.abLeftHomologyData :=
    { φK := AddCommGrpCat.ofHom fK, φH := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ fK hfK),
      commi := rfl, commf' := by
        ext a; refine Subtype.ext ?_
        change ψ.τ₂.hom (S₁.f.hom a) = S₂.f.hom (ψ.τ₁.hom a)
        exact (ConcreteCategory.comp_apply _ _ _).symm.trans
          ((ConcreteCategory.congr_hom ψ.comm₁₂.symm a).trans (ConcreteCategory.comp_apply _ _ _)),
      commπ := rfl }
  have hleft : ShortComplex.leftHomologyMap' ψ S₁.abLeftHomologyData S₂.abLeftHomologyData = γ.φH :=
    ShortComplex.LeftHomologyMapData.congr_φH (Subsingleton.elim _ γ)
  have hnat := S₁.abLeftHomologyData.leftHomologyIso_inv_naturality ψ S₂.abLeftHomologyData
  rw [hleft] at hnat
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom hnat (QuotientAddGroup.mk z)).trans rfl)

private lemma coverUnitCechH1ToCechH1_refinement {X : Scheme.{u}} {ι κ : Type u}
    {U : ι → X.Opens} {V : κ → X.Opens} (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U)
    (c : Additive (CoverUnitCechH1 U)) :
    (HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1).hom
        (coverUnitCechH1ToCechH1 U c) =
      coverUnitCechH1ToCechH1 V (Additive.ofMul (CoverUnitCechH1.pullbackHom φ c.toMul)) := by
  let C_U := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  let C_V := (cechComplexFunctor V).obj X.additiveUnitSheaf.obj
  let f := cechComplexMap X.additiveUnitSheaf.obj φ
  let ψ := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map f
  have hsc : (HomologicalComplex.shortComplexFunctor _ _ 1).map f ≫
      (C_V.isoSc' 0 1 2 (by simp) (by simp)).hom =
      (C_U.isoSc' 0 1 2 (by simp) (by simp)).hom ≫ ψ :=
    (HomologicalComplex.natIsoSc' _ _ 0 1 2 (by simp) (by simp)).hom.naturality f
  have hmap : (ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).inv ≫
      HomologicalComplex.homologyMap f 1 =
      ShortComplex.homologyMap ψ ≫
        (ShortComplex.homologyMapIso (C_V.isoSc' 0 1 2 (by simp) (by simp))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 1).map f) ≫
        ShortComplex.homologyMap (C_V.isoSc' 0 1 2 (by simp) (by simp)).hom =
      ShortComplex.homologyMap (C_U.isoSc' 0 1 2 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap ψ
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc]
  obtain ⟨c₀, rfl⟩ := Additive.ofMul.surjective c
  refine QuotientGroup.induction_on c₀ fun g ↦ ?_
  rw [toMul_ofMul, CoverUnitCechH1.pullbackHom_mk]
  change (HomologicalComplex.homologyMap f 1).hom
      (((C_U.sc' 0 1 2).abHomologyIso.inv ≫
        (ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).inv).hom
        (QuotientAddGroup.mk _)) =
    ((C_V.sc' 0 1 2).abHomologyIso.inv ≫
      (ShortComplex.homologyMapIso (C_V.isoSc' 0 1 2 (by simp) (by simp))).inv).hom
      (QuotientAddGroup.mk _)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ (HomologicalComplex.homologyMap f 1), hmap,
    ConcreteCategory.comp_apply, abHomologyIso_inv_naturality_apply ψ]
  congr 3; refine Subtype.ext <| cechX_ext V fun k ↦ ?_
  change (cechπ V 1 k).hom ((f.f 1).hom (unitCocycleToCechOne U (Additive.ofMul g))) =
    (cechπ V 1 k).hom (unitCocycleToCechOne V (Additive.ofMul (UnitOneCocycle.pullbackHom φ g)))
  have hπ := ConcreteCategory.congr_hom
    ((_ ≫= Category.id_comp _).trans (cechComplexMap_f_π X.additiveUnitSheaf.obj φ 1 k))
    (unitCocycleToCechOne U (Additive.ofMul g))
  change (cechπ V 1 k).hom ((f.f 1).hom (unitCocycleToCechOne U (Additive.ofMul g))) =
    (X.additiveUnitSheaf.obj.map (Limits.Pi.map fun j ↦ φ.φ (k j)).op).hom
      ((cechπ U 1 (φ.f ∘ k)).hom (unitCocycleToCechOne U (Additive.ofMul g))) at hπ
  rw [hπ, cechπ_unitCocycleToCechOne, cechπ_unitCocycleToCechOne, toMul_ofMul, toMul_ofMul]
  refine (addUnit_map_comp_apply (Limits.Pi.map fun j ↦ φ.φ (k j))
    (homOfLE (pi_fin_two_le U (φ.f ∘ k)))
    (homOfLE ((pi_fin_two_le V k).trans (inf_le_inf (φ.φ (k 0)).le (φ.φ (k 1)).le))) _).trans ?_
  have hpb : Additive.ofMul ((UnitOneCocycle.pullbackHom φ g).1 (k 0) (k 1)) =
      (X.additiveUnitSheaf.obj.map (homOfLE (inf_le_inf (φ.φ (k 0)).le (φ.φ (k 1)).le)).op).hom
        (Additive.ofMul (g.1 (φ.f (k 0)) (φ.f (k 1)))) := by
    rw [UnitOneCocycle.pullbackHom_apply_coe]; exact ofMul_resUnits _ _
  refine (addUnit_map_comp_apply (homOfLE (pi_fin_two_le V k))
    (homOfLE (inf_le_inf (φ.φ (k 0)).le (φ.φ (k 1)).le)) _ _).symm.trans ?_
  exact congrArg (X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le V k)).op).hom hpb.symm

private lemma coverUnitCechH1ToCechH1_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    (U : ι → Y.Opens) (c : Additive (CoverUnitCechH1 U)) :
    (HomologicalComplex.homologyMap
        (f.base.cechComplexPullback U (additiveUnitPushHom f).hom) 1).hom
        (coverUnitCechH1ToCechH1 U c) =
      coverUnitCechH1ToCechH1 (fun i ↦ f ⁻¹ᵁ U i)
        (Additive.ofMul (CoverUnitCechH1.preimageHom f U c.toMul)) := by
  let V : ι → X.Opens := fun i ↦ f ⁻¹ᵁ U i
  let C_U := (cechComplexFunctor U).obj Y.additiveUnitSheaf.obj
  let C_V := (cechComplexFunctor V).obj X.additiveUnitSheaf.obj
  let pb := f.base.cechComplexPullback U (additiveUnitPushHom f).hom
  let ψ := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map pb
  have hsc : (HomologicalComplex.shortComplexFunctor _ _ 1).map pb ≫
      (C_V.isoSc' 0 1 2 (by simp) (by simp)).hom =
      (C_U.isoSc' 0 1 2 (by simp) (by simp)).hom ≫ ψ :=
    (HomologicalComplex.natIsoSc' _ _ 0 1 2 (by simp) (by simp)).hom.naturality pb
  have hmap : (ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).inv ≫
      HomologicalComplex.homologyMap pb 1 =
      ShortComplex.homologyMap ψ ≫
        (ShortComplex.homologyMapIso (C_V.isoSc' 0 1 2 (by simp) (by simp))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 1).map pb) ≫
        ShortComplex.homologyMap (C_V.isoSc' 0 1 2 (by simp) (by simp)).hom =
      ShortComplex.homologyMap (C_U.isoSc' 0 1 2 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap ψ
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc]
  obtain ⟨c₀, rfl⟩ := Additive.ofMul.surjective c
  refine QuotientGroup.induction_on c₀ fun g ↦ ?_
  rw [toMul_ofMul, CoverUnitCechH1.preimageHom_apply]
  change (HomologicalComplex.homologyMap pb 1).hom
      (((C_U.sc' 0 1 2).abHomologyIso.inv ≫
        (ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).inv).hom
        (QuotientAddGroup.mk _)) =
    ((C_V.sc' 0 1 2).abHomologyIso.inv ≫
      (ShortComplex.homologyMapIso (C_V.isoSc' 0 1 2 (by simp) (by simp))).inv).hom
      (QuotientAddGroup.mk _)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ (HomologicalComplex.homologyMap pb 1), hmap,
    ConcreteCategory.comp_apply, abHomologyIso_inv_naturality_apply ψ]
  congr 3; refine Subtype.ext <| cechX_ext V fun k ↦ ?_
  change (cechπ V 1 k).hom ((pb.f 1).hom (unitCocycleToCechOne U (Additive.ofMul g))) =
    (cechπ V 1 k).hom (unitCocycleToCechOne V (Additive.ofMul (UnitOneCocycle.preimageHom f U g)))
  have hπ := ConcreteCategory.congr_hom
    ((_ ≫= Category.id_comp _).trans
      (f.base.cechComplexPullback_f_π U (additiveUnitPushHom f).hom 1 k))
    (unitCocycleToCechOne U (Additive.ofMul g))
  change (cechπ V 1 k).hom ((pb.f 1).hom (unitCocycleToCechOne U (Additive.ofMul g))) =
    (X.additiveUnitSheaf.obj.map (inv (piComparison (Opens.map f.base) fun j ↦ U (k j))).op).hom
      (((additiveUnitPushHom f).hom.app _).hom
        ((cechπ U 1 k).hom (unitCocycleToCechOne U (Additive.ofMul g)))) at hπ
  rw [hπ, cechπ_unitCocycleToCechOne, cechπ_unitCocycleToCechOne, toMul_ofMul, toMul_ofMul]
  have hnat := ConcreteCategory.congr_hom
    ((additiveUnitPushHom f).hom.naturality (homOfLE (pi_fin_two_le U k)).op)
    (Additive.ofMul (g.1 (k 0) (k 1)))
  change ((additiveUnitPushHom f).hom.app _).hom
      ((Y.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op).hom
        (Additive.ofMul (g.1 (k 0) (k 1)))) =
    (X.additiveUnitSheaf.obj.map ((Opens.map f.base).map (homOfLE (pi_fin_two_le U k))).op).hom
      (((additiveUnitPushHom f).hom.app (op (U (k 0) ⊓ U (k 1)))).hom
        (Additive.ofMul (g.1 (k 0) (k 1)))) at hnat
  rw [hnat]
  refine (addUnit_map_comp_apply (inv (piComparison (Opens.map f.base) fun j ↦ U (k j)))
    ((Opens.map f.base).map (homOfLE (pi_fin_two_le U k)))
    (homOfLE (pi_fin_two_le V k)) _).trans ?_
  apply congrArg (X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le V k)).op).hom
  apply Additive.toMul.injective; rw [UnitOneCocycle.preimageHom_apply]; rfl

private lemma picToCechOneUnits_indep {X : Scheme.{u}}
    {U₁ U₂ : PointOpenCover X.toTopCat} {c₁ : CoverUnitCechH1 U₁.opens}
    {c₂ : CoverUnitCechH1 U₂.opens}
    (h : coverUnitCechH1ToPic U₁.opens U₁.isOpenCover c₁ =
      coverUnitCechH1ToPic U₂.opens U₂.isOpenCover c₂) :
    ((toCechCohomology AddCommGrpCat.{u} 1 U₁.opens U₁.isOpenCover).app X.additiveUnitSheaf.obj).hom
        (coverUnitCechH1ToCechH1 U₁.opens (Additive.ofMul c₁)) =
      ((toCechCohomology AddCommGrpCat.{u} 1 U₂.opens U₂.isOpenCover).app
        X.additiveUnitSheaf.obj).hom (coverUnitCechH1ToCechH1 U₂.opens (Additive.ofMul c₂)) := by
  let V : PointOpenCover X.toTopCat :=
    ⟨fun x ↦ U₁.opens x ⊓ U₂.opens x, fun x ↦ ⟨U₁.mem_opens x, U₂.mem_opens x⟩⟩
  let φ₁ : V.toFormalCoproduct ⟶ U₁.toFormalCoproduct := ⟨id, fun x ↦ homOfLE inf_le_left⟩
  let φ₂ : V.toFormalCoproduct ⟶ U₂.toFormalCoproduct := ⟨id, fun x ↦ homOfLE inf_le_right⟩
  have h12 : CoverUnitCechH1.pullbackHom φ₁ c₁ = CoverUnitCechH1.pullbackHom φ₂ c₂ :=
    coverUnitCechH1ToPic_injective V.opens V.isOpenCover <|
      (coverUnitCechH1ToPic_pullbackHom U₁.opens U₁.isOpenCover V.isOpenCover φ₁ c₁).trans <|
        h.trans (coverUnitCechH1ToPic_pullbackHom U₂.opens U₂.isOpenCover V.isOpenCover φ₂ c₂).symm
  have hto (U : PointOpenCover X.toTopCat) (φ : V.toFormalCoproduct ⟶ U.toFormalCoproduct)
      (c : CoverUnitCechH1 U.opens) :
      ((toCechCohomology AddCommGrpCat.{u} 1 U.opens U.isOpenCover).app X.additiveUnitSheaf.obj).hom
          (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c)) =
        ((toCechCohomology AddCommGrpCat.{u} 1 V.opens V.isOpenCover).app
          X.additiveUnitSheaf.obj).hom
          (coverUnitCechH1ToCechH1 V.opens (Additive.ofMul (CoverUnitCechH1.pullbackHom φ c))) := by
    have hq : (toCechCohomology AddCommGrpCat.{u} 1 U.opens U.isOpenCover).app
        X.additiveUnitSheaf.obj =
        HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1 ≫
          (toCechCohomology AddCommGrpCat.{u} 1 V.opens V.isOpenCover).app
            X.additiveUnitSheaf.obj := by
      have h0 := (NatTrans.congr_app
        (toCechCohomology_eq AddCommGrpCat.{u} 1 U.opens U.isOpenCover V φ)
        X.additiveUnitSheaf.obj).trans (cechComplexHomologyMap_app AddCommGrpCat.{u} 1 φ _ =≫ _)
      rwa [← toCechCohomology_opens] at h0
    rw [ConcreteCategory.congr_hom hq, ConcreteCategory.comp_apply,
      coverUnitCechH1ToCechH1_refinement]; rfl
  rw [hto U₁ φ₁ c₁, hto U₂ φ₂ c₂, h12]

/-- Function underlying `picToCechOneUnitsHom : Pic(X) → ČH¹(X, 𝒪_X^×)`. -/
@[expose] def picToCechOneUnitsFun (X : Scheme.{u}) (a : Additive (LineBundleClass X)) :
    ((TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj
      X.additiveUnitSheaf.obj : Type u) :=
  let h := exists_pointOpenCover_mem_range X a.toMul
  ((toCechCohomology AddCommGrpCat.{u} 1 h.choose.opens h.choose.isOpenCover).app
    X.additiveUnitSheaf.obj).hom
    (coverUnitCechH1ToCechH1 h.choose.opens (Additive.ofMul h.choose_spec.choose))

/-- Additivity of `picToCechOneUnitsFun`. -/
theorem picToCechOneUnitsFun_add (X : Scheme.{u}) (a b : Additive (LineBundleClass X)) :
    picToCechOneUnitsFun X (a + b) = picToCechOneUnitsFun X a + picToCechOneUnitsFun X b := by
  let ha := exists_pointOpenCover_mem_range X a.toMul
  let hb := exists_pointOpenCover_mem_range X b.toMul
  let hab := exists_pointOpenCover_mem_range X (a + b).toMul
  let Ua : PointOpenCover X.toTopCat := ha.choose
  let Ub : PointOpenCover X.toTopCat := hb.choose
  let Uab : PointOpenCover X.toTopCat := hab.choose
  let V : PointOpenCover X.toTopCat :=
    ⟨fun x ↦ Ua.opens x ⊓ Ub.opens x, fun x ↦ ⟨Ua.mem_opens x, Ub.mem_opens x⟩⟩
  let φa : V.toFormalCoproduct ⟶ Ua.toFormalCoproduct := ⟨id, fun x ↦ homOfLE inf_le_left⟩
  let φb : V.toFormalCoproduct ⟶ Ub.toFormalCoproduct := ⟨id, fun x ↦ homOfLE inf_le_right⟩
  let ca := CoverUnitCechH1.pullbackHom φa ha.choose_spec.choose
  let cb := CoverUnitCechH1.pullbackHom φb hb.choose_spec.choose
  have hca : coverUnitCechH1ToPic V.opens V.isOpenCover ca = a.toMul :=
    (coverUnitCechH1ToPic_pullbackHom _ _ V.isOpenCover φa _).trans ha.choose_spec.choose_spec
  have hcb : coverUnitCechH1ToPic V.opens V.isOpenCover cb = b.toMul :=
    (coverUnitCechH1ToPic_pullbackHom _ _ V.isOpenCover φb _).trans hb.choose_spec.choose_spec
  have hcab : coverUnitCechH1ToPic V.opens V.isOpenCover (ca * cb) = (a + b).toMul := by
    rw [map_mul, hca, hcb]; rfl
  have eab := @picToCechOneUnits_indep X Uab V hab.choose_spec.choose (ca * cb)
    (hab.choose_spec.choose_spec.trans hcab.symm)
  have ea := @picToCechOneUnits_indep X Ua V ha.choose_spec.choose ca
    (ha.choose_spec.choose_spec.trans hca.symm)
  have eb := @picToCechOneUnits_indep X Ub V hb.choose_spec.choose cb
    (hb.choose_spec.choose_spec.trans hcb.symm)
  dsimp only [picToCechOneUnitsFun]
  exact eab.trans <| (by rw [ofMul_mul, map_add, map_add] :
    ((toCechCohomology AddCommGrpCat.{u} 1 V.opens V.isOpenCover).app X.additiveUnitSheaf.obj).hom
      (coverUnitCechH1ToCechH1 V.opens (Additive.ofMul (ca * cb))) = _).trans
    (congrArg₂ (· + ·) ea.symm eb.symm)

/-- Transparent homomorphism `Pic(X) →+ ČH¹(X, 𝒪_X^×)` via multiplicative Čech `1`-cocycles. -/
@[expose] def picToCechOneUnitsHom (X : Scheme.{u}) :
    Additive (LineBundleClass X) →+
      ((TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj
        X.additiveUnitSheaf.obj : Type u) :=
  AddMonoidHom.mk' (picToCechOneUnitsFun X) (picToCechOneUnitsFun_add X)

private lemma picToCechOneUnitsHom_cover {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U) (c : CoverUnitCechH1 U) :
    picToCechOneUnitsHom X (Additive.ofMul (coverUnitCechH1ToPic U hU c)) =
      ((toCechCohomology AddCommGrpCat.{u} 1 U hU).app X.additiveUnitSheaf.obj).hom
        (coverUnitCechH1ToCechH1 U (Additive.ofMul c)) := by
  obtain ⟨V, ⟨φ⟩⟩ := PointOpenCover.exists_refinement U hU
  have hV : coverUnitCechH1ToPic V.opens V.isOpenCover (CoverUnitCechH1.pullbackHom φ c) =
      coverUnitCechH1ToPic U hU c := coverUnitCechH1ToPic_pullbackHom U hU V.isOpenCover φ c
  have hq : (toCechCohomology AddCommGrpCat.{u} 1 U hU).app X.additiveUnitSheaf.obj =
      HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1 ≫
        (toCechCohomology AddCommGrpCat.{u} 1 V.opens V.isOpenCover).app
          X.additiveUnitSheaf.obj := by
    have h0 := (NatTrans.congr_app (toCechCohomology_eq AddCommGrpCat.{u} 1 U hU V φ)
      X.additiveUnitSheaf.obj).trans (cechComplexHomologyMap_app AddCommGrpCat.{u} 1 φ _ =≫ _)
    rwa [← toCechCohomology_opens] at h0
  rw [ConcreteCategory.congr_hom hq, ConcreteCategory.comp_apply,
    coverUnitCechH1ToCechH1_refinement]
  exact @picToCechOneUnits_indep X _ V _ _
    ((exists_pointOpenCover_mem_range X _).choose_spec.choose_spec.trans hV.symm)

/-- The Čech cocycle homomorphism `Pic(X) →+ ČH¹(X, 𝒪_X^×)` is bijective for every scheme `X`. -/
theorem bijective_picToCechOneUnitsHom (X : Scheme.{u}) :
    Function.Bijective (picToCechOneUnitsHom X) := by
  let D := (cechCohomologyDiagram AddCommGrpCat.{u}
    (PointOpenCover.toFormalCoproduct (X := X.toTopCat)) (fun _ _ h ↦ h) 1).flip.obj
    X.additiveUnitSheaf.obj
  have hcol := isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit D)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
    obtain ⟨U, c, hc⟩ := exists_pointOpenCover_mem_range X a.toMul
    rw [show a = Additive.ofMul (coverUnitCechH1ToPic U.opens U.isOpenCover c) by rw [hc]; rfl,
      picToCechOneUnitsHom_cover] at ha
    have h0 : ((CategoryTheory.forget AddCommGrpCat.{u}).mapCocone (colimit.cocone D)).ι.app U
        (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c)) =
        ((CategoryTheory.forget AddCommGrpCat.{u}).mapCocone (colimit.cocone D)).ι.app U 0 := by
      change (colimit.ι D U).hom (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c)) =
        (colimit.ι D U).hom 0
      rw [map_zero, ← cechCohomologyι_app, ← toCechCohomology_opens]; exact ha
    obtain ⟨V, φ, hφ⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' hcol
        (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c)) 0).mp h0
    obtain ⟨r⟩ := φ.le
    let cV := CoverUnitCechH1.pullbackHom r c
    have hcV0 : coverUnitCechH1ToCechH1 V.opens (Additive.ofMul cV) = 0 := by
      have h1 : (D.map φ).hom (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c)) = 0 := by
        change (D.map φ).hom (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c)) =
          (D.map φ).hom 0 at hφ
        rw [map_zero] at hφ; exact hφ
      have hmap_r : D.map φ =
          HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj r) 1 :=
        (NatTrans.congr_app (cechCohomologyDiagram_map AddCommGrpCat.{u}
          (PointOpenCover.toFormalCoproduct (X := X.toTopCat)) (fun _ _ h ↦ h) 1 φ r)
          X.additiveUnitSheaf.obj).trans (cechComplexHomologyMap_app AddCommGrpCat.{u} 1 r _)
      rw [hmap_r] at h1
      exact (coverUnitCechH1ToCechH1_refinement r (Additive.ofMul c)).symm.trans h1
    suffices hcV1 : cV = 1 by
      have ha1 : a.toMul = 1 := hc.symm.trans <|
        (coverUnitCechH1ToPic_pullbackHom U.opens U.isOpenCover V.isOpenCover r c).symm.trans <| by
          change coverUnitCechH1ToPic V.opens V.isOpenCover cV = 1
          rw [hcV1, map_one]
      exact Additive.toMul.injective ha1
    refine QuotientGroup.induction_on cV (fun g hg ↦ ?_) hcV0
    let C := (cechComplexFunctor V.opens).obj X.additiveUnitSheaf.obj
    have hq0 : QuotientAddGroup.mk (s := AddMonoidHom.range (C.sc' 0 1 2).abToCycles)
        ⟨unitCocycleToCechOne V.opens (Additive.ofMul g),
          unitCocycleToCechOne_mem_ker V.opens _⟩ = 0 :=
      (AddCommGrpCat.mono_iff_injective ((C.sc' 0 1 2).abHomologyIso.inv ≫
        (ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp) (by simp))).inv)).mp
          inferInstance (hg.trans (map_zero _).symm)
    obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq0
    rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range]
    let u (i : X) : Γ(X, V.opens i)ˣ := Additive.toMul
      ((X.additiveUnitSheaf.obj.map
          (homOfLE (leOfHom (Pi.lift fun _ : Fin 1 ↦ 𝟙 (V.opens i)))).op).hom
        ((cechπ V.opens 0 (fun _ : Fin 1 ↦ i)).hom x))
    refine ⟨fun i ↦ (u i)⁻¹, Subtype.ext <| funext₂ fun i j ↦ ?_⟩
    have hval := congrArg (fun y : (C.X 1 : Type u) ↦
      (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V.opens i j)).op).hom
        ((cechπ V.opens 1 ![i, j]).hom y)) (congrArg Subtype.val hx)
    have hd := congrArg (evAddCommGrpHom x) (cechD_comp_π V.opens 0 ![i, j])
    change (cechπ V.opens 1 ![i, j]).hom ((C.d 0 1).hom x) = _ at hd
    have hR := cechπ_unitCocycleToCechOne V.opens ![i, j] (Additive.ofMul g)
    change (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V.opens i j)).op).hom
      ((cechπ V.opens 1 ![i, j]).hom ((C.d 0 1).hom x)) = _ at hval
    rw [hd, hR, map_sum, Fin.sum_univ_two] at hval
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      map_neg, map_add] at hval
    have hR' : (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V.opens i j)).op).hom
        ((X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le V.opens ![i, j])).op).hom
          (Additive.ofMul (g.1 i j))) = Additive.ofMul (g.1 i j) := by
      refine (addUnit_map_comp_apply (homOfLE (le_pi_pair V.opens i j))
        (homOfLE (pi_fin_two_le V.opens ![i, j])) (𝟙 (V.opens i ⊓ V.opens j)) _).trans ?_
      exact ConcreteCategory.congr_hom (X.additiveUnitSheaf.obj.map_id _) _
    change _ = (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V.opens i j)).op).hom
      ((X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le V.opens ![i, j])).op).hom
        (Additive.ofMul (g.1 i j))) at hval
    rw [hR'] at hval
    have hm0 : (![i, j] ∘ (0 : Fin 2).succAbove) = fun _ ↦ j :=
      funext fun m ↦ by rw [Fin.eq_zero m]; rfl
    have hm1 : (![i, j] ∘ (1 : Fin 2).succAbove) = fun _ ↦ i :=
      funext fun m ↦ by rw [Fin.eq_zero m]; rfl
    have hpi_eq {f₁ f₂ : Fin 1 → X} (hf : f₁ = f₂)
        (h1 : V.opens i ⊓ V.opens j ≤ ∏ᶜ fun a : Fin 1 ↦ V.opens (f₁ a))
        (h2 : V.opens i ⊓ V.opens j ≤ ∏ᶜ fun a : Fin 1 ↦ V.opens (f₂ a)) :
        (X.additiveUnitSheaf.obj.map (homOfLE h1).op).hom ((cechπ V.opens 0 f₁).hom x) =
          (X.additiveUnitSheaf.obj.map (homOfLE h2).op).hom ((cechπ V.opens 0 f₂).hom x) := by
      subst hf; rfl
    have hterm (m : Fin 2) (l : X) (hml : (![i, j] ∘ m.succAbove) = fun _ ↦ l)
        (hle : V.opens i ⊓ V.opens j ≤ V.opens l) :
        (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V.opens i j)).op).hom
          (evAddCommGrpHom x (cechπ V.opens 0 (![i, j] ∘ m.succAbove) ≫
            X.additiveUnitSheaf.obj.map
              (Pi.lift fun a : Fin 1 ↦ Pi.π (fun b : Fin 2 ↦ V.opens (![i, j] b))
                (m.succAbove a)).op)) =
          Additive.ofMul (Scheme.resUnits hle (u l)) := by
      have h1 : V.opens i ⊓ V.opens j ≤ ∏ᶜ fun a : Fin 1 ↦ V.opens ((![i, j] ∘ m.succAbove) a) :=
        (le_pi_pair V.opens i j).trans (leOfHom (Pi.lift fun a : Fin 1 ↦
          Pi.π (fun b : Fin 2 ↦ V.opens (![i, j] b)) (m.succAbove a)))
      have h2 : V.opens i ⊓ V.opens j ≤ ∏ᶜ fun _ : Fin 1 ↦ V.opens l :=
        hle.trans (leOfHom (Pi.lift fun _ : Fin 1 ↦ 𝟙 (V.opens l)))
      change (X.additiveUnitSheaf.obj.map _).hom ((X.additiveUnitSheaf.obj.map _).hom
        ((cechπ V.opens 0 (![i, j] ∘ m.succAbove)).hom x)) = _
      rw [addUnit_map_comp_apply _ _ (homOfLE h1), hpi_eq hml h1 h2, ofMul_resUnits_toMul]
      exact (addUnit_map_comp_apply (homOfLE hle)
        (homOfLE (leOfHom (Pi.lift fun _ : Fin 1 ↦ 𝟙 (V.opens l)))) (homOfLE h2) _).symm
    rw [hterm 0 j hm0 inf_le_right, hterm 1 i hm1 inf_le_left] at hval
    rw [unitCoboundaryHom_apply_coe, map_inv, map_inv, inv_inv, mul_comm]
    exact Additive.ofMul.injective (by rw [ofMul_mul, ofMul_inv]; exact hval)
  · intro z
    obtain ⟨U, x, hx⟩ := Types.jointly_surjective_of_isColimit hcol z
    let C := (cechComplexFunctor U.opens).obj X.additiveUnitSheaf.obj
    let q := ((ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp) (by simp))).hom ≫
      (C.sc' 0 1 2).abHomologyIso.hom).hom x
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective q
    let g_fn (i j : X) : Γ(X, U.opens i ⊓ U.opens j)ˣ := Additive.toMul
      ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair U.opens i j)).op).hom
        ((cechπ U.opens 1 ![i, j]).hom y.1))
    have hg_coc : g_fn ∈ unitOneCocycleSubgroup U.opens :=
      (mem_unitOneCocycleSubgroup_iff U.opens).mpr fun i j k ↦ by
        have hdy : (C.d 1 2).hom y.1 = 0 := y.2
        have hd := congrArg (evAddCommGrpHom y.1) (cechD_comp_π U.opens 1 ![i, j, k])
        change (cechπ U.opens 2 ![i, j, k]).hom ((C.d 1 2).hom y.1) = _ at hd
        rw [hdy, map_zero] at hd
        have hle3 : (U.opens i ⊓ U.opens j) ⊓ U.opens k ≤
            ∏ᶜ fun m : Fin 3 ↦ U.opens (![i, j, k] m) :=
          leOfHom (Pi.lift (Fin.cases (homOfLE (inf_le_left.trans inf_le_left))
            (Fin.cases (homOfLE (inf_le_left.trans inf_le_right))
              (Fin.cases (homOfLE inf_le_right) fun m ↦ Fin.elim0 m))))
        have h0 := congrArg (X.additiveUnitSheaf.obj.map (homOfLE hle3).op).hom hd.symm
        rw [map_zero, map_sum, Fin.sum_univ_three] at h0
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
          Fin.val_two, even_two, Even.neg_pow, one_pow, map_neg, map_add] at h0
        have hm0 : (![i, j, k] ∘ (0 : Fin 3).succAbove) = ![j, k] :=
          funext fun m ↦ by fin_cases m <;> rfl
        have hm1 : (![i, j, k] ∘ (1 : Fin 3).succAbove) = ![i, k] :=
          funext fun m ↦ by fin_cases m <;> rfl
        have hm2 : (![i, j, k] ∘ (2 : Fin 3).succAbove) = ![i, j] :=
          funext fun m ↦ by fin_cases m <;> rfl
        have hterm (m : Fin 3) (ab : Fin 2 → X) (hm : (![i, j, k] ∘ m.succAbove) = ab)
            (hle : (U.opens i ⊓ U.opens j) ⊓ U.opens k ≤ U.opens (ab 0) ⊓ U.opens (ab 1)) :
            (X.additiveUnitSheaf.obj.map (homOfLE hle3).op).hom
              (evAddCommGrpHom y.1 (cechπ U.opens 1 (![i, j, k] ∘ m.succAbove) ≫
                X.additiveUnitSheaf.obj.map
                  (Pi.lift fun r : Fin 2 ↦ Pi.π (fun s : Fin 3 ↦ U.opens (![i, j, k] s))
                    (m.succAbove r)).op)) =
              Additive.ofMul (Scheme.resUnits hle (g_fn (ab 0) (ab 1))) := by
          subst hm; change (X.additiveUnitSheaf.obj.map _).hom ((X.additiveUnitSheaf.obj.map _).hom
            ((cechπ U.opens 1 (![i, j, k] ∘ m.succAbove)).hom y.1)) = _
          have hab : ![((![i, j, k] ∘ m.succAbove) 0), ((![i, j, k] ∘ m.succAbove) 1)] =
              ![i, j, k] ∘ m.succAbove := funext fun r ↦ by fin_cases r <;> rfl
          have hle_pi : U.opens ((![i, j, k] ∘ m.succAbove) 0) ⊓
              U.opens ((![i, j, k] ∘ m.succAbove) 1) ≤
              ∏ᶜ fun r : Fin 2 ↦ U.opens ((![i, j, k] ∘ m.succAbove) r) :=
            leOfHom (Pi.lift (Fin.cases (homOfLE inf_le_left)
              (Fin.cases (homOfLE inf_le_right) fun r ↦ Fin.elim0 r)))
          have hpi_eq2 {f₁ f₂ : Fin 2 → X} (hf : f₁ = f₂)
              (h1 : (U.opens i ⊓ U.opens j) ⊓ U.opens k ≤ ∏ᶜ fun r : Fin 2 ↦ U.opens (f₁ r))
              (h2 : (U.opens i ⊓ U.opens j) ⊓ U.opens k ≤ ∏ᶜ fun r : Fin 2 ↦ U.opens (f₂ r)) :
              (X.additiveUnitSheaf.obj.map (homOfLE h1).op).hom ((cechπ U.opens 1 f₁).hom y.1) =
                (X.additiveUnitSheaf.obj.map (homOfLE h2).op).hom
                  ((cechπ U.opens 1 f₂).hom y.1) := by
            subst hf; rfl
          rw [addUnit_map_comp_apply _ _ (homOfLE (hle.trans hle_pi))]
          dsimp only [g_fn]
          rw [ofMul_resUnits_toMul, hpi_eq2 hab.symm (hle.trans hle_pi)
            (hle.trans (le_pi_pair U.opens _ _))]
          exact (addUnit_map_comp_apply (homOfLE hle) (homOfLE (le_pi_pair U.opens _ _))
            (homOfLE (hle.trans (le_pi_pair U.opens _ _))) _).symm
        rw [hterm 0 ![j, k] hm0 (inf_le_inf_right _ inf_le_right),
          hterm 1 ![i, k] hm1 (inf_le_inf_right _ inf_le_left),
          hterm 2 ![i, j] hm2 inf_le_left] at h0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        set ajk := Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U.opens k) inf_le_right)
          (g_fn j k))
        set aik := Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U.opens k) inf_le_left)
          (g_fn i k))
        set aij := Additive.ofMul (Scheme.resUnits inf_le_left (g_fn i j))
        have h0' : ajk + -aik + aij = 0 := h0
        apply Additive.ofMul.injective; rw [ofMul_mul]
        calc aik = aik + (ajk + -aik + aij) := by rw [h0', add_zero]
          _ = aij + ajk := by abel
    let g : UnitOneCocycle U.opens := ⟨g_fn, hg_coc⟩
    refine ⟨Additive.ofMul (coverUnitCechH1ToPic U.opens U.isOpenCover (QuotientGroup.mk g)), ?_⟩
    rw [picToCechOneUnitsHom_cover, toCechCohomology_opens, cechCohomologyι_app, ← hx]
    refine congrArg (colimit.ι D U).hom ?_
    have hy_eq : unitCocycleToCechOne U.opens (Additive.ofMul g) = y.1 :=
      cechX_ext U.opens fun k ↦ by
        have hk : ![k 0, k 1] = k := funext fun m ↦ by fin_cases m <;> rfl
        rw [← hk, cechπ_unitCocycleToCechOne, toMul_ofMul]
        have h1 : Additive.ofMul (g.1 (![k 0, k 1] 0) (![k 0, k 1] 1)) =
            (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair U.opens (k 0) (k 1))).op).hom
              ((cechπ U.opens 1 ![k 0, k 1]).hom y.1) := rfl
        refine (congrArg (X.additiveUnitSheaf.obj.map _).hom h1).trans ?_
        refine (addUnit_map_comp_apply (homOfLE (pi_fin_two_le U.opens ![k 0, k 1]))
          (homOfLE (le_pi_pair U.opens (k 0) (k 1))) (𝟙 _) _).trans ?_
        exact ConcreteCategory.congr_hom (X.additiveUnitSheaf.obj.map_id _) _
    change ((C.sc' 0 1 2).abHomologyIso.inv ≫
      (ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp) (by simp))).inv).hom
        (QuotientAddGroup.mk ⟨unitCocycleToCechOne U.opens (Additive.ofMul g),
          unitCocycleToCechOne_mem_ker U.opens _⟩) = x
    rw [show (⟨unitCocycleToCechOne U.opens (Additive.ofMul g),
        unitCocycleToCechOne_mem_ker U.opens _⟩ : AddMonoidHom.ker (C.sc' 0 1 2).g.hom) = y from
      Subtype.ext hy_eq, hy]
    exact ConcreteCategory.congr_hom ((ShortComplex.homologyMapIso (C.isoSc' 0 1 2 (by simp)
      (by simp)) ≪≫ (C.sc' 0 1 2).abHomologyIso).hom_inv_id) x

/-- Transparent canonical isomorphism `Pic(X) ≃+ ČH¹(X, 𝒪_X^×)`. -/
@[expose] def picAddEquivCechOneUnits (X : Scheme.{u}) :
    Additive (LineBundleClass X) ≃+
      ((TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj
        X.additiveUnitSheaf.obj : Type u) :=
  AddEquiv.ofBijective (picToCechOneUnitsHom X) (bijective_picToCechOneUnitsHom X)

/-- Evaluation lemma for `picAddEquivCechOneUnits`. -/
theorem picAddEquivCechOneUnits_apply (X : Scheme.{u}) (a : Additive (LineBundleClass X)) :
    picAddEquivCechOneUnits X a = picToCechOneUnitsHom X a := rfl

/-- Pullback naturality of `picAddEquivCechOneUnits` along any scheme morphism `f : X ⟶ Y`. -/
theorem picAddEquivCechOneUnits_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : Additive (LineBundleClass Y)) :
    (f.base.cechCohomologyPullback 1 (additiveUnitPushHom f).hom).hom
        (picAddEquivCechOneUnits Y a) =
      picAddEquivCechOneUnits X (Additive.ofMul (LineBundleClass.pullback f a.toMul)) := by
  obtain ⟨U, c, hc⟩ := exists_pointOpenCover_mem_range Y a.toMul
  have ha : a = Additive.ofMul (coverUnitCechH1ToPic U.opens U.isOpenCover c) := by rw [hc]; rfl
  rw [ha]
  change (f.base.cechCohomologyPullback 1 (additiveUnitPushHom f).hom).hom
      (picToCechOneUnitsHom Y (Additive.ofMul (coverUnitCechH1ToPic U.opens U.isOpenCover c))) =
    picToCechOneUnitsHom X
      (Additive.ofMul (LineBundleClass.pullback f (coverUnitCechH1ToPic U.opens U.isOpenCover c)))
  rw [picToCechOneUnitsHom_cover,
    pullback_coverUnitCechH1ToPic f U.opens U.isOpenCover (U.isOpenCover.preimage f) c,
    picToCechOneUnitsHom_cover]
  have hnat := ConcreteCategory.congr_hom
    (f.base.toCechCohomology_app_comp_cechCohomologyPullback 1 (additiveUnitPushHom f).hom
      U.opens U.isOpenCover) (coverUnitCechH1ToCechH1 U.opens (Additive.ofMul c))
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans <|
    hnat.trans <| (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg _ (coverUnitCechH1ToCechH1_pullback f U.opens (Additive.ofMul c))

/-- Pullback-functorial étale Hilbert 90: `H¹_ét(X, 𝔾_m) ≃+ Pic(X)` for every scheme `X`. -/
@[expose] def etaleH1GmEquivPic (X : Scheme.{u}) :
    X.smallEtaleGm.H 1 ≃+ Additive (LineBundleClass X) :=
  let eGm : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm).H 1 ≃+
      X.additiveUnitSheaf.H 1 :=
    { toFun := Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).hom 1
      invFun := Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv 1
      left_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }
  ((zariskiToEtaleLerayEdgeGmOneAddEquiv X).symm.trans eGm).trans
    ((cechOneAddEquivSheafH1 X.toTopCat X.additiveUnitSheaf).symm.trans
      (picAddEquivCechOneUnits X).symm)

/-- **Pullback naturality of étale Hilbert 90**: `etaleH1GmEquivPic` intertwines small-étale
cohomology pullback `f^* : H¹_ét(Y, 𝔾_m) →+ H¹_ét(X, 𝔾_m)` with `LineBundleClass.pullback f`. -/
@[simp] theorem etaleH1GmEquivPic_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (x : Y.smallEtaleGm.H 1) :
    etaleH1GmEquivPic X (smallEtaleGmCohomologyPullback f 1 x) =
      Additive.ofMul (LineBundleClass.pullback f (etaleH1GmEquivPic Y x).toMul) := by
  let a := etaleH1GmEquivPic Y x
  have hx : x = (etaleH1GmEquivPic Y).symm a := ((etaleH1GmEquivPic Y).symm_apply_apply x).symm
  rw [hx, AddEquiv.apply_symm_apply]
  apply (etaleH1GmEquivPic X).symm.injective; rw [AddEquiv.symm_apply_apply]
  change smallEtaleGmCohomologyPullback f 1
      (zariskiToEtaleLerayEdge Y Y.smallEtaleGm 1
        (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf Y).inv 1
          (cechOneAddEquivSheafH1 Y.toTopCat Y.additiveUnitSheaf (picAddEquivCechOneUnits Y a)))) =
    zariskiToEtaleLerayEdge X X.smallEtaleGm 1
      (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv 1
        (cechOneAddEquivSheafH1 X.toTopCat X.additiveUnitSheaf
          (picAddEquivCechOneUnits X (Additive.ofMul (LineBundleClass.pullback f a.toMul)))))
  rw [zariskiToEtaleLerayEdge_gm_pullback f 1]
  congr 2
  exact (cechOneAddEquivSheafH1_pullback f.base (additiveUnitPushHom f)
      (picAddEquivCechOneUnits Y a)).symm.trans
    (congrArg (cechOneAddEquivSheafH1 X.toTopCat X.additiveUnitSheaf)
      (picAddEquivCechOneUnits_pullback f a))

end PicToEtaleH1

end PaperLib.AlgebraicGeometry.Cohomology.Etale
