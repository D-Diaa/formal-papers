/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocallyConstant
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.FieldTheory.IsSepClosed

/-!
# QCQS Filtered Colimits, Constant Sheaves, and Torsion Dévissage on the Small Étale Site

This module establishes foundational colimit, constant-sheaf, and dévissage theorems for abelian
sheaves on the small étale site `Scheme.smallEtaleTopology` with cohomology `Sheaf.H`:

1. **Constant sheaves and separably closed fields**:
   `constantSheafIsoLocallyConstantAb` identifies the constant sheaf with locally constant
   sections in every universe; `smallEtalePullbackLocallyConstantIso` commutes pullback with
   locally constant sheaves; `strictHenselianGlobalSectionsIsoClosedStalk` identifies global
   sections on a strictly Henselian local spectrum with the closed-point stalk; and
   `smallEtaleSheafIsoLocallyConstantOfIsSepClosed` shows every sheaf on `(Spec Ω)_ét` over a
   separably closed field `Ω` is constant.
2. **QCQS filtered colimits and coproducts (SGA 4 VII §5.8)**:
   `smallEtaleCohomologyFilteredColimitIso` commutes `H^q_ét(X, -)` with filtered colimits of
   sheaves on any qcqs scheme `X`, yielding vanishing for filtered colimits
   (`subsingleton_H_colimit_of_qcqs`), arbitrary coproducts (`subsingleton_H_sigma_of_qcqs`), and
   `p`-torsion locally constant sheaves (`subsingleton_H_locallyConstant_of_prime_torsion`).
3. **Upward five-lemma reduction and prime-factor dévissage**:
   `bijective_smallEtaleCohomologyPullback_of_shortExact_class`,
   `forall_isNTorsionSheaf_of_prime`, `bijective_smallEtaleCohomologyPullback_of_prime_torsion`,
   and `subsingleton_H_of_isNTorsionSheaf_of_prime`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 2*, LNM 270, Springer, 1972, Exposés VII–VIII.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press, 1980.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open Category (assoc id_comp comp_id)
open scoped TensorProduct Polynomial AlgebraicGeometry.Scheme

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private local instance instHasExtECD (X : Scheme.{u}) : HasExt.{u} (EtSh.{u} X) := inferInstance

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback AddCommGrpCat.{u}

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward AddCommGrpCat.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction AddCommGrpCat.{u}

private abbrev ptEt {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) := Scheme.pointSmallEtale x

private abbrev crH {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom f

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

/-! ### Section 1: Constant Sheaves, Separably Closed Fields, and QCQS Filtered Colimits -/

section ConstantAndFilteredColimits

private lemma mem_smallEtaleTopology_iff_pt {X : Scheme.{u}} {W : X.Etale} (S : Sieve W) :
    S ∈ X.smallEtaleTopology W ↔
      ∀ w : W.left, ∃ (U : X.Etale) (g : U ⟶ W) (u : U.left), S g ∧ g.left u = w := by
  obtain ⟨ι, Z, f, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine ⟨fun h w ↦ ?_, fun h ↦ Set.eq_univ_iff_forall.mpr fun w ↦ ?_⟩
  · obtain ⟨_, ⟨i, rfl⟩, u, hu⟩ := (Set.eq_univ_iff_forall.mp h) w
    exact ⟨Z i, f i, u, ⟨Z i, 𝟙 _, f i, ⟨i⟩, id_comp _⟩, hu⟩
  · obtain ⟨U, g, u, ⟨_, k, _, ⟨i⟩, rfl⟩, hu⟩ := h w
    exact Set.mem_iUnion.mpr ⟨i, k.left u,
      (Scheme.Hom.comp_apply k.left (f i).left u).symm.trans hu⟩

/-- Canonical isomorphism identifying the constant sheaf on `X.smallEtaleTopology` with the
locally constant sheaf `X.smallEtaleLocallyConstantAb M` in any universe `u`. -/
@[expose] def constantSheafIsoLocallyConstantAb (X : Scheme.{u}) (M : Type u)
    [AddCommGroup M] :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of M) ≅
      X.smallEtaleLocallyConstantAb M := by
  let Λ := AddCommGrpCat.of M
  let α : (Functor.const X.Etaleᵒᵖ).obj Λ ⟶
      (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (X.smallEtaleLocallyConstantAb M) :=
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a ↦ LocallyConstant.const U.unop.left a)
        fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl)
      naturality _ _ _ := AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl) }
  have : Presheaf.IsLocallyInjective X.smallEtaleTopology α := ⟨fun {U} a b hab ↦ by
    by_cases hne : Nonempty U.unop.left
    · obtain ⟨u⟩ := hne
      rw [show a = b from congrArg (fun (q : LocallyConstant U.unop.left M) ↦ q u) hab,
        Presheaf.equalizerSieve_self_eq_top]
      exact X.smallEtaleTopology.top_mem _
    · rw [mem_smallEtaleTopology_iff_pt]; intro u; exact (hne ⟨u⟩).elim⟩
  have : Presheaf.IsLocallySurjective X.smallEtaleTopology α := ⟨fun {U} s ↦ by
    rw [mem_smallEtaleTopology_iff_pt]; intro u; let s' : LocallyConstant U.left M := s
    let W : U.left.Opens := ⟨s' ⁻¹' {s' u}, s'.isLocallyConstant {s' u}⟩
    refine ⟨Scheme.Etale.mk (W.ι ≫ U.hom), oMk W.ι rfl trivial, ⟨u, rfl⟩,
      ⟨s' u, LocallyConstant.ext fun ⟨_, hx⟩ ↦ hx.symm⟩, rfl⟩⟩
  let φ := ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _).symm α
  have : IsIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map α) := by
    have := X.hasSheafCompose_smallEtaleTopology (forget AddCommGrpCat.{u})
    rw [← GrothendieckTopology.W_iff,
      (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).W_iff (A := AddCommGrpCat.{u})]
    intro Φ
    rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{u}), isIso_iff_bijective]
    exact Φ.obj.toPresheafFiber_map_bijective α
  have : IsIso ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).counit.app
      (X.smallEtaleLocallyConstantAb M)) :=
    isIso_sheafificationAdjunction_counit (X.smallEtaleLocallyConstantAb M)
  have : IsIso φ := inferInstanceAs (IsIso ((presheafToSheaf _ _).map α ≫
    (sheafificationAdjunction _ _).counit.app (X.smallEtaleLocallyConstantAb M)))
  exact asIso φ

/-- For any morphism `f : X ⟶ Y`, pulling back `Y.smallEtaleLocallyConstantAb M` yields
`X.smallEtaleLocallyConstantAb M`. -/
@[expose] def smallEtalePullbackLocallyConstantIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Type u) [AddCommGroup M] :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (Y.smallEtaleLocallyConstantAb M) ≅
      X.smallEtaleLocallyConstantAb M :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  (f.smallEtalePullback AddCommGrpCat.{u}).mapIso
      (constantSheafIsoLocallyConstantAb Y M).symm ≪≫
    (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of M)) ≪≫
    constantSheafIsoLocallyConstantAb X M

/-- On `Spec A` for a strictly Henselian local ring `A`, evaluation at global sections is
isomorphic to taking the geometric stalk at the closed point `Spec κ(A) ⟶ Spec A`. -/
@[expose] def strictHenselianGlobalSectionsIsoClosedStalk (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of A))))) ≅
      (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).sheafFiber.obj
        F := by
  let S := Spec (.of A)
  let s : Spec (.of (IsLocalRing.ResidueField A)) ⟶ S :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let Φ := Scheme.pointSmallEtale s
  let T : S.Etale := Scheme.Etale.mk (𝟙 S)
  let tPt : Φ.fiber.obj T := Over.homMk s (comp_id s)
  let secHom (V : S.Etale) (v : Φ.fiber.obj V) : T ⟶ V :=
    MorphismProperty.Over.homMk (exists_section_of_strictHenselian A V v.left (Over.w v)).choose
      ((exists_section_of_strictHenselian A V v.left (Over.w v)).choose_spec.1.trans
        (id_comp _).symm) trivial
  let f : F.obj.obj (op T) ⟶ Φ.presheafFiber.obj F.obj := Φ.toPresheafFiber T tPt F.obj
  let g : Φ.presheafFiber.obj F.obj ⟶ F.obj.obj (op T) :=
    Φ.presheafFiberDesc (P := F.obj) (fun V v ↦ F.obj.map (secHom V v).op) fun {V W} φ v ↦ by
      let σV := (exists_section_of_strictHenselian A V v.left (Over.w v)).choose
      have hσV := (exists_section_of_strictHenselian A V v.left (Over.w v)).choose_spec
      let w : Φ.fiber.obj W := Φ.fiber.map φ v
      let σW := (exists_section_of_strictHenselian A W w.left (Over.w w)).choose
      have hσW := (exists_section_of_strictHenselian A W w.left (Over.w w)).choose_spec
      have hs_pt : s default = IsLocalRing.closedPoint A := PrimeSpectrum.ext <| by
        change Ideal.comap (IsLocalRing.residue A) ⊥ = IsLocalRing.maximalIdeal A
        rw [← RingHom.ker_eq_comap_bot]; exact IsLocalRing.ker_residue
      have heq : σV ≫ φ.left = σW := by
        have : Etale W.hom := W.prop
        refine eq_of_etale_localRing_closedPoint W.hom s hs_pt ?_ ?_
        · rw [assoc, MorphismProperty.Over.w φ, hσV.1, hσW.1]
        · rw [← assoc, hσV.2, hσW.2]; rfl
      rw [← F.obj.map_comp, ← op_comp]; congr 2; exact MorphismProperty.Over.Hom.ext heq
  have hfg : f ≫ g = 𝟙 _ := by
    dsimp only [f, g]
    rw [Φ.toPresheafFiber_presheafFiberDesc (P := F.obj) (fun V v ↦ F.obj.map (secHom V v).op) _
      T tPt]
    have hT : secHom T tPt = 𝟙 T := (Scheme.Etale.mkIdTerminal S).hom_ext _ _
    rw [hT, op_id, F.obj.map_id]
  have hgf : g ≫ f = 𝟙 _ := by
    refine Φ.presheafFiber_hom_ext fun V v ↦ ?_
    rw [comp_id, ← assoc,
      Φ.toPresheafFiber_presheafFiberDesc (P := F.obj) (fun V v ↦ F.obj.map (secHom V v).op) _ V v]
    have hm : Φ.fiber.map (secHom V v) tPt = v := Over.OverMorphism.ext
      (exists_section_of_strictHenselian A V v.left (Over.w v)).choose_spec.2
    have hw := Φ.toPresheafFiber_w (secHom V v) tPt F.obj
    rwa [hm] at hw
  exact ⟨f, g, hfg, hgf⟩

/-- The forward map of `strictHenselianGlobalSectionsIsoClosedStalk` is evaluation into the closed
stalk `toPresheafFiber`. -/
@[simp] theorem strictHenselianGlobalSectionsIsoClosedStalk_hom (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :
    (strictHenselianGlobalSectionsIsoClosedStalk A F).hom =
      (Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).toPresheafFiber
        (Scheme.Etale.mk (𝟙 (Spec (.of A))))
        (CategoryTheory.Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))
          (Category.comp_id _))
        F.obj := rfl

/-- On `Spec Ω` for a separably closed field `Ω`, every small-étale abelian sheaf is canonically
isomorphic to the constant sheaf on its global sections. -/
@[expose] def smallEtaleSheafIsoConstOfIsSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (G : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u}) :
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u}).obj
        (G.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω)))))) ≅ G := by
  let S := Spec (.of Ω)
  let hT := Scheme.Etale.mkIdTerminal S
  let adj := constantSheafAdj S.smallEtaleTopology AddCommGrpCat.{u} hT
  let φ := adj.counit.app G
  have hIso : IsIso φ := IsIso.mk (by
    suffices h : IsIso φ from h.out
    refine isIso_of_stalks_isIso φ fun Ω' _ _ x ↦ ?_
    have : IsSepClosed (IsLocalRing.ResidueField Ω) :=
      IsSepClosed.of_ringEquiv (RingEquiv.ofBijective (IsLocalRing.residue Ω)
        ⟨(IsLocalRing.residue Ω).injective, Ideal.Quotient.mk_surjective⟩)
    let res : Spec (.of (IsLocalRing.ResidueField Ω)) ⟶ S :=
      Spec.map (crH (IsLocalRing.residue Ω))
    let g₁ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint S := ⟨Ω', x⟩
    let g₂ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint S := ⟨Ω, 𝟙 S⟩
    let g₃ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint S :=
      ⟨IsLocalRing.ResidueField Ω, res⟩
    let ePt : g₁ ⟶ g₂ := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.homMk x (comp_id x)
    let eRes : g₃ ⟶ g₂ := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.homMk res (comp_id res)
    let isoPt : ptEt x ≅ ptEt (𝟙 S) :=
      @asIso _ _ (ptEt x) (ptEt (𝟙 S))
        ((TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor S).map ePt)
        (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.isIso_toPointFunctor_map ePt)
    let isoRes : ptEt res ≅ ptEt (𝟙 S) :=
      @asIso _ _ (ptEt res) (ptEt (𝟙 S))
        ((TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor S).map eRes)
        (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.isIso_toPointFunctor_map eRes)
    have hconj {Φ₁ Φ₂ : S.smallEtaleTopology.Point} (e : Φ₁ ≅ Φ₂)
        (h₂ : IsIso (Φ₂.sheafFiber.map φ)) : IsIso (Φ₁.sheafFiber.map φ) := by
      have hinv := e.inv.sheafFiber.naturality φ
      have hhi (H : EtSh.{u} S) : e.inv.sheafFiber.app H ≫ e.hom.sheafFiber.app H = 𝟙 _ := by
        change (e.inv.sheafFiber ≫ e.hom.sheafFiber).app H = 𝟙 _
        rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
          GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl
      have hih (H : EtSh.{u} S) : e.hom.sheafFiber.app H ≫ e.inv.sheafFiber.app H = 𝟙 _ := by
        change (e.hom.sheafFiber ≫ e.inv.sheafFiber).app H = 𝟙 _
        rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
          GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl
      let H₀ : EtSh.{u} S := ((sheafSections S.smallEtaleTopology Ab.{u}).obj
        (op (Scheme.Etale.mk (𝟙 S))) ⋙ constantSheaf S.smallEtaleTopology Ab.{u}).obj G
      have hcomp : Φ₁.sheafFiber.map φ =
          e.inv.sheafFiber.app H₀ ≫ Φ₂.sheafFiber.map φ ≫ e.hom.sheafFiber.app G := by
        rw [← assoc, ← hinv, assoc]
        dsimp only [Functor.id_obj]
        rw [hhi G, comp_id]
      have : IsIso (e.hom.sheafFiber.app G) := ⟨e.inv.sheafFiber.app G, hih G, hhi G⟩
      have : IsIso (e.inv.sheafFiber.app H₀) := ⟨e.hom.sheafFiber.app H₀, hhi H₀, hih H₀⟩
      rw [hcomp]; infer_instance
    refine hconj isoPt (hconj isoRes.symm ?_)
    have hsq : (strictHenselianGlobalSectionsIsoClosedStalk Ω _).hom ≫
        (ptEt res).sheafFiber.map φ =
        φ.hom.app (op (Scheme.Etale.mk (𝟙 S))) ≫
          (strictHenselianGlobalSectionsIsoClosedStalk Ω G).hom := by
      rw [strictHenselianGlobalSectionsIsoClosedStalk_hom,
        strictHenselianGlobalSectionsIsoClosedStalk_hom]
      exact (ptEt res).toPresheafFiber_naturality φ.hom (Scheme.Etale.mk (𝟙 S))
        (Over.homMk res (comp_id res))
    have hφT : IsIso (φ.hom.app (op (Scheme.Etale.mk (𝟙 S)))) := by
      let M := G.obj.obj (op (Scheme.Etale.mk (𝟙 S)))
      have hcomp : adj.unit.app M ≫ φ.hom.app (op (Scheme.Etale.mk (𝟙 S))) = 𝟙 _ :=
        adj.right_triangle_components G
      have hu : IsIso (adj.unit.app M) := by
        let eLC := constantSheafIsoLocallyConstantAb S M
        let constMap : M ⟶ (S.smallEtaleLocallyConstantAb M).obj.obj
            (op (Scheme.Etale.mk (𝟙 S))) :=
          AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a : M ↦ LocallyConstant.const S a)
            fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl)
        have hcomp2 : adj.unit.app M ≫ eLC.hom.hom.app (op (Scheme.Etale.mk (𝟙 S))) =
            constMap := by
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro a
          let α : (Functor.const S.Etaleᵒᵖ).obj M ⟶
              (sheafToPresheaf S.smallEtaleTopology Ab.{u}).obj
                (S.smallEtaleLocallyConstantAb M) :=
            { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
                (fun b : M ↦ LocallyConstant.const U.unop.left b)
                fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl)
              naturality _ _ _ := AddCommGrpCat.hom_ext
                (AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl) }
          have h1 := ((sheafificationAdjunction S.smallEtaleTopology Ab.{u}).homEquiv
            ((Functor.const S.Etaleᵒᵖ).obj M) (S.smallEtaleLocallyConstantAb M)).apply_symm_apply α
          exact cH (NatTrans.congr_app h1 (op (Scheme.Etale.mk (𝟙 S)))) a
        have hSub : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
        let x₀ : S := IsLocalRing.closedPoint Ω
        have hbij : Function.Bijective constMap :=
          ⟨fun a b h ↦ congrFun (congrArg DFunLike.coe
            (show (LocallyConstant.const S a : LocallyConstant S M) =
              LocallyConstant.const S b from h)) x₀,
           fun c ↦ let c' : LocallyConstant S M := c
            ⟨c' x₀, LocallyConstant.ext fun y ↦ congrArg c' (hSub.elim x₀ y)⟩⟩
        have : IsIso (adj.unit.app M ≫ eLC.hom.hom.app (op (Scheme.Etale.mk (𝟙 S)))) :=
          hcomp2 ▸ (ConcreteCategory.isIso_iff_bijective constMap).mpr hbij
        exact IsIso.of_isIso_comp_right (adj.unit.app M)
          (eLC.hom.hom.app (op (Scheme.Etale.mk (𝟙 S))))
      have hinv : φ.hom.app (op (Scheme.Etale.mk (𝟙 S))) = inv (adj.unit.app M) :=
        (IsIso.eq_inv_comp _).mpr hcomp
      rw [hinv]; infer_instance
    have : IsIso ((strictHenselianGlobalSectionsIsoClosedStalk Ω _).hom ≫
        (ptEt res).sheafFiber.map φ) := by rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_left (strictHenselianGlobalSectionsIsoClosedStalk Ω _).hom
      ((ptEt res).sheafFiber.map φ))
  exact asIso φ

/-- Every abelian small-étale sheaf on `Spec Ω` for a separably closed field `Ω` is isomorphic to
the locally constant sheaf attached to its global sections. -/
@[expose] def smallEtaleSheafIsoLocallyConstantOfIsSepClosed (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (G : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u}) :
    G ≅ (Spec (.of Ω)).smallEtaleLocallyConstantAb
      (G.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω)))))) :=
  (smallEtaleSheafIsoConstOfIsSepClosed Ω G).symm ≪≫
    constantSheafIsoLocallyConstantAb (Spec (.of Ω)) _

section QCQSFilteredColimit

private lemma filtExAb {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Ab.{u}) (x : ToType (colimit F)) :
    ∃ (j : J) (y : F.obj j), colimit.ι F j y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget Ab.{u}) (colimit.isColimit F))
    x

private lemma filtZeroAb {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Ab.{u}) {j : J} {y : F.obj j} (h : colimit.ι F j y = 0) :
    ∃ (k : J) (f : j ⟶ k), F.map f y = 0 := by
  obtain ⟨k, f₁, f₂, h12⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (forget Ab.{u}) (colimit.isColimit F))).mp
    (show colimit.ι F j y = colimit.ι F j 0 by rw [h, map_zero])
  exact ⟨IsFiltered.coeq f₁ f₂, f₁ ≫ IsFiltered.coeqHom f₁ f₂, by
    rw [F.map_comp, ConcreteCategory.comp_apply,
      show F.map f₁ y = F.map f₂ 0 from h12, map_zero, map_zero]⟩

private lemma filtBndAb {J : Type u} [SmallCategory J] [IsFiltered J] {α : Type*}
    (s : Finset α) (j₀ : J) (k : α → J) (f : ∀ a, j₀ ⟶ k a) :
    ∃ (l : J) (u : j₀ ⟶ l), ∀ a ∈ s, ∃ h : k a ⟶ l, f a ≫ h = u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨j₀, 𝟙 j₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨l₁, u₁, hu₁⟩ := ih
    let e₁ := IsFiltered.leftToMax l₁ (k a)
    let e₂ := IsFiltered.rightToMax l₁ (k a)
    let q := IsFiltered.coeqHom (u₁ ≫ e₁) (f a ≫ e₂)
    refine ⟨IsFiltered.coeq (u₁ ≫ e₁) (f a ≫ e₂), (u₁ ≫ e₁) ≫ q, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ⟨e₂ ≫ q, by rw [← assoc, ← IsFiltered.coeq_condition]⟩
    · obtain ⟨h, hh⟩ := hu₁ b hbs; exact ⟨h ≫ e₁ ≫ q, by rw [← assoc, ← assoc, hh]⟩

private def colimitSectionsIsoQCQS {X : Scheme.{u}} {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ EtSh.{u} X) (U : PaperLib.EtaleCohomology.EtaleQCQS X) :
    { e : colimit (D ⋙ (sheafSections X.smallEtaleTopology Ab.{u}).obj (op U.obj)) ≅
        (colimit D).obj.obj (op U.obj) //
      ∀ j, colimit.ι (D ⋙ (sheafSections X.smallEtaleTopology Ab.{u}).obj (op U.obj)) j ≫ e.hom =
        (colimit.ι D j).hom.app (op U.obj) } := by
  classical
  have := PaperLib.EtaleCohomology.isGrothendieckAbelian_smallEtaleTopology X
  let qT := PaperLib.EtaleCohomology.qcqsEtaleTopology X
  let R := (PaperLib.EtaleCohomology.EtaleQCQS.ι X).sheafPushforwardContinuous Ab.{u} qT
    X.smallEtaleTopology
  have := Functor.isEquivalence_of_isOneHypercoverDense (PaperLib.EtaleCohomology.EtaleQCQS.ι X)
    qT X.smallEtaleTopology Ab.{u}
  let adjR := R.asEquivalence.toAdjunction
  have : PreservesColimit D R :=
    (adjR.leftAdjoint_preservesColimits.preservesColimitsOfShape (J := J)).preservesColimit
  let D0 := D ⋙ R ⋙ sheafToPresheaf qT Ab.{u}
  let P : (PaperLib.EtaleCohomology.EtaleQCQS X)ᵒᵖ ⥤ Ab.{u} := colimit D0
  let sF (W : PaperLib.EtaleCohomology.EtaleQCQS X) :=
    D ⋙ (sheafSections X.smallEtaleTopology Ab.{u}).obj (op W.obj)
  let E (W : PaperLib.EtaleCohomology.EtaleQCQS X) :=
    (evaluation (PaperLib.EtaleCohomology.EtaleQCQS X)ᵒᵖ Ab.{u}).obj (op W)
  let ev (W : PaperLib.EtaleCohomology.EtaleQCQS X) : P.obj (op W) ≅ colimit (sF W) :=
    preservesColimitIso (E W) D0 ≪≫ HasColimit.isoOfNatIso (NatIso.ofComponents
      (F := D0 ⋙ E W) (G := sF W) (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm)
  have hev_ι (W) (j : J) : (colimit.ι D0 j).app (op W) ≫ (ev W).hom = colimit.ι (sF W) j :=
    (assoc _ _ _).symm.trans <| (cA (· ≫ _) (ι_preservesColimitIso_hom (E W) D0 j)).trans <|
      (ι_colimMap _ j).trans (id_comp _)
  let secMap {W₁ W₂ : PaperLib.EtaleCohomology.EtaleQCQS X} (g : W₁ ⟶ W₂) : sF W₂ ⟶ sF W₁ :=
    ⟨fun j ↦ (D.obj j).obj.map g.hom.op, fun _ _ α ↦ ((D.map α).hom.naturality g.hom.op).symm⟩
  have hev_nat {W₁ W₂ : PaperLib.EtaleCohomology.EtaleQCQS X} (g : W₁ ⟶ W₂) :
      P.map g.op ≫ (ev W₁).hom = (ev W₂).hom ≫ colimMap (secMap g) := by
    rw [← cancel_epi (ev W₂).inv, Iso.inv_hom_id_assoc]
    refine colimit.hom_ext fun j ↦ ?_
    exact (cA (· ≫ _) (hev_ι W₂ j).symm).trans <| (assoc _ _ _).trans <|
      (cA (_ ≫ ·) (Iso.hom_inv_id_assoc (ev W₂) _)).trans <|
      (NatTrans.naturality_assoc (colimit.ι D0 j) g.op (ev W₁).hom).symm.trans <|
      (cA (_ ≫ ·) (hev_ι W₁ j)).trans (ι_colimMap (secMap g) j).symm
  have hP : Presheaf.IsSheaf qT P := by
    refine PaperLib.EtaleCohomology.isSheaf_qcqsEtaleTopology_of_fin_cover P ?_ ?_
    · intro W m V f hcov s hs
      obtain ⟨j₀, s₀, hs₀⟩ := filtExAb _ ((ev W).hom s)
      have hzero (a : Fin m) : ∃ (k : J) (u : j₀ ⟶ k),
          (D.obj k).obj.map (f a).hom.op ((D.map u).hom.app (op W.obj) s₀) = 0 := by
        obtain ⟨k, u, hu⟩ := filtZeroAb _ ((cH (ι_colimMap (secMap (f a)) j₀) s₀).symm.trans <|
          (cA (colimMap (secMap (f a))) hs₀).trans <|
          (cH (hev_nat (f a)) s).symm.trans (by rw [ConcreteCategory.comp_apply, hs a, map_zero]))
        exact ⟨k, u, (cH ((D.map u).hom.naturality (f a).hom.op) s₀).symm.trans hu⟩
      choose k u hu using hzero
      obtain ⟨l, v, hv⟩ := filtBndAb Finset.univ j₀ k u
      have hsl : (D.map v).hom.app (op W.obj) s₀ = 0 :=
        sh_sep_smallEtale (D.obj l) (fun a ↦ (V a).obj) (fun a ↦ (f a).hom) hcov fun a ↦ by
          obtain ⟨h, hh⟩ := hv a (Finset.mem_univ a); rw [← hh, D.map_comp]
          exact (cH ((D.map h).hom.naturality (f a).hom.op) _).symm.trans
            ((cA _ (hu a)).trans (map_zero ((D.map h).hom.app (op (V a).obj)).hom))
      apply (AddCommGrpCat.mono_iff_injective (ev W).hom).1 inferInstance
      rw [map_zero, ← hs₀, ← cH (colimit.w (sF W) v) s₀]
      exact (cA (colimit.ι (sF W) l) hsl).trans (map_zero _)
    · intro W m V f hcov x hx
      choose j₀ x₀ hx₀ using fun a ↦ filtExAb _ ((ev (V a)).hom (x a))
      obtain ⟨j₁, hj₁⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j₀)
      let t₀ (a : Fin m) : j₀ a ⟶ j₁ := (hj₁ (Finset.mem_image_of_mem j₀ (Finset.mem_univ a))).some
      let y (a : Fin m) := (D.map (t₀ a)).hom.app (op (V a).obj) (x₀ a)
      have hy (a : Fin m) : colimit.ι (sF (V a)) j₁ (y a) = (ev (V a)).hom (x a) :=
        (cH (colimit.w (sF (V a)) (t₀ a)) (x₀ a)).trans (hx₀ a)
      have hpair (p : Fin m × Fin m) : ∃ (k : J) (u : j₁ ⟶ k),
          (D.obj k).obj.map (pullback.fst (f p.1).hom (f p.2).hom).op
              ((D.map u).hom.app (op (V p.1).obj) (y p.1)) =
            (D.obj k).obj.map (pullback.snd (f p.1).hom (f p.2).hom).op
              ((D.map u).hom.app (op (V p.2).obj) (y p.2)) := by
        let q1 := pullback.fst (f p.1).hom (f p.2).hom
        let q2 := pullback.snd (f p.1).hom (f p.2).hom
        have hQ : PaperLib.EtaleCohomology.isQCQSEtale X (pullback (f p.1).hom (f p.2).hom) := by
          rw [PaperLib.EtaleCohomology.isQCQSEtale_iff]
          have hW := (PaperLib.EtaleCohomology.isQCQSEtale_iff W.obj).mp W.property
          have h1 := (PaperLib.EtaleCohomology.isQCQSEtale_iff (V p.1).obj).mp (V p.1).property
          have h2 := (PaperLib.EtaleCohomology.isQCQSEtale_iff (V p.2).obj).mp (V p.2).property
          have := h1.1; have := h1.2; have := h2.1; have := h2.2; have := hW.2
          let ePb : (pullback (f p.1).hom (f p.2).hom).left ≅
              (pullback (f p.1).hom.left (f p.2).hom.left : Scheme.{u}) :=
            PreservesPullback.iso (Scheme.Etale.forget X ⋙ Over.forget X) (f p.1).hom (f p.2).hom
          have : CompactSpace ↥(pullback (f p.1).hom.left (f p.2).hom.left : Scheme.{u}) :=
            PaperLib.EtaleCohomology.compactSpace_pullback_of_qcqs (f p.1).hom.left (f p.2).hom.left
          have : QuasiSeparatedSpace ↥(pullback (f p.1).hom.left (f p.2).hom.left : Scheme.{u}) :=
            PaperLib.EtaleCohomology.quasiSeparatedSpace_pullback_of_qcqs (f p.1).hom.left
              (f p.2).hom.left
          exact ⟨QuasiCompact.compactSpace_of_compactSpace ePb.hom,
            quasiSeparatedSpace_of_quasiSeparated ePb.hom⟩
        let Q : PaperLib.EtaleCohomology.EtaleQCQS X := ⟨pullback (f p.1).hom (f p.2).hom, hQ⟩
        let mq1 : Q ⟶ V p.1 := ObjectProperty.homMk q1
        let mq2 : Q ⟶ V p.2 := ObjectProperty.homMk q2
        have hstep (a : Fin m) (q : Q ⟶ V a) :
            colimit.ι (sF Q) j₁ ((D.obj j₁).obj.map q.hom.op (y a)) =
              (ev Q).hom (P.map q.op (x a)) :=
          (cH (ι_colimMap (secMap q) j₁) (y a)).symm.trans <|
            (cA (colimMap (secMap q)) (hy a)).trans (cH (hev_nat q) (x a)).symm
        obtain ⟨k, u, hu⟩ := filtZeroAb (sF Q) (show colimit.ι (sF Q) j₁
            ((D.obj j₁).obj.map mq1.hom.op (y p.1) - (D.obj j₁).obj.map mq2.hom.op (y p.2)) = 0 by
          rw [map_sub, sub_eq_zero, hstep p.1 mq1, hstep p.2 mq2,
            hx p.1 p.2 Q mq1 mq2 (ObjectProperty.hom_ext _ pullback.condition)])
        exact ⟨k, u, sub_eq_zero.mp <| (congrArg₂ (· - ·)
          (cH ((D.map u).hom.naturality q1.op) (y p.1)).symm
          (cH ((D.map u).hom.naturality q2.op) (y p.2)).symm).trans
          ((map_sub ((D.map u).hom.app (op Q.obj)).hom _ _).symm.trans hu)⟩
      choose k u hu using hpair
      obtain ⟨l, v, hv⟩ := filtBndAb Finset.univ j₁ k u
      obtain ⟨s_l, hs_l⟩ := sh_glue_smallEtale (D.obj l) (fun a ↦ (V a).obj) (fun a ↦ (f a).hom)
        hcov (fun a ↦ (D.map v).hom.app (op (V a).obj) (y a)) fun a b ↦ by
          obtain ⟨h, hh⟩ := hv (a, b) (Finset.mem_univ _); rw [← hh, D.map_comp]
          exact (cH ((D.map h).hom.naturality (pullback.fst (f a).hom (f b).hom).op) _).symm.trans
            ((cA ((D.map h).hom.app _) (hu (a, b))).trans
              (cH ((D.map h).hom.naturality (pullback.snd (f a).hom (f b).hom).op) _))
      refine ⟨(ev W).inv (colimit.ι (sF W) l s_l), fun a ↦
        (AddCommGrpCat.mono_iff_injective (ev (V a)).hom).1 inferInstance ?_⟩
      exact (cH (hev_nat (f a)) _).trans <|
        (cA (colimMap (secMap (f a))) (cH (ev W).inv_hom_id _)).trans <|
        (cH (ι_colimMap (secMap (f a)) l) s_l).trans <|
        (cA (colimit.ι (sF (V a)) l) (hs_l a)).trans <|
        (cH (colimit.w (sF (V a)) v) (y a)).trans (hy a)
  let cS : Cocone (D ⋙ R) := ⟨⟨P, hP⟩, ⟨fun j ↦ ⟨colimit.ι D0 j⟩,
    fun _ _ f ↦ ObjectProperty.hom_ext _ (colimit.w D0 f)⟩⟩
  let hcS : IsColimit cS := isColimitOfReflects (sheafToPresheaf qT Ab.{u}) (colimit.isColimit _)
  let hPR := isColimitOfPreserves R (colimit.isColimit D)
  let eC := hPR.coconePointUniqueUpToIso hcS
  refine ⟨(ev U).symm ≪≫ ((sheafSections qT Ab.{u}).obj (op U)).mapIso eC.symm, fun j ↦
    (assoc _ _ _).symm.trans <|
    (cA (· ≫ eC.inv.hom.app _) ((Iso.comp_inv_eq (ev U)).mpr (hev_ι U j).symm)).trans <|
    cA (fun α : R.obj (D.obj j) ⟶ R.obj (colimit D) ↦ α.hom.app _)
      (hPR.comp_coconePointUniqueUpToIso_inv hcS j)⟩

private lemma qcqs_pi_over_etale {X : Scheme.{u}} {U : X.Etale}
    (hU : PaperLib.EtaleCohomology.isQCQSEtale X U) {m : ℕ}
    (V : ULift.{u} (Fin m) → Over U) (hV : ∀ a, PaperLib.EtaleCohomology.isQCQSEtale X (V a).left)
    (k : ℕ) (a : Fin (k + 1) → ULift.{u} (Fin m)) :
    PaperLib.EtaleCohomology.isQCQSEtale X (∏ᶜ fun j : Fin (k + 1) ↦ V (a j)).left := by
  induction k with
  | zero =>
    let _ : Unique (Fin 1) := Fin.instUnique
    let e := productUniqueIso (fun j : Fin 1 ↦ V (a j))
    have : IsIso ((Over.forget U).map e.hom) := (Over.forget U).map_isIso e.hom
    have : IsIso e.hom.left.left :=
      (Scheme.Etale.forget X ⋙ Over.forget X).map_isIso ((Over.forget U).map e.hom)
    have h0 := (PaperLib.EtaleCohomology.isQCQSEtale_iff (V (a default)).left).mp (hV (a default))
    have : CompactSpace (V (a default)).left.left := h0.1
    have : QuasiSeparatedSpace (V (a default)).left.left := h0.2
    rw [PaperLib.EtaleCohomology.isQCQSEtale_iff]
    exact ⟨QuasiCompact.compactSpace_of_compactSpace e.hom.left.left,
      quasiSeparatedSpace_of_quasiSeparated e.hom.left.left⟩
  | succ k ih =>
    let P := ∏ᶜ fun j : Fin (k + 1) ↦ V (a j.castSucc)
    let Q := V (a (Fin.last (k + 1)))
    have hP := (PaperLib.EtaleCohomology.isQCQSEtale_iff P.left).mp (ih fun j ↦ a j.castSucc)
    have hQ := (PaperLib.EtaleCohomology.isQCQSEtale_iff Q.left).mp (hV (a (Fin.last (k + 1))))
    have hU' := (PaperLib.EtaleCohomology.isQCQSEtale_iff U).mp hU
    let pb : Over U := Over.mk (pullback.fst P.hom Q.hom ≫ P.hom)
    let qP : pb ⟶ P := Over.homMk (pullback.fst P.hom Q.hom) rfl
    let qQ : pb ⟶ Q := Over.homMk (pullback.snd P.hom Q.hom) pullback.condition.symm
    let cPb : Fan fun j : Fin (k + 2) ↦ V (a j) :=
      Fan.mk pb fun j ↦ Fin.lastCases qQ (fun i ↦ qP ≫ Pi.π _ i) j
    have hcL : cPb.proj (Fin.last (k + 1)) = qQ := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_last ..
    have hcC (i : Fin (k + 1)) : cPb.proj i.castSucc = qP ≫ Pi.π _ i := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_castSucc ..
    let fk (s : Fan fun j : Fin (k + 2) ↦ V (a j)) :=
      Fan.mk s.pt fun j : Fin (k + 1) ↦ s.proj j.castSucc
    let hLim : IsLimit cPb := Fan.IsLimit.mk cPb
      (fun s ↦ Over.homMk (pullback.lift (Pi.lift fun i ↦ s.proj i.castSucc : s.pt ⟶ P).left
        (s.proj (Fin.last _)).left ((Over.w _).trans (Over.w _).symm))
        (by change pullback.lift _ _ _ ≫ pullback.fst P.hom Q.hom ≫ P.hom = _
            rw [pullback.lift_fst_assoc]; exact Over.w _))
      (fun s j ↦ Fin.lastCases (by
        rw [hcL]; exact Over.OverMorphism.ext (pullback.lift_snd _ _ _))
        (fun i ↦ by
          rw [hcC i]
          exact Over.OverMorphism.ext <| (pullback.lift_fst_assoc _ _ _ _).trans
            (cA Over.Hom.left (limit.lift_π (fk s) ⟨i⟩))) j)
      (fun s m hm ↦ Over.OverMorphism.ext <| pullback.hom_ext
        ((cA Over.Hom.left (Pi.hom_ext _ _ fun (i : Fin (k + 1)) ↦
          (assoc m qP _).trans <| ((hcC i ▸ hm i.castSucc) : m ≫ qP ≫ _ = _).trans
            (limit.lift_π (fk s) ⟨i⟩).symm)).trans (pullback.lift_fst _ _ _).symm)
        ((cA Over.Hom.left ((hcL ▸ hm (Fin.last (k + 1))) : m ≫ qQ = _)).trans
          (pullback.lift_snd _ _ _).symm))
    let e := (limit.isLimit _).conePointUniqueUpToIso hLim
    have : IsIso ((Over.forget U).map e.hom) := (Over.forget U).map_isIso e.hom
    have : IsIso e.hom.left.left :=
      (Scheme.Etale.forget X ⋙ Over.forget X).map_isIso ((Over.forget U).map e.hom)
    let ePb : pb.left.left ≅ pullback P.hom.left Q.hom.left :=
      PreservesPullback.iso (Scheme.Etale.forget X ⋙ Over.forget X) P.hom Q.hom
    have : CompactSpace P.left.left := hP.1
    have : QuasiSeparatedSpace P.left.left := hP.2
    have : CompactSpace Q.left.left := hQ.1
    have : QuasiSeparatedSpace Q.left.left := hQ.2
    have : QuasiSeparatedSpace U.left := hU'.2
    have : CompactSpace (pullback P.hom.left Q.hom.left : Scheme.{u}) :=
      PaperLib.EtaleCohomology.compactSpace_pullback_of_qcqs P.hom.left Q.hom.left
    have : QuasiSeparatedSpace (pullback P.hom.left Q.hom.left : Scheme.{u}) :=
      PaperLib.EtaleCohomology.quasiSeparatedSpace_pullback_of_qcqs P.hom.left Q.hom.left
    have : CompactSpace cPb.pt.left.left :=
      QuasiCompact.compactSpace_of_compactSpace ePb.hom
    have : QuasiSeparatedSpace cPb.pt.left.left :=
      quasiSeparatedSpace_of_quasiSeparated ePb.hom
    rw [PaperLib.EtaleCohomology.isQCQSEtale_iff]
    exact ⟨QuasiCompact.compactSpace_of_compactSpace e.hom.left.left,
      quasiSeparatedSpace_of_quasiSeparated e.hom.left.left⟩

private lemma subsingleton_H_succ_colimit_injective {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {J : Type u} [SmallCategory J] [IsFiltered J]
    (I : J ⥤ EtSh.{u} X) (hI : ∀ j, Injective (I.obj j)) (q : ℕ) :
    Subsingleton ((colimit I).H (q + 1)) := by
  have : IsGrothendieckAbelian (EtSh.{u} X) :=
    PaperLib.EtaleCohomology.isGrothendieckAbelian_smallEtaleTopology X
  let P : X.Etale → Prop := PaperLib.EtaleCohomology.isQCQSEtale X
  let Cov : ∀ {U : X.Etale} {m : ℕ}, (ULift.{u} (Fin m) → Over U) → Prop :=
    fun V ↦ ∀ a, P (V a).left
  have hRef : ∀ (U : X.Etale), P U → ∀ {R : Sieve U}, R ∈ X.smallEtaleTopology U →
      ∃ (m : ℕ) (V : ULift.{u} (Fin m) → Over U), Cov V ∧
        (⋃ a, Set.range (V a).hom.left = Set.univ) ∧ ∀ a, R (V a).hom := by
    intro U hPU R hR
    have hU := (PaperLib.EtaleCohomology.isQCQSEtale_iff U).mp hPU
    have : CompactSpace U.left := hU.1
    obtain ⟨m, W, f, hWf, hcov⟩ :=
      PaperLib.EtaleCohomology.exists_fin_affine_etale_cover_of_mem_smallEtaleTopology hR
    refine ⟨m, fun a ↦ Over.mk (f a.down), fun a ↦ ?_, ?_, fun a ↦ (hWf a.down).2.1⟩
    · have : IsAffine (Over.mk (f a.down)).left.left := (hWf a.down).1
      dsimp only [P]; rw [PaperLib.EtaleCohomology.isQCQSEtale_iff]
      exact ⟨inferInstance, inferInstance⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i, Set.range (f i).left := hcov.symm ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨ULift.up i, hi⟩
  have hCech : ∀ (U : X.Etale), P U → ∀ (m : ℕ) (V : ULift.{u} (Fin m) → Over U), Cov V →
      ∀ n : ℕ, ((cechComplexFunctor V).obj ((colimit I).over U).obj).ExactAt (n + 1) := by
    intro U hPU m V hV n
    let ovF := X.smallEtaleTopology.overPullback Ab.{u} U
    let D' : J ⥤ CochainComplex Ab.{u} ℕ :=
      { obj j := (cechComplexFunctor V).obj ((I.obj j).over U).obj
        map f := (cechComplexFunctor V).map (ovF.map (I.map f)).hom
        map_id j := by
          change (cechComplexFunctor V).map (ovF.map (I.map (𝟙 j))).hom = 𝟙 _
          rw [I.map_id, ovF.map_id]; exact (cechComplexFunctor V).map_id _
        map_comp f g := by
          change (cechComplexFunctor V).map (ovF.map (I.map (f ≫ g))).hom = _
          rw [I.map_comp, ovF.map_comp]; exact (cechComplexFunctor V).map_comp _ _ }
    let C := (cechComplexFunctor V).obj ((colimit I).over U).obj
    let cC : Cocone D' :=
      { pt := C
        ι :=
          { app j := (cechComplexFunctor V).map (ovF.map (colimit.ι I j)).hom
            naturality j k f := by
              dsimp [D']
              rw [comp_id, ← Functor.map_comp]
              change (cechComplexFunctor V).map
                (ovF.map (I.map f) ≫ ovF.map (colimit.ι I k)).hom = _
              rw [← ovF.map_comp, colimit.w] } }
    have hcC : IsColimit cC := by
      classical
      refine HomologicalComplex.isColimitOfEval _ cC fun k ↦ ?_
      let idx := Fin (k + 1) → ULift.{u} (Fin m)
      let Fobj (a : idx) : PaperLib.EtaleCohomology.EtaleQCQS X :=
        ⟨(∏ᶜ fun r : Fin (k + 1) ↦ V (a r)).left, qcqs_pi_over_etale hPU V hV k a⟩
      let sDiag (a : idx) := I ⋙ (sheafSections X.smallEtaleTopology Ab.{u}).obj (op (Fobj a).obj)
      let eSec (a : idx) := colimitSectionsIsoQCQS I (Fobj a)
      let evalF : J ⥤ Ab.{u} := D' ⋙ HomologicalComplex.eval Ab.{u} _ k
      let cK : Cocone evalF := (HomologicalComplex.eval Ab.{u} _ k).mapCocone cC
      let φ : colimit evalF ⟶ C.X k := colimit.desc evalF cK
      let πC (a : idx) : C.X k ⟶ (colimit I).obj.obj (op (Fobj a).obj) :=
        Pi.π (fun a' : idx ↦ ((colimit I).over U).obj.obj (op (∏ᶜ fun r ↦ V (a' r)))) a
      let πD (j : J) (a : idx) : evalF.obj j ⟶ (sDiag a).obj j :=
        Pi.π (fun a' : idx ↦ ((I.obj j).over U).obj.obj (op (∏ᶜ fun r ↦ V (a' r)))) a
      have hcoord (j : J) (a : idx) (x : evalF.obj j) :
          πC a (φ (colimit.ι evalF j x)) = (eSec a).1.hom (colimit.ι (sDiag a) j (πD j a x)) := by
        have h1 := cH (colimit.ι_desc cK j) x
        have h2 := cH (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π V _
          (ovF.map (colimit.ι I j)).hom k a) x
        have h3 := cH ((eSec a).2 j) (πD j a x)
        exact (cA (πC a) h1).trans (h2.trans h3.symm)
      have hmapD {j₁ j₂ : J} (f : j₁ ⟶ j₂) (a : idx) (x : evalF.obj j₁) :
          πD j₂ a (evalF.map f x) = (sDiag a).map f (πD j₁ a x) :=
        cH (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π V _
          (ovF.map (I.map f)).hom k a) x
      have piExt {G : idx → Ab.{u}} [HasLimit (Discrete.functor G)]
          {x y : ToType (∏ᶜ G)} (h : ∀ a : idx, Pi.π G a x = Pi.π G a y) : x = y :=
        (AddCommGrpCat.uliftZMultiplesAddEquiv (∏ᶜ G)).symm.injective <|
          Pi.hom_ext _ _ fun a ↦ (AddCommGrpCat.uliftZMultiplesAddEquiv (G a)).injective <| by
            change Pi.π G a ((AddCommGrpCat.uliftZMultiplesAddEquiv (∏ᶜ G))
              ((AddCommGrpCat.uliftZMultiplesAddEquiv (∏ᶜ G)).symm x)) =
              Pi.π G a ((AddCommGrpCat.uliftZMultiplesAddEquiv (∏ᶜ G))
                ((AddCommGrpCat.uliftZMultiplesAddEquiv (∏ᶜ G)).symm y))
            rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; exact h a
      have hbij : Function.Bijective φ := by
        refine ⟨(injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_, fun y ↦ ?_⟩
        · obtain ⟨j, x, rfl⟩ := filtExAb evalF u
          have hall (a : idx) : ∃ (ka : J) (fa : j ⟶ ka), (sDiag a).map fa (πD j a x) = 0 := by
            have h0 : (eSec a).1.hom (colimit.ι (sDiag a) j (πD j a x)) = 0 :=
              (hcoord j a x).symm.trans ((cA (πC a) hu).trans (map_zero _))
            have hc0 : colimit.ι (sDiag a) j (πD j a x) = 0 :=
              (ConcreteCategory.bijective_of_isIso (eSec a).1.hom).1 (h0.trans (map_zero _).symm)
            exact filtZeroAb (sDiag a) hc0
          choose ka fa hfa using hall
          obtain ⟨l, g, hg⟩ := filtBndAb Finset.univ j ka fa
          have hgx : evalF.map g x = 0 := by
            refine piExt fun a : idx ↦ ?_
            obtain ⟨h, hh⟩ := hg a (Finset.mem_univ a)
            change πD l a (evalF.map g x) = πD l a 0
            rw [map_zero, hmapD g a x, ← hh, Functor.map_comp]
            change (sDiag a).map h ((sDiag a).map (fa a) (πD j a x)) = 0
            rw [hfa a, map_zero]
          rw [← cH (colimit.w evalF g) x, ConcreteCategory.comp_apply, hgx, map_zero]
        · have hall (a : idx) : ∃ (ja : J) (xa : (sDiag a).obj ja),
              (eSec a).1.hom (colimit.ι (sDiag a) ja xa) = πC a y := by
            obtain ⟨ja, xa, hxa⟩ := filtExAb (sDiag a) ((eSec a).1.inv (πC a y))
            exact ⟨ja, xa, (cA (eSec a).1.hom hxa).trans (cH (eSec a).1.inv_hom_id (πC a y))⟩
          choose ja xa hxa using hall
          let O : Finset J := Finset.univ.image ja
          let l : J := IsFiltered.sup O ∅
          let toL (a : idx) : ja a ⟶ l :=
            IsFiltered.toSup O ∅ (Finset.mem_image_of_mem ja (Finset.mem_univ a))
          let gL (a : idx) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
              (Sheaf.over (I.obj l) U).obj.obj (op (∏ᶜ fun r ↦ V (a r))) :=
            (AddCommGrpCat.uliftZMultiplesAddEquiv ((sDiag a).obj l)).symm
              ((sDiag a).map (toL a) (xa a))
          let fL : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
              ∏ᶜ (fun a' : idx ↦ ((I.obj l).over U).obj.obj (op (∏ᶜ fun r ↦ V (a' r)))) :=
            Pi.lift gL
          let x : evalF.obj l := fL (ULift.up (1 : ℤ))
          refine ⟨colimit.ι evalF l x, piExt fun a : idx ↦ ?_⟩
          change πC a (φ (colimit.ι evalF l x)) = πC a y
          rw [hcoord l a x]
          have hπ : fL ≫ πD l a = gL a :=
            limit.lift_π (Fan.mk (AddCommGrpCat.of (ULift.{u} ℤ)) gL) (Discrete.mk a)
          have hπx : πD l a x = (sDiag a).map (toL a) (xa a) :=
            (ConcreteCategory.comp_apply fL (πD l a) (ULift.up (1 : ℤ))).symm.trans <|
              (cH hπ (ULift.up (1 : ℤ))).trans
                ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply _)
          rw [hπx, ← ConcreteCategory.comp_apply (f := (sDiag a).map (toL a))
            (g := colimit.ι (sDiag a) l), colimit.w (sDiag a) (toL a), hxa a]
      have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hbij
      exact IsColimit.ofIsoColimit (colimit.isColimit evalF)
        (Cocone.ext (asIso φ) fun j ↦ colimit.ι_desc cK j)
    have hEx : ∀ j : J, (D'.obj j).ExactAt (n + 1) := fun j ↦ by
      have : Injective (I.obj j) := hI j
      have hAdj := (CategoryTheory.Over.forget U).sheafAdjunctionContinuous Ab.{u}
        (X.smallEtaleTopology.over U) X.smallEtaleTopology
      have : PreservesFiniteLimits ((CategoryTheory.Over.forget U).sheafPullback Ab.{u}
          (X.smallEtaleTopology.over U) X.smallEtaleTopology) :=
        instPreservesFiniteLimitsOverForgetSheafPullbackSmallEtaleTopology X U
      have : Injective ((I.obj j).over U) := hAdj.map_injective (I.obj j) inferInstance
      exact TauCeti.CategoryTheory.exactAt_cechComplexFunctor_obj_obj_of_injective V
        ((I.obj j).over U) n
    let scF := HomologicalComplex.shortComplexFunctor' Ab.{u} (ComplexShape.up ℕ) n (n + 1) (n + 2)
    have hSC : IsColimit (scF.mapCocone cC) := isColimitOfPreserves scF hcC
    let Fk (r : ℕ) : J ⥤ Ab.{u} := D' ⋙ HomologicalComplex.eval Ab.{u} (ComplexShape.up ℕ) r
    let d₁ : Fk n ⟶ Fk (n + 1) :=
      { app j := (D'.obj j).d n (n + 1)
        naturality _ _ f := (D'.map f).comm n (n + 1) }
    let d₂ : Fk (n + 1) ⟶ Fk (n + 2) :=
      { app j := (D'.obj j).d (n + 1) (n + 2)
        naturality _ _ f := (D'.map f).comm (n + 1) (n + 2) }
    let Sdiag : ShortComplex (J ⥤ Ab.{u}) :=
      ShortComplex.mk d₁ d₂ (NatTrans.ext (funext fun j ↦ (D'.obj j).d_comp_d n (n + 1) (n + 2)))
    have hExDiag : Sdiag.Exact :=
      ShortComplex.exact_of_forall_evaluation Sdiag fun j ↦
        (HomologicalComplex.exactAt_iff' (D'.obj j) n (n + 1) (n + 2) (by simp) (by simp)).mp
          (hEx j)
    have hExCol : (Sdiag.map (colim (J := J) (C := Ab.{u}))).Exact :=
      hExDiag.map (colim (J := J) (C := Ab.{u}))
    have hι (r : ℕ) (j : J) :
        colimit.ι (Fk r) j ≫ ((colimit.isColimit (Fk r)).coconePointUniqueUpToIso
          (isColimitOfPreserves (HomologicalComplex.eval Ab.{u} _ r) hcC)).hom =
          ((HomologicalComplex.eval Ab.{u} _ r).mapCocone cC).ι.app j :=
      (colimit.isColimit (Fk r)).comp_coconePointUniqueUpToIso_hom _ j
    have hIsoSC : Sdiag.map (colim (J := J) (C := Ab.{u})) ≅ scF.obj C :=
      ShortComplex.isoMk
        ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitOfPreserves
          (HomologicalComplex.eval Ab.{u} _ n) hcC))
        ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitOfPreserves
          (HomologicalComplex.eval Ab.{u} _ (n + 1)) hcC))
        ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitOfPreserves
          (HomologicalComplex.eval Ab.{u} _ (n + 2)) hcC))
        (colimit.hom_ext fun j ↦ by
          dsimp [Sdiag, Fk]
          rw [ι_colimMap_assoc, hι (n + 1) j, ← assoc, hι n j]
          exact (cC.ι.app j).comm n (n + 1))
        (colimit.hom_ext fun j ↦ by
          dsimp [Sdiag, Fk]
          rw [ι_colimMap_assoc, hι (n + 2) j, ← assoc, hι (n + 1) j]
          exact (cC.ι.app j).comm (n + 1) (n + 2))
    exact (HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp) (by simp)).mpr
      (ShortComplex.exact_of_iso hIsoSC hExCol)
  have hTop : P (Scheme.Etale.mk (𝟙 X)) := by
    dsimp only [P]; rw [PaperLib.EtaleCohomology.isQCQSEtale_iff]
    exact ⟨‹CompactSpace X›, ‹QuasiSeparatedSpace X›⟩
  have hH' := PaperLib.EtaleCohomology.subsingleton_H'_of_cech_exact P Cov hRef
    (fun U hU _ V hV k a ↦ qcqs_pi_over_etale hU V hV k a) (colimit I) hCech q
    (Scheme.Etale.mk (𝟙 X)) hTop
  exact ((colimit I).cohomologyPresheafObjIsoH (q + 1)
    (Scheme.Etale.mkIdTerminal X)).addCommGroupIsoToAddEquiv.symm.subsingleton

private lemma hasProducts_etSh (X : Scheme.{u}) : HasProducts.{u} (EtSh.{u} X) :=
  fun J ↦ (Sheaf.hasLimitsOfSize (J := X.smallEtaleTopology) (D := Ab.{u})).has_limits_of_shape
    (Discrete J)

private lemma hasCoproducts_etSh (X : Scheme.{u}) : HasCoproducts.{u} (EtSh.{u} X) :=
  fun _ ↦ ⟨fun F ↦ HasColimit.mk
    ⟨Sheaf.sheafifyCocone (colimit.cocone (F ⋙ sheafToPresheaf X.smallEtaleTopology Ab.{u})),
     Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

section FunInjAndColim
attribute [local instance] hasProducts_etSh hasCoproducts_etSh

private def funInjDiag {X : Scheme.{u}} {J : Type u} [SmallCategory J] (D : J ⥤ EtSh.{u} X) :
    J ⥤ EtSh.{u} X where
  obj j := ∏ᶜ fun u : Under j ↦ Injective.under (D.obj u.right)
  map {j₁ j₂} f := Pi.lift fun u : Under j₂ ↦
    Pi.π (fun v : Under j₁ ↦ Injective.under (D.obj v.right)) (Under.mk (f ≫ u.hom))
  map_id j := Pi.hom_ext _ _ fun u ↦ by
    rw [limit.lift_π, Fan.mk_π_app, id_comp]
    rcases u with ⟨⟨⟨⟩⟩, r, h⟩
    dsimp [Under.mk]; rw [id_comp]; rfl
  map_comp f g := Pi.hom_ext _ _ fun u ↦ by
    rw [assoc, limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app]
    rcases u with ⟨⟨⟨⟩⟩, r, h⟩
    dsimp [Under.mk]; rw [assoc]

private def funInjEmbed {X : Scheme.{u}} {J : Type u} [SmallCategory J] (D : J ⥤ EtSh.{u} X) :
    D ⟶ funInjDiag D where
  app j := Pi.lift fun u : Under j ↦ D.map u.hom ≫ Injective.ι (D.obj u.right)
  naturality j₁ j₂ f := Pi.hom_ext _ _ fun u ↦ by
    change D.map f ≫ (Pi.lift fun v : Under j₂ ↦ D.map v.hom ≫ Injective.ι (D.obj v.right)) ≫
        Pi.π _ u =
      (Pi.lift fun v : Under j₁ ↦ D.map v.hom ≫ Injective.ι (D.obj v.right)) ≫
        (Pi.lift fun v : Under j₂ ↦
          Pi.π (fun w : Under j₁ ↦ Injective.under (D.obj w.right)) (Under.mk (f ≫ v.hom))) ≫
          Pi.π _ u
    rw [limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app, limit.lift_π, Fan.mk_π_app]
    dsimp [Under.mk]
    rw [D.map_comp, assoc]

private lemma mono_funInjEmbed_app {X : Scheme.{u}} {J : Type u} [SmallCategory J]
    (D : J ⥤ EtSh.{u} X) (j : J) : Mono ((funInjEmbed D).app j) := by
  have hfac : (funInjEmbed D).app j ≫
      Pi.π (fun u : Under j ↦ Injective.under (D.obj u.right)) (Under.mk (𝟙 j)) =
      Injective.ι (D.obj j) := by
    change (Pi.lift fun u : Under j ↦ D.map u.hom ≫ Injective.ι (D.obj u.right)) ≫
      Pi.π (fun u : Under j ↦ Injective.under (D.obj u.right)) (Under.mk (𝟙 j)) = _
    rw [limit.lift_π, Fan.mk_π_app]; dsimp [Under.mk]; rw [D.map_id, id_comp]
  exact mono_of_mono_fac hfac

private lemma bij_rightExactSquare {A₁ B₁ C₁ A₂ B₂ C₂ : Ab.{u}} {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ C₁}
    {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ C₂} {α : A₁ ⟶ A₂} {β : B₁ ⟶ B₂} {γ : C₁ ⟶ C₂}
    (h1 : f₁ ≫ β = α ≫ f₂) (h2 : g₁ ≫ γ = β ≫ g₂) (hfg1 : f₁ ≫ g₁ = 0)
    (hg1 : Function.Surjective g₁) (hg2 : Function.Surjective g₂)
    (hEx2 : ∀ b, g₂ b = 0 → ∃ a, f₂ a = b) (hα : Function.Surjective α)
    (hβ : Function.Bijective β) : Function.Bijective γ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c₁ hc₁ ↦ ?_, fun c₂ ↦ ?_⟩
  · obtain ⟨b₁, rfl⟩ := hg1 c₁
    obtain ⟨a₂, ha₂⟩ := hEx2 (β b₁) ((cH h2 b₁).symm.trans hc₁)
    obtain ⟨a₁, rfl⟩ := hα a₂
    rw [← hβ.1 ((cH h1 a₁).trans ha₂)]; exact cH hfg1 a₁
  · obtain ⟨b₂, rfl⟩ := hg2 c₂; obtain ⟨b₁, rfl⟩ := hβ.2 b₂; exact ⟨g₁ b₁, cH h2 b₁⟩

private def cohColimCocone {X : Scheme.{u}} {J : Type u} [SmallCategory J]
    (D : J ⥤ EtSh.{u} X) (q : ℕ) : Cocone (D ⋙ Sheaf.functorH X.smallEtaleTopology q) where
  pt := (Sheaf.functorH X.smallEtaleTopology q).obj (colimit D)
  ι :=
    { app j := (Sheaf.functorH X.smallEtaleTopology q).map (colimit.ι D j)
      naturality j k f := by
        dsimp; rw [comp_id, ← Functor.map_comp, colimit.w] }

private lemma bijective_cohColimDesc {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {J : Type u} [SmallCategory J] [IsFiltered J] (q : ℕ) :
    ∀ D : J ⥤ EtSh.{u} X,
      Function.Bijective (colimit.desc (D ⋙ Sheaf.functorH X.smallEtaleTopology q)
        (cohColimCocone D q)) := by
  have : IsGrothendieckAbelian (EtSh.{u} X) :=
    PaperLib.EtaleCohomology.isGrothendieckAbelian_smallEtaleTopology X
  induction q with
  | zero =>
    intro D
    let T : PaperLib.EtaleCohomology.EtaleQCQS X :=
      ⟨Scheme.Etale.mk (𝟙 X), (PaperLib.EtaleCohomology.isQCQSEtale_iff _).mpr
        ⟨‹CompactSpace X›, ‹QuasiSeparatedSpace X›⟩⟩
    let hT := Scheme.Etale.mkIdTerminal X
    let eSec := colimitSectionsIsoQCQS D T
    let eDiag : D ⋙ Sheaf.functorH X.smallEtaleTopology 0 ≅
        D ⋙ (sheafSections X.smallEtaleTopology Ab.{u}).obj (op T.obj) :=
      NatIso.ofComponents (fun j ↦ (Sheaf.H.equiv₀ (D.obj j) hT).toAddCommGrpIso) fun f ↦
        AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
          change Sheaf.H.equiv₀ _ hT (Sheaf.H.map (D.map f) 0 x) =
            (D.map f).hom.app (op (Scheme.Etale.mk (𝟙 X))) (Sheaf.H.equiv₀ _ hT x)
          exact (Sheaf.H.equiv₀_naturality hT (D.map f) x).symm
    let eTop : (cohColimCocone D 0).pt ≅ (colimit D).obj.obj (op T.obj) :=
      (Sheaf.H.equiv₀ (colimit D) hT).toAddCommGrpIso
    have hcomp : colimit.desc (D ⋙ Sheaf.functorH X.smallEtaleTopology 0) (cohColimCocone D 0) ≫
        eTop.hom = (HasColimit.isoOfNatIso eDiag).hom ≫ eSec.1.hom := by
      refine colimit.hom_ext fun j ↦ ?_
      rw [colimit.ι_desc_assoc, HasColimit.ι_isoOfNatIso_hom_assoc, eSec.2 j]
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change Sheaf.H.equiv₀ _ hT (Sheaf.H.map (colimit.ι D j) 0 x) =
        (colimit.ι D j).hom.app (op (Scheme.Etale.mk (𝟙 X))) (Sheaf.H.equiv₀ _ hT x)
      exact (Sheaf.H.equiv₀_naturality hT (colimit.ι D j) x).symm
    have : IsIso (colimit.desc (D ⋙ Sheaf.functorH X.smallEtaleTopology 0)
        (cohColimCocone D 0) ≫ eTop.hom) := by rw [hcomp]; infer_instance
    have : IsIso (colimit.desc (D ⋙ Sheaf.functorH X.smallEtaleTopology 0)
        (cohColimCocone D 0)) := IsIso.of_isIso_comp_right _ eTop.hom
    exact ConcreteCategory.bijective_of_isIso _
  | succ q ih =>
    intro D
    let I := funInjDiag D
    let ι := funInjEmbed D
    let Q : J ⥤ EtSh.{u} X :=
      { obj j := cokernel (ι.app j)
        map {j k} f := cokernel.desc (ι.app j) (I.map f ≫ cokernel.π (ι.app k)) <| by
          rw [← assoc, ← ι.naturality f, assoc, cokernel.condition, Limits.comp_zero]
        map_id j := coequalizer.hom_ext <| by
          change cokernel.π (ι.app j) ≫ _ = cokernel.π (ι.app j) ≫ 𝟙 _
          rw [cokernel.π_desc, I.map_id, id_comp, comp_id]
        map_comp f g := coequalizer.hom_ext <| by
          change cokernel.π (ι.app _) ≫ _ = cokernel.π (ι.app _) ≫ _
          rw [cokernel.π_desc, ← assoc, cokernel.π_desc, assoc, cokernel.π_desc,
            I.map_comp, assoc] }
    let π : I ⟶ Q :=
      { app j := cokernel.π (ι.app j)
        naturality _ _ _ := (cokernel.π_desc _ _ _).symm }
    have hInj : ∀ j, Injective (I.obj j) := fun j ↦ by
      dsimp only [I, funInjDiag]; exact inferInstance
    have hS : ∀ j, (ShortComplex.mk (ι.app j) (π.app j) (cokernel.condition _)).ShortExact :=
      fun j ↦ by
        have : Mono (ι.app j) := mono_funInjEmbed_app D j
        exact TauCeti.cokernelSequence_shortExact (ι.app j)
    let Sdiag : ShortComplex (J ⥤ EtSh.{u} X) :=
      ShortComplex.mk ι π (NatTrans.ext (funext fun j ↦ cokernel.condition (ι.app j)))
    have hSdiag : Sdiag.ShortExact :=
      ShortComplex.shortExact_of_forall_evaluation Sdiag fun j ↦
        ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [Sdiag]) (by simp [Sdiag])) (hS j)
    let col := colim (J := J) (C := EtSh.{u} X)
    have hScol : (Sdiag.map col).ShortExact := hSdiag.map_of_exact col
    have hLI : Subsingleton ((colimit I).H (q + 1)) :=
      subsingleton_H_succ_colimit_injective I hInj q
    let δNat : Q ⋙ Sheaf.functorH X.smallEtaleTopology q ⟶
        D ⋙ Sheaf.functorH X.smallEtaleTopology (q + 1) :=
      { app j := AddCommGrpCat.ofHom (Sheaf.H.δ (hS j) q (q + 1) rfl)
        naturality j k f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
          Sheaf.H.δ_naturality q (q + 1) rfl (hS j) (hS k)
            (ShortComplex.Hom.mk (D.map f) (I.map f) (Q.map f)
              (ι.naturality f) (π.naturality f)) x }
    let πNat : I ⋙ Sheaf.functorH X.smallEtaleTopology q ⟶
        Q ⋙ Sheaf.functorH X.smallEtaleTopology q :=
      Functor.whiskerRight π (Sheaf.functorH X.smallEtaleTopology q)
    refine bij_rightExactSquare (f₁ := colimMap πNat) (g₁ := colimMap δNat)
      (f₂ := (Sheaf.functorH X.smallEtaleTopology q).map (col.map π))
      (g₂ := AddCommGrpCat.ofHom (Sheaf.H.δ hScol q (q + 1) rfl))
      ?_ ?_ ?_ ?_ (Sheaf.H.δ_surjective hScol q (q + 1) rfl hLI)
      (fun b hb ↦ (Sheaf.H.exact_map_δ hScol q (q + 1) rfl b).1 hb) (ih I).2 (ih Q)
    · refine colimit.hom_ext fun j ↦ ?_
      have hL : colimit.ι (I ⋙ Sheaf.functorH X.smallEtaleTopology q) j ≫ colimMap πNat ≫
          colimit.desc (Q ⋙ Sheaf.functorH X.smallEtaleTopology q) (cohColimCocone Q q) =
          πNat.app j ≫ (cohColimCocone Q q).ι.app j := by
        rw [ι_colimMap_assoc, colimit.ι_desc]
      have hR : colimit.ι (I ⋙ Sheaf.functorH X.smallEtaleTopology q) j ≫
          colimit.desc (I ⋙ Sheaf.functorH X.smallEtaleTopology q) (cohColimCocone I q) ≫
          (Sheaf.functorH X.smallEtaleTopology q).map (col.map π) =
          (cohColimCocone I q).ι.app j ≫
          (Sheaf.functorH X.smallEtaleTopology q).map (col.map π) :=
        (assoc _ _ _).symm.trans (cA (· ≫ _) (colimit.ι_desc (cohColimCocone I q) j))
      refine hL.trans (Eq.trans ?_ hR.symm)
      dsimp [cohColimCocone, πNat, col]
      rw [← Functor.map_comp, ← Functor.map_comp, ι_colimMap]
    · refine colimit.hom_ext fun j ↦ ?_
      have hL : colimit.ι (Q ⋙ Sheaf.functorH X.smallEtaleTopology q) j ≫ colimMap δNat ≫
          colimit.desc (D ⋙ Sheaf.functorH X.smallEtaleTopology (q + 1))
            (cohColimCocone D (q + 1)) =
          δNat.app j ≫ (cohColimCocone D (q + 1)).ι.app j := by
        rw [ι_colimMap_assoc, colimit.ι_desc]
      have hR : colimit.ι (Q ⋙ Sheaf.functorH X.smallEtaleTopology q) j ≫
          colimit.desc (Q ⋙ Sheaf.functorH X.smallEtaleTopology q) (cohColimCocone Q q) ≫
          AddCommGrpCat.ofHom (Sheaf.H.δ hScol q (q + 1) rfl) =
          (cohColimCocone Q q).ι.app j ≫
          AddCommGrpCat.ofHom (Sheaf.H.δ hScol q (q + 1) rfl) :=
        (assoc _ _ _).symm.trans (cA (· ≫ _) (colimit.ι_desc (cohColimCocone Q q) j))
      refine hL.trans (Eq.trans ?_ hR.symm)
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      exact (Sheaf.H.δ_naturality q (q + 1) rfl (hS j) hScol (ShortComplex.Hom.mk (colimit.ι D j)
        (colimit.ι I j) (colimit.ι Q j) (ι_colimMap ι j) (ι_colimMap π j)) x).symm
    · refine colimit.hom_ext fun j ↦ ?_
      rw [ι_colimMap_assoc, ι_colimMap, Limits.comp_zero, ← assoc]
      have h0 : πNat.app j ≫ δNat.app j = 0 := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        (Sheaf.H.exact_map_δ (hS j) q (q + 1) rfl _).2 ⟨x, rfl⟩
      rw [h0, Limits.zero_comp]
    · intro u; obtain ⟨j, x, rfl⟩ := filtExAb _ u
      have : Injective (I.obj j) := hInj j
      obtain ⟨a, rfl⟩ := Sheaf.H.δ_surjective (hS j) q (q + 1) rfl
        (Abelian.Ext.subsingleton_of_injective _ _ _) x
      exact ⟨colimit.ι (Q ⋙ Sheaf.functorH X.smallEtaleTopology q) j a,
        cH (ι_colimMap δNat j) a⟩

end FunInjAndColim

/-- **Filtered colimits commute with small étale cohomology on a qcqs scheme** (SGA 4 VII §5.8):
for a qcqs scheme `X` and a filtered diagram `D : J ⥤ Sh(X_ét, Ab)`,
`colim_j H^q_ét(X, D j) ≅ H^q_ét(X, colim D)`. -/
@[expose] def smallEtaleCohomologyFilteredColimitIso {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    colimit (D ⋙ Sheaf.functorH X.smallEtaleTopology q) ≅
      AddCommGrpCat.of ((colimit D).H q) :=
  @asIso _ _ _ _ (colimit.desc (D ⋙ Sheaf.functorH X.smallEtaleTopology q)
    { pt := (Sheaf.functorH X.smallEtaleTopology q).obj (colimit D)
      ι :=
        { app j := (Sheaf.functorH X.smallEtaleTopology q).map (colimit.ι D j)
          naturality j k f := by dsimp; rw [comp_id, ← Functor.map_comp, colimit.w] } })
    ((ConcreteCategory.isIso_iff_bijective _).mpr (by exact bijective_cohColimDesc q D))

/-- If every term of a filtered diagram `D` of small-étale abelian sheaves on a qcqs scheme `X`
has vanishing `H^q_ét`, then `H^q_ét(X, colimit D) = 0`. -/
theorem subsingleton_H_colimit_of_qcqs {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ)
    (hD : ∀ j : J, Subsingleton ((D.obj j).H q)) : Subsingleton ((colimit D).H q) := by
  have : Subsingleton (ToType (colimit (D ⋙ Sheaf.functorH X.smallEtaleTopology q))) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨j, y, rfl⟩ := filtExAb (D ⋙ Sheaf.functorH X.smallEtaleTopology q) x
    have hy : y = 0 := (hD j).elim y 0
    rw [hy, map_zero]
  exact (smallEtaleCohomologyFilteredColimitIso D q).addCommGroupIsoToAddEquiv.symm.subsingleton

section SigmaAndLocallyConstant
attribute [local instance] hasCoproducts_etSh Abelian.hasFiniteBiproducts

/-- If every summand of an arbitrary family `F : ι → Sh(X_ét, Ab)` on a qcqs scheme `X` has
vanishing `H^q_ét`, then the sheaf coproduct `∐ F` has vanishing `H^q_ét`. -/
theorem subsingleton_H_sigma_of_qcqs {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type u} (F : ι → Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    [HasColimit (Discrete.functor F)] (q : ℕ)
    (hF : ∀ i : ι, Subsingleton ((F i).H q)) : Subsingleton ((∐ F).H q) := by
  have : IsGrothendieckAbelian (EtSh.{u} X) :=
    PaperLib.EtaleCohomology.isGrothendieckAbelian_smallEtaleTopology X
  let J := Finset ι
  let D : J ⥤ EtSh.{u} X :=
    { obj s := ∐ fun i : s ↦ F i.1
      map {s t} h := Sigma.desc fun i ↦ Sigma.ι (fun j : t ↦ F j.1) ⟨i.1, h.le i.2⟩
      map_id s := Sigma.hom_ext _ _ fun i ↦ by simp
      map_comp f g := Sigma.hom_ext _ _ fun i ↦ by simp }
  let c : Cocone D :=
    { pt := ∐ F
      ι :=
        { app s := Sigma.desc fun i : s ↦ Sigma.ι F i.1
          naturality _ _ _ := Sigma.hom_ext _ _ fun _ ↦ by simp [D] } }
  let hc : IsColimit c :=
    { desc t := Sigma.desc fun i ↦ Sigma.ι (fun j : ({i} : Finset ι) ↦ F j.1)
        ⟨i, Finset.mem_singleton_self i⟩ ≫ t.ι.app {i}
      fac t s := Sigma.hom_ext _ _ fun i ↦ by
        simp only [c, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
        have hle : ({i.1} : Finset ι) ≤ s := Finset.singleton_subset_iff.mpr i.2
        have hw := t.w (homOfLE hle)
        rw [← hw]; simp [D]
      uniq t m hm := Sigma.hom_ext _ _ fun i ↦ by
        simp only [Sigma.ι_comp_desc]
        have h1 := congrArg (Sigma.ι (fun j : ({i} : Finset ι) ↦ F j.1)
          ⟨i, Finset.mem_singleton_self i⟩ ≫ ·) (hm {i})
        simpa [c] using h1 }
  have hD : ∀ s : J, Subsingleton ((D.obj s).H q) := fun s ↦ by
    let e : D.obj s ≅ ⨁ (fun i : s ↦ F i.1) :=
      (colimit.isColimit _).coconePointUniqueUpToIso (biproduct.isColimit _)
    let eH := ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv
    have hbp : Subsingleton (ToType ((Sheaf.functorH X.smallEtaleTopology q).obj
        (⨁ (fun i : s ↦ F i.1)))) := by
      let isoP := (Sheaf.functorH X.smallEtaleTopology q).mapBiproduct (fun i : s ↦ F i.1)
      have hPr : Subsingleton (ToType (∏ᶜ fun i : s ↦ AddCommGrpCat.of ((F i.1).H q))) := by
        refine subsingleton_of_forall_eq 0 fun x ↦ ?_
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
        refine Pi.hom_ext _ _ fun i ↦ (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective ?_
        exact (hF i.1).elim _ _
      exact @Equiv.subsingleton _ _
        (isoP ≪≫ biproduct.isoProduct _).addCommGroupIsoToAddEquiv.toEquiv hPr
    exact @Equiv.subsingleton _ _ eH.toEquiv hbp
  have hcol : Subsingleton (ToType ((Sheaf.functorH X.smallEtaleTopology q).obj (colimit D))) :=
    subsingleton_H_colimit_of_qcqs D q hD
  let eCol : colimit D ≅ ∐ F := (colimit.isColimit D).coconePointUniqueUpToIso hc
  exact @Equiv.subsingleton _ _
    ((Sheaf.functorH X.smallEtaleTopology q).mapIso eCol).addCommGroupIsoToAddEquiv.symm.toEquiv
    hcol

/-- On a qcqs scheme `X`, if `H^q_ét(X, ℤ/p) = 0` for a prime `p`, then `H^q_ét(X, M) = 0` for
every locally constant `p`-torsion abelian group `M`. -/
theorem subsingleton_H_locallyConstant_of_prime_torsion {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (p : ℕ) [Fact p.Prime] (q : ℕ)
    (hZ : Subsingleton ((X.smallEtaleLocallyConstantAb (ULift.{u} (ZMod p))).H q))
    (M : Type u) [AddCommGroup M] (hM : ∀ m : M, p • m = 0) :
    Subsingleton ((X.smallEtaleLocallyConstantAb M).H q) := by
  have : IsGrothendieckAbelian (EtSh.{u} X) :=
    PaperLib.EtaleCohomology.isGrothendieckAbelian_smallEtaleTopology X
  let _ : Module (ZMod p) M :=
    { smul c m := c.val • m
      one_smul m := by
        have hp : 1 < p := (Fact.out : p.Prime).one_lt
        change (1 : ZMod p).val • m = m
        rw [ZMod.val_one'' hp.ne', one_smul]
      mul_smul c d m := by
        change (c * d).val • m = c.val • (d.val • m)
        rw [← mul_smul, ZMod.val_mul]
        have hmod := Nat.div_add_mod (c.val * d.val) p
        calc ((c.val * d.val) % p) • m
            = (p * (c.val * d.val / p) + (c.val * d.val) % p) • m := by
              rw [add_smul, mul_comm p, mul_smul, hM, smul_zero, zero_add]
          _ = (c.val * d.val) • m := by rw [hmod]
      smul_zero c := smul_zero c.val
      smul_add c x y := smul_add c.val x y
      add_smul c d m := by
        change (c + d).val • m = c.val • m + d.val • m
        rw [← add_smul, ZMod.val_add]
        have hmod := Nat.div_add_mod (c.val + d.val) p
        calc ((c.val + d.val) % p) • m
            = (p * ((c.val + d.val) / p) + (c.val + d.val) % p) • m := by
              rw [add_smul, mul_comm p, mul_smul, hM, smul_zero, zero_add]
          _ = (c.val + d.val) • m := by rw [hmod]
      zero_smul m := by change (0 : ZMod p).val • m = 0; rw [ZMod.val_zero, zero_smul] }
  let B := Module.Basis.ofVectorSpace (ZMod p) M
  let ι : Type u := Module.Basis.ofVectorSpaceIndex (ZMod p) M
  let eDir : (ι →₀ ULift.{u} (ZMod p)) ≃+ M :=
    (Finsupp.mapRange.addEquiv (ULift.ringEquiv (R := ZMod p)).toAddEquiv).trans
      B.repr.symm.toAddEquiv
  let coc : Cocone (Discrete.functor fun _ : ι ↦ AddCommGrpCat.of (ULift.{u} (ZMod p))) :=
    { pt := AddCommGrpCat.of (ι →₀ ULift.{u} (ZMod p))
      ι := Discrete.natTrans fun ⟨i⟩ ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom i) }
  let hcoc : IsColimit coc :=
    { desc s := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun i ↦
        (s.ι.app ⟨i⟩ : AddCommGrpCat.of (ULift.{u} (ZMod p)) ⟶ s.pt).hom)
      fac s j := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
        rcases j with ⟨i⟩
        change Finsupp.liftAddHom _ (Finsupp.single i x) = s.ι.app ⟨i⟩ x
        exact Finsupp.liftAddHom_apply_single _ i x
      uniq s m hm := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext fun i x ↦ by
        change m (Finsupp.single i x) = Finsupp.liftAddHom _ (Finsupp.single i x)
        rw [Finsupp.liftAddHom_apply_single]
        exact cH (hm ⟨i⟩) x }
  let eCoprod : (∐ fun _ : ι ↦ AddCommGrpCat.of (ULift.{u} (ZMod p))) ≅
      AddCommGrpCat.of (ι →₀ ULift.{u} (ZMod p)) :=
    (colimit.isColimit _).coconePointUniqueUpToIso hcoc
  let cSh := constantSheaf X.smallEtaleTopology Ab.{u}
  have : PreservesColimitsOfShape (Discrete ι) cSh :=
    (constantSheafAdj X.smallEtaleTopology Ab.{u}
      (Scheme.Etale.mkIdTerminal X)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let eSh : (∐ fun _ : ι ↦ X.smallEtaleLocallyConstantAb (ULift.{u} (ZMod p))) ≅
      X.smallEtaleLocallyConstantAb M :=
    (HasColimit.isoOfNatIso (Discrete.natIso
      (F := Discrete.functor fun _ : ι ↦ X.smallEtaleLocallyConstantAb (ULift.{u} (ZMod p)))
      (G := (Discrete.functor fun _ : ι ↦ AddCommGrpCat.of (ULift.{u} (ZMod p))) ⋙ cSh)
      fun _ ↦ (constantSheafIsoLocallyConstantAb X (ULift.{u} (ZMod p))).symm)) ≪≫
    (preservesColimitIso cSh _).symm ≪≫
    cSh.mapIso (eCoprod ≪≫ eDir.toAddCommGrpIso) ≪≫
    constantSheafIsoLocallyConstantAb X M
  have hsig : Subsingleton (ToType ((Sheaf.functorH X.smallEtaleTopology q).obj
      (∐ fun _ : ι ↦ X.smallEtaleLocallyConstantAb (ULift.{u} (ZMod p))))) :=
    subsingleton_H_sigma_of_qcqs _ q fun _ ↦ hZ
  exact @Equiv.subsingleton _ _
    ((Sheaf.functorH X.smallEtaleTopology q).mapIso eSh).addCommGroupIsoToAddEquiv.symm.toEquiv
    hsig

end SigmaAndLocallyConstant

end QCQSFilteredColimit

end ConstantAndFilteredColimits


/-! ### Section 3: Upward Five-Lemma Reduction and Prime-Factor Torsion Dévissage -/

section FiveLemmaAndTorsionDevissage

/-- **Upward cohomology five-lemma induction**: for a morphism `f : X ⟶ Y` and a class `P` of
abelian sheaves on `Y_ét`, if `f^*` is bijective in degree `0` for all `F` in `P` and every `F`
in `P` embeds into a short exact sequence `0 → F → E → Q → 0` with `Q` in `P` and `f^*`
bijective on `E` in all degrees, then `f^*` is bijective on every `F` in `P` in all degrees. -/
theorem bijective_smallEtaleCohomologyPullback_of_shortExact_class {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} → Prop)
    (h0 : ∀ F, P F → Function.Bijective (f.smallEtaleCohomologyPullback F 0))
    (hEmb : ∀ F, P F → ∃ (E Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
      (ι : F ⟶ E) (π : E ⟶ Q) (h0 : ι ≫ π = 0),
      (ShortComplex.mk ι π h0).ShortExact ∧ P Q ∧
      ∀ n, Function.Bijective (f.smallEtaleCohomologyPullback E n)) :
    ∀ (q : ℕ) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}), P F →
      Function.Bijective (f.smallEtaleCohomologyPullback F q) := by
  intro q
  induction q with
  | zero => exact h0
  | succ q ih =>
    intro F hPF
    obtain ⟨E, Q, ι, π, hzero, hS, hPQ, hE⟩ := hEmb F hPF
    have hSf := f.shortExact_map_smallEtalePullback hS
    have h1 := ih Q hPQ
    have h2 := hE q
    have h3 := hE (q + 1)
    have hinj : Function.Injective (f.smallEtaleCohomologyPullback F (q + 1)) := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hxE : Sheaf.H.map ι (q + 1) x = 0 := h3.1 <|
        (f.smallEtaleCohomologyPullback_naturality ι (q + 1) x).trans <| by
          rw [hx, map_zero, map_zero]
      obtain ⟨y, rfl⟩ := (Sheaf.H.exact_δ_map hS q (q + 1) rfl x).mp hxE
      have hy0 : Sheaf.H.δ hSf q (q + 1) rfl (f.smallEtaleCohomologyPullback Q q y) = 0 :=
        (f.smallEtaleCohomologyPullback_δ hS q (q + 1) rfl y).symm.trans hx
      obtain ⟨z', hz'⟩ := (Sheaf.H.exact_map_δ hSf q (q + 1) rfl _).mp hy0
      obtain ⟨z, rfl⟩ := h2.2 z'
      have hy : Sheaf.H.map π q z = y := h1.1 <|
        (f.smallEtaleCohomologyPullback_naturality π q z).trans hz'
      rw [← hy]; exact (Sheaf.H.exact_map_δ hS q (q + 1) rfl _).mpr ⟨z, rfl⟩
    refine ⟨hinj, fun x' ↦ ?_⟩
    obtain ⟨w, hw⟩ := h3.2 (Sheaf.H.map ((eB f).map ι) (q + 1) x')
    have hπw : Sheaf.H.map π (q + 1) w = 0 := by
      have hQinj : Function.Injective (f.smallEtaleCohomologyPullback Q (q + 1)) := by
        obtain ⟨E', Q', ι', π', hzero', hS', hPQ', hE'⟩ := hEmb Q hPQ
        have hSf' := f.shortExact_map_smallEtalePullback hS'
        rw [injective_iff_map_eq_zero]; intro a ha
        have haE : Sheaf.H.map ι' (q + 1) a = 0 := (hE' (q + 1)).1 <|
          (f.smallEtaleCohomologyPullback_naturality ι' (q + 1) a).trans <| by
            rw [ha, map_zero, map_zero]
        obtain ⟨b, rfl⟩ := (Sheaf.H.exact_δ_map hS' q (q + 1) rfl a).mp haE
        have hb0 : Sheaf.H.δ hSf' q (q + 1) rfl (f.smallEtaleCohomologyPullback Q' q b) = 0 :=
          (f.smallEtaleCohomologyPullback_δ hS' q (q + 1) rfl b).symm.trans ha
        obtain ⟨c', hc'⟩ := (Sheaf.H.exact_map_δ hSf' q (q + 1) rfl _).mp hb0
        obtain ⟨c, rfl⟩ := (hE' q).2 c'
        have hb : Sheaf.H.map π' q c = b := (ih Q' hPQ').1 <|
          (f.smallEtaleCohomologyPullback_naturality π' q c).trans hc'
        rw [← hb]; exact (Sheaf.H.exact_map_δ hS' q (q + 1) rfl _).mpr ⟨c, rfl⟩
      refine hQinj ?_
      rw [map_zero, f.smallEtaleCohomologyPullback_naturality π (q + 1) w, hw]
      exact (Sheaf.H.exact_map_map hSf (q + 1) _).mpr ⟨x', rfl⟩
    obtain ⟨x₀, hx₀⟩ := (Sheaf.H.exact_map_map hS (q + 1) w).mp hπw
    have hdiff : Sheaf.H.map ((eB f).map ι) (q + 1)
        (x' - f.smallEtaleCohomologyPullback F (q + 1) x₀) = 0 := by
      rw [map_sub, ← f.smallEtaleCohomologyPullback_naturality ι (q + 1) x₀, hx₀, hw, sub_self]
    obtain ⟨y', hy'⟩ := (Sheaf.H.exact_δ_map hSf q (q + 1) rfl _).mp hdiff
    obtain ⟨y, rfl⟩ := h1.2 y'
    refine ⟨x₀ + Sheaf.H.δ hS q (q + 1) rfl y, ?_⟩
    rw [map_add, f.smallEtaleCohomologyPullback_δ hS q (q + 1) rfl y, hy', add_sub_cancel]

/-- **Prime-factor torsion dévissage**: any property `P` of small-étale abelian sheaves on `X`
that holds for zero sheaves, is closed under short exact extensions, and holds for all
`p`-torsion sheaves for every prime `p ∣ l` (`l ≠ 0`), holds for all `l`-torsion sheaves. -/
theorem forall_isNTorsionSheaf_of_prime {X : Scheme.{u}}
    (P : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} → Prop)
    (hZero : ∀ F, IsZero F → P F)
    (hExt : ∀ {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})},
      S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) :
    ∀ (l : ℕ) (_ : l ≠ 0),
      (∀ p : ℕ, p.Prime → p ∣ l → ∀ F, IsNTorsionSheaf p F → P F) →
      ∀ F, IsNTorsionSheaf l F → P F := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hl hPrime F hFl
    by_cases hl1 : l = 1
    · refine hZero F ?_
      rw [IsZero.iff_id_eq_zero]; ext U s
      simpa [hl1] using hFl U.unop s
    · obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd hl1
      obtain ⟨m, rfl⟩ := hpl
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hl
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      let φ : F ⟶ F := p • 𝟙 F
      let K := kernel φ
      let Q := cokernel (kernel.ι φ)
      let S := ShortComplex.mk (kernel.ι φ) (cokernel.π (kernel.ι φ)) (cokernel.condition _)
      have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact (kernel.ι φ)
      have hK : IsNTorsionSheaf p K := fun U s ↦ by
        apply (AddCommGrpCat.mono_iff_injective ((kernel.ι φ).hom.app (op U))).mp
          (inferInstanceAs (Mono (((sheafToPresheaf _ _ ⋙
            (evaluation _ _).obj (op U)).map (kernel.ι φ)))))
        rw [map_nsmul, map_zero]
        have hcomp : kernel.ι φ ≫ φ = 0 := kernel.condition φ
        have happ := cH (cA (fun α : K ⟶ F ↦ α.hom.app (op U)) hcomp) s
        have hns : (φ.hom.app (op U)) ((kernel.ι φ).hom.app (op U) s) =
            p • ((kernel.ι φ).hom.app (op U) s) := by
          have h1 : φ.hom.app (op U) = p • 𝟙 (F.obj.obj (op U)) := by
            dsimp [φ]
            have hF : ((sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
                (evaluation _ _).obj (op U)).map (p • 𝟙 F)) =
                p • ((sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
                (evaluation _ _).obj (op U)).map (𝟙 F)) :=
              Functor.map_nsmul _
            simpa using hF
          rw [h1]; rfl
        exact hns.symm.trans happ
      have hQ : IsNTorsionSheaf m Q := by
        let desc : Q ⟶ F := Abelian.factorThruCoimage φ
        have hMonoDesc : Mono desc := inferInstance
        intro U s
        apply (AddCommGrpCat.mono_iff_injective (desc.hom.app (op U))).mp
          (inferInstanceAs (Mono (((sheafToPresheaf _ _ ⋙
            (evaluation _ _).obj (op U)).map desc))))
        rw [map_nsmul, map_zero]
        have hm0' : m • desc = 0 := by
          refine coequalizer.hom_ext ?_
          change cokernel.π (kernel.ι φ) ≫ (m • desc) = cokernel.π (kernel.ι φ) ≫ 0
          rw [Preadditive.comp_nsmul, cokernel.π_desc, Limits.comp_zero]
          ext V t
          have h1 : (m • φ).hom.app V = (m * p) • 𝟙 (F.obj.obj V) := by
            have hmul : m • φ = (m * p) • 𝟙 F := by rw [mul_smul]
            rw [hmul]
            have hF : ((sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
                (evaluation _ _).obj V).map ((m * p) • 𝟙 F)) =
                (m * p) • ((sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
                (evaluation _ _).obj V).map (𝟙 F)) :=
              Functor.map_nsmul _
            simpa using hF
          rw [h1]; change (m * p) • t = 0
          rw [mul_comm m p]; exact hFl V.unop t
        have hns : (m • desc).hom.app (op U) s = m • (desc.hom.app (op U) s) := by
          have hF : ((sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
              (evaluation _ _).obj (op U)).map (m • desc)) =
              m • ((sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
              (evaluation _ _).obj (op U)).map desc) :=
            Functor.map_nsmul _
          exact cH hF s
        exact hns.symm.trans (cH (cA (fun α : Q ⟶ F ↦ α.hom.app (op U)) hm0') s)
      exact hExt hS (hPrime p hp (dvd_mul_right p m) K hK)
        (ih m hmlt hm0 (fun q hq hqm ↦ hPrime q hq (dvd_mul_of_dvd_right hqm p)) Q hQ)

/-- **Prime-factor reduction for cohomology pullback**: if `f^*` is bijective in all degrees on
every `p`-torsion sheaf for every prime `p ∣ l` (`l ≠ 0`), then `f^*` is bijective in all
degrees on every `l`-torsion sheaf. -/
theorem bijective_smallEtaleCohomologyPullback_of_prime_torsion {X Y : Scheme.{u}} (f : X ⟶ Y)
    {l : ℕ} (hl : l ≠ 0)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ l →
      ∀ (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf p F →
        ∀ q : ℕ, Function.Bijective (f.smallEtaleCohomologyPullback F q))
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf l F) (q : ℕ) :
    Function.Bijective (f.smallEtaleCohomologyPullback F q) := by
  refine forall_isNTorsionSheaf_of_prime
    (fun G ↦ ∀ n : ℕ, Function.Bijective (f.smallEtaleCohomologyPullback G n))
    (fun G hG n ↦ by
      have : Subsingleton (G.H n) := Sheaf.subsingleton_H_of_isZero hG n
      have : IsZero ((eB f).obj G) := (eB f).map_isZero hG
      have : Subsingleton (((eB f).obj G).H n) := Sheaf.subsingleton_H_of_isZero this n
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩)
    (fun {S} hS h1 h3 n ↦ ?_) l hl hPrime F hF q
  have hSf := f.shortExact_map_smallEtalePullback hS
  cases n with
  | zero =>
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hg : Sheaf.H.map S.g 0 x = 0 := (h3 0).1 <|
        (f.smallEtaleCohomologyPullback_naturality S.g 0 x).trans <| by
          rw [hx, map_zero, map_zero]
      obtain ⟨a, rfl⟩ := (Sheaf.H.exact_map_map hS 0 x).mp hg
      have ha : Sheaf.H.map ((eB f).map S.f) 0 (f.smallEtaleCohomologyPullback S.X₁ 0 a) = 0 :=
        (f.smallEtaleCohomologyPullback_naturality S.f 0 a).symm.trans hx
      have : Mono ((eB f).map S.f) := hSf.mono_f
      have ha0 : f.smallEtaleCohomologyPullback S.X₁ 0 a = 0 :=
        (Sheaf.H.map_injective ((eB f).map S.f)) (ha.trans (map_zero _).symm)
      rw [(h1 0).1 (ha0.trans (map_zero _).symm), map_zero]
    · obtain ⟨c, hc⟩ := (h3 0).2 (Sheaf.H.map ((eB f).map S.g) 0 y)
      have hδc : Sheaf.H.δ hS 0 1 rfl c = 0 := (h1 1).1 <|
        (f.smallEtaleCohomologyPullback_δ hS 0 1 rfl c).trans <| by
          rw [hc, map_zero]
          exact (Sheaf.H.exact_map_δ hSf 0 1 rfl _).mpr ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := (Sheaf.H.exact_map_δ hS 0 1 rfl c).mp hδc
      have hdiff : Sheaf.H.map ((eB f).map S.g) 0
          (y - f.smallEtaleCohomologyPullback S.X₂ 0 b) = 0 := by
        rw [map_sub, ← f.smallEtaleCohomologyPullback_naturality S.g 0 b, hc, sub_self]
      obtain ⟨a', ha'⟩ := (Sheaf.H.exact_map_map hSf 0 _).mp hdiff
      obtain ⟨a, rfl⟩ := (h1 0).2 a'
      refine ⟨b + Sheaf.H.map S.f 0 a, ?_⟩
      dsimp only [ShortComplex.map_f] at ha'
      rw [map_add, f.smallEtaleCohomologyPullback_naturality S.f 0 a, ha', add_sub_cancel]
  | succ m =>
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hg : Sheaf.H.map S.g (m + 1) x = 0 := (h3 (m + 1)).1 <|
        (f.smallEtaleCohomologyPullback_naturality S.g (m + 1) x).trans <| by
          rw [hx, map_zero, map_zero]
      obtain ⟨a, rfl⟩ := (Sheaf.H.exact_map_map hS (m + 1) x).mp hg
      have ha : Sheaf.H.map ((eB f).map S.f) (m + 1)
          (f.smallEtaleCohomologyPullback S.X₁ (m + 1) a) = 0 :=
        (f.smallEtaleCohomologyPullback_naturality S.f (m + 1) a).symm.trans hx
      obtain ⟨c', hc'⟩ := (Sheaf.H.exact_δ_map hSf m (m + 1) rfl _).mp ha
      obtain ⟨c, rfl⟩ := (h3 m).2 c'
      have haEq : a = Sheaf.H.δ hS m (m + 1) rfl c := (h1 (m + 1)).1 <|
        hc'.symm.trans (f.smallEtaleCohomologyPullback_δ hS m (m + 1) rfl c).symm
      rw [haEq]; exact (Sheaf.H.exact_δ_map hS m (m + 1) rfl _).mpr ⟨c, rfl⟩
    · obtain ⟨c, hc⟩ := (h3 (m + 1)).2 (Sheaf.H.map ((eB f).map S.g) (m + 1) y)
      have hδc : Sheaf.H.δ hS (m + 1) (m + 2) rfl c = 0 := (h1 (m + 2)).1 <|
        (f.smallEtaleCohomologyPullback_δ hS (m + 1) (m + 2) rfl c).trans <| by
          rw [hc, map_zero]
          exact (Sheaf.H.exact_map_δ hSf (m + 1) (m + 2) rfl _).mpr ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := (Sheaf.H.exact_map_δ hS (m + 1) (m + 2) rfl c).mp hδc
      have hdiff : Sheaf.H.map ((eB f).map S.g) (m + 1)
          (y - f.smallEtaleCohomologyPullback S.X₂ (m + 1) b) = 0 := by
        rw [map_sub, ← f.smallEtaleCohomologyPullback_naturality S.g (m + 1) b, hc, sub_self]
      obtain ⟨a', ha'⟩ := (Sheaf.H.exact_map_map hSf (m + 1) _).mp hdiff
      obtain ⟨a, rfl⟩ := (h1 (m + 1)).2 a'
      refine ⟨b + Sheaf.H.map S.f (m + 1) a, ?_⟩
      dsimp only [ShortComplex.map_f] at ha'
      rw [map_add, f.smallEtaleCohomologyPullback_naturality S.f (m + 1) a, ha', add_sub_cancel]

/-- **Prime-factor reduction for cohomology vanishing**: if `H^q_ét(X, F) = 0` for all
`p`-torsion sheaves `F` (for every prime `p ∣ l`, `l ≠ 0`), then `H^q_ét(X, F) = 0` for every
`l`-torsion sheaf `F`. -/
theorem subsingleton_H_of_isNTorsionSheaf_of_prime {X : Scheme.{u}} {l : ℕ} (hl : l ≠ 0) (q : ℕ)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ l →
      ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf p F →
        Subsingleton (F.H.{u} q))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf l F) :
    Subsingleton (F.H.{u} q) :=
  forall_isNTorsionSheaf_of_prime
    (fun G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ↦ Subsingleton (G.H.{u} q))
    (fun G hG ↦ Sheaf.subsingleton_H_of_isZero hG q)
    (fun {S} hS h1 h3 ↦ subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨a, rfl⟩ := (Sheaf.H.exact_map_map hS q x).mp (h3.elim _ 0)
      rw [h1.elim a 0, map_zero]) l hl hPrime F hF

end FiveLemmaAndTorsionDevissage

end PaperLib.AlgebraicGeometry.Cohomology.Etale
