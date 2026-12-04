/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Factorization
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.RelativeProj.Affine

import PaperLib.AlgebraicGeometry.Descent.GradedProj.ScalarExt

/-!
# Base Change Functoriality, Open Restrictions, and Fibers of Relative `Proj`

Building on the arbitrary base-change square `Proj_Y(f^* A) ≅ Proj_X(A) ×_X Y` from
`PaperLib.AlgebraicGeometry.RelativeProj.BaseChange.Basic`, we prove that base change preserves
the unradicalized irrelevant-ideal condition and commutes naturally with `relativeProjMap`,
establish pseudofunctoriality along identity and composite morphisms, and deduce the canonical
isomorphisms for open-subscheme restrictions and schematic fibers over residue fields.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackOpenIso`: canonical
  `W`-scheme isomorphism `Proj_W(W.ι^* A) ≅ (p_A ⁻¹ᵁ W).toScheme` for any open `W : X.Opens`.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjFiberIso`: canonical
  `Spec (X.residueField x)`-scheme isomorphism identifying the schematic fiber `p_A.fiber x`
  with `Proj` of global sections of the pullback along `X.fromSpecResidueField x`.

## Main results

* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.irrelevant_le_map_pullback_map`: preservation
  of the unradicalized irrelevant-ideal containment under arbitrary base change.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjMap_pullback_relativeProjPullbackFst`:
  contravariant naturality of `relativeProjPullbackFst` with `CommMon.relativeProjMap`.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackFst_id`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackFst_comp`:
  pseudofunctoriality of `relativeProjPullbackFst` along identity and composite morphisms.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackOpenIso_hom_iota`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackOpenIso_hom_morphismRestrict`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackOpenIso_inv_fst`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjPullbackOpenIso_inv_toBase`:
  forward and inverse compatibilities for base change along open immersions.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjFiberIso_hom_toBase`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjFiberIso_hom_pullbackFst`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjFiberIso_inv_fiberToSpecResidueField`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjFiberIso_inv_fiberIota`:
  forward and inverse compatibilities for schematic fibers over residue fields.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : II. Étude globale
  élémentaire de quelques classes de morphismes*, Publ. Math. IHÉS **8** (1961), 5–222,
  §3.5 (`doi:10.1007/bf02699291`).
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes with Examples and Exercises*,
  Vieweg+Teubner, 2010 (`doi:10.1007/978-3-8348-9722-0`).
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977
  (`doi:10.1007/978-1-4757-3849-0`).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics **6**,
  Oxford University Press, 2002 (`doi:10.1093/oso/9780198502845.001.0001`).
-/

public section

open CategoryTheory MonoidalCategory DirectSum Opposite AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

namespace PaperLib.AlgebraicGeometry.ProjectiveSpectrum

universe u

noncomputable section

variable {X : Scheme.{u}}

/-! ### 1. Irrelevant-ideal preservation and naturality under arbitrary base change -/

section MapBaseChange

variable {Y : Scheme.{u}} (f : Y ⟶ X) (A : GradedQuasicoherentAlgebra X)

private structure AffinePairIndex (f : Y ⟶ X) : Type u where
  U : X.AffineZariskiSite
  V : Y.AffineZariskiSite
  hVU : V.toOpens ≤ f ⁻¹ᵁ U.toOpens

private def affinePairProjCover : ((pullback f).obj A).obj.relativeProj.OpenCover :=
  Scheme.Cover.mkOfCovers (AffinePairIndex f)
    (fun p ↦ Proj (((pullback f).obj A).obj.gradedSectionsGrading p.V.toOpens))
    (fun p ↦ ((pullback f).obj A).obj.relativeProjCover.f p.V)
    (fun z ↦ by
      let y := ((pullback f).obj A).obj.relativeProjToBase z
      obtain ⟨U, hU, hyU, -⟩ :=
        exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f y))
      obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ f ⁻¹ᵁ U from hyU)
      have hzV : z ∈ ((pullback f).obj A).obj.relativeProjToBase ⁻¹ᵁ V := hyV
      rw [((pullback f).obj A).obj.relativeProjToBase_preimage ⟨V, hV⟩] at hzV
      obtain ⟨w, hw⟩ := hzV
      exact ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, hVU⟩, w, hw⟩)
    (fun p ↦ ((pullback f).obj A).obj.isOpenImmersion_relativeProjCover_f p.V)

private lemma mem_map_restrict_basicOpen_of_irrelevant {B : GradedQuasicoherentAlgebra X}
    (φ : B ⟶ A) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    (g : Γ(Y, V)) (hgU : Y.basicOpen g ≤ f ⁻¹ᵁ U)
    (hφU : HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ.hom U))
    {n : ℕ} (hn : 0 < n) {z : ⨁ d, Γ(((pullback f).obj A).obj.X d, V)}
    (hz : z ∈ ((pullback f).obj A).obj.gradedSectionsGrading V n) :
    ((pullback f).obj A).obj.restrictGradedSections (homOfLE (Y.basicOpen_le g)) z ∈
      Ideal.map (((pullback f).obj A).obj.restrictGradedSections (homOfLE (Y.basicOpen_le g)))
        ((HomogeneousIdeal.irrelevant (((pullback f).obj B).obj.gradedSectionsGrading V)).map
          (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom V)).toIdeal := by
  let W := Y.basicOpen g
  let FA := ((pullback f).obj A).obj
  let FB := ((pullback f).obj B).obj
  let resA := FA.restrictGradedSectionsGradedHom (homOfLE (Y.basicOpen_le g))
  let φV := CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom V
  let φW := CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom W
  let pbA := pullbackRestrictGradedSectionsGradedHom f A hgU
  let pbB := pullbackRestrictGradedSectionsGradedHom f B hgU
  have h1 : HomogeneousIdeal.irrelevant (FA.gradedSectionsGrading W) ≤
      ((HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map pbB).map φW := by
    rw [HomogeneousIdeal.map_map,
      gradedSectionsGradedHom_comp_pullbackRestrictGradedSectionsGradedHom f hgU φ,
      ← HomogeneousIdeal.map_map]
    exact (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A hgU hU
      (hV.basicOpen g)).trans (HomogeneousIdeal.map_mono pbA hφU)
  have h2 : HomogeneousIdeal.irrelevant (FA.gradedSectionsGrading W) ≤
      ((HomogeneousIdeal.irrelevant (FB.gradedSectionsGrading V)).map φV).map resA := by
    rw [HomogeneousIdeal.map_map,
      ← CommMon.gradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom
        ((pullback f).map φ).hom (homOfLE (Y.basicOpen_le g)), ← HomogeneousIdeal.map_map]
    exact h1.trans (HomogeneousIdeal.map_mono φW
      ((HomogeneousIdeal.map_irrelevant_le_irrelevant pbB).trans
        (FB.irrelevant_le_map_restrictGradedSectionsGradedHom g hV (homOfLE (Y.basicOpen_le g)))))
  rw [← CommMon.restrictGradedSectionsGradedHom_apply,
    ← CommMon.restrictGradedSectionsGradedHom_toRingHom]
  exact h2 (HomogeneousIdeal.mem_irrelevant_of_mem _ hn (resA.map_mem hz))

/-- **Irrelevant-ideal preservation under base change**: `(pullback f).map φ` satisfies the
irrelevant-ideal containment over affine opens of `Y` whenever `φ` does over `X`. -/
theorem irrelevant_le_map_pullback_map {B : GradedQuasicoherentAlgebra X} (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ.hom U)) :
    ∀ V : Y.Opens, IsAffineOpen V →
      HomogeneousIdeal.irrelevant (((pullback f).obj A).obj.gradedSectionsGrading V) ≤
        (HomogeneousIdeal.irrelevant (((pullback f).obj B).obj.gradedSectionsGrading V)).map
          (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom V) := by
  intro V hV
  -- Step 1: Cover `V` by principal opens `D_V(g_y)` mapping into affine opens `U_y` of `X`.
  have hcov : ∀ y : V, ∃ (U : X.Opens) (g : Γ(Y, V)),
      IsAffineOpen U ∧ y.1 ∈ Y.basicOpen g ∧ Y.basicOpen g ≤ f ⁻¹ᵁ U := fun y ↦ by
    obtain ⟨U, hU, hyU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f.base y.1))
    obtain ⟨g, hgU, hyg⟩ := hV.exists_basicOpen_le (⟨y.1, hyU⟩ : ↥(f ⁻¹ᵁ U)) y.2
    exact ⟨U, g, hU, hyg, hgU⟩
  choose Uf gf hUf hygf hgUf using hcov
  have hspan_all : Ideal.span (Set.range gf) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp fun y hy ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨gf ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩, hygf ⟨y, hy⟩⟩
  refine (HomogeneousIdeal.irrelevant_le _).mpr fun n hn z hz ↦ ?_
  let R := ⨁ d, Γ(((pullback f).obj A).obj.X d, V)
  let J : Ideal R := ((HomogeneousIdeal.irrelevant
    (((pullback f).obj B).obj.gradedSectionsGrading V)).map
    (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom V)).toIdeal
  change z ∈ J
  -- Step 2: By localization on each `D_V(g_y)`, some power of `g_y` multiplies `z` into `J`.
  choose mf hmf using fun s : Set.range gf ↦
    show ∃ m : ℕ, algebraMap Γ(Y, V) R (s.1 ^ m) * z ∈ J from by
    rcases s with ⟨_, y, rfl⟩
    let := (((pullback f).obj A).obj.restrictGradedSections
      (homOfLE (Y.basicOpen_le (gf y)))).toAlgebra
    have : IsLocalization.Away (algebraMap Γ(Y, V) R (gf y))
        (⨁ d, Γ(((pullback f).obj A).obj.X d, Y.basicOpen (gf y))) :=
      ((pullback f).obj A).obj.isLocalization_gradedSections_basicOpen hV (gf y)
    obtain ⟨_, ⟨m, rfl⟩, htz⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (algebraMap Γ(Y, V) R (gf y)))
      (⨁ d, Γ(((pullback f).obj A).obj.X d, Y.basicOpen (gf y))) J z).mp
      (mem_map_restrict_basicOpen_of_irrelevant f A φ (hUf y) hV (gf y) (hgUf y)
        (hφ (Uf y) (hUf y)) hn hz)
    exact ⟨m, by rwa [map_pow]⟩
  -- Step 3: Since `{g_y}` generates `⊤`, so does `{g_y ^ m_y}`, whence `1 * z ∈ J`.
  have hpow_top : Ideal.span (Set.range fun s : Set.range gf ↦ s.1 ^ mf s) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    exact h𝔪.ne_top (top_unique (hspan_all ▸ Ideal.span_le.mpr (by
      rintro _ ⟨y, rfl⟩
      exact h𝔪.isPrime.mem_of_pow_mem (mf ⟨gf y, ⟨y, rfl⟩⟩)
        (hle (Ideal.subset_span ⟨⟨gf y, ⟨y, rfl⟩⟩, rfl⟩)))))
  let Iz : Ideal Γ(Y, V) :=
    { carrier := { r | algebraMap Γ(Y, V) R r * z ∈ J }
      add_mem' {a b} ha hb := by
        change algebraMap _ R (a + b) * z ∈ J
        rw [map_add, add_mul]
        exact J.add_mem ha hb
      zero_mem' := by
        change algebraMap _ R 0 * z ∈ J
        rw [map_zero, zero_mul]
        exact J.zero_mem
      smul_mem' c {a} ha := by
        change algebraMap _ R (c • a) * z ∈ J
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact J.mul_mem_left _ ha }
  have h1 : (1 : Γ(Y, V)) ∈ Iz :=
    (Ideal.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hmf s)) (hpow_top.symm ▸ Submodule.mem_top)
  change algebraMap Γ(Y, V) R 1 * z ∈ J at h1
  rwa [map_one, one_mul] at h1

/-- **Naturality of `relativeProjPullbackFst` with `relativeProjMap`** for any `φ : B ⟶ A`
satisfying the irrelevant-ideal condition over affine opens. -/
theorem relativeProjMap_pullback_relativeProjPullbackFst {B : GradedQuasicoherentAlgebra X}
    (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ.hom U)) :
    CommMon.relativeProjMap ((pullback f).map φ).hom
        (irrelevant_le_map_pullback_map f A φ hφ) ≫
      relativeProjPullbackFst f B =
      relativeProjPullbackFst f A ≫ CommMon.relativeProjMap φ.hom hφ := by
  refine (affinePairProjCover f A).hom_ext _ _ fun (p : AffinePairIndex f) ↦ ?_
  change colimit.ι ((pullback f).obj A).obj.relativeProjGluingData.functor p.V ≫
      (CommMon.relativeProjMap ((pullback f).map φ).hom
        (irrelevant_le_map_pullback_map f A φ hφ) ≫ relativeProjPullbackFst f B) =
    colimit.ι ((pullback f).obj A).obj.relativeProjGluingData.functor p.V ≫
      (relativeProjPullbackFst f A ≫ CommMon.relativeProjMap φ.hom hφ)
  have hL : colimit.ι ((pullback f).obj A).obj.relativeProjGluingData.functor p.V ≫
        (CommMon.relativeProjMap ((pullback f).map φ).hom
          (irrelevant_le_map_pullback_map f A φ hφ) ≫ relativeProjPullbackFst f B) =
      (Proj.map (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom p.V.toOpens)
            (irrelevant_le_map_pullback_map f A φ hφ p.V.toOpens p.V.2) ≫
          Proj.map (pullbackRestrictGradedSectionsGradedHom f B p.hVU)
            (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f B p.hVU p.U.2 p.V.2)) ≫
        colimit.ι B.obj.relativeProjGluingData.functor p.U :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ relativeProjPullbackFst f B) (CommMon.ι_relativeProjMap _ _ p.V)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·)
            (relativeProjCover_f_relativeProjPullbackFst f B p.U p.V p.hVU)).trans
            (Category.assoc _ _ _).symm
  have hM : (Proj.map (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom p.V.toOpens)
            (irrelevant_le_map_pullback_map f A φ hφ p.V.toOpens p.V.2) ≫
          Proj.map (pullbackRestrictGradedSectionsGradedHom f B p.hVU)
            (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f B p.hVU p.U.2 p.V.2)) ≫
        colimit.ι B.obj.relativeProjGluingData.functor p.U =
      (Proj.map (pullbackRestrictGradedSectionsGradedHom f A p.hVU)
            (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A p.hVU p.U.2 p.V.2) ≫
          Proj.map (CommMon.gradedSectionsGradedHom φ.hom p.U.toOpens)
            (hφ p.U.toOpens p.U.2)) ≫
        colimit.ι B.obj.relativeProjGluingData.functor p.U := by
    congr 1
    rw [← Proj.map_comp, ← Proj.map_comp]
    exact Proj.map_congr
      (gradedSectionsGradedHom_comp_pullbackRestrictGradedSectionsGradedHom f p.hVU φ) _ _
  have hR : colimit.ι ((pullback f).obj A).obj.relativeProjGluingData.functor p.V ≫
        (relativeProjPullbackFst f A ≫ CommMon.relativeProjMap φ.hom hφ) =
      (Proj.map (pullbackRestrictGradedSectionsGradedHom f A p.hVU)
            (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A p.hVU p.U.2 p.V.2) ≫
          Proj.map (CommMon.gradedSectionsGradedHom φ.hom p.U.toOpens)
            (hφ p.U.toOpens p.U.2)) ≫
        colimit.ι B.obj.relativeProjGluingData.functor p.U :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ CommMon.relativeProjMap φ.hom hφ)
        (relativeProjCover_f_relativeProjPullbackFst f A p.U p.V p.hVU)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (CommMon.ι_relativeProjMap φ.hom hφ p.U)).trans
            (Category.assoc _ _ _).symm
  exact hL.trans (hM.trans hR.symm)

end MapBaseChange

/-! ### 2. Pseudofunctoriality, open restrictions, and schematic fibers -/

section Pseudofunctoriality

private lemma pullbackId_inv_app_sections (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackId X).inv.app M).app U s =
      (𝟙 X : X ⟶ X).pullbackSections M U s := by
  have h := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)) (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  have happ : ((Scheme.Modules.pullbackId X).hom.app M).app U
      ((𝟙 X : X ⟶ X).pullbackSections M U s) = s := by
    have h1 := congrArg (fun a : M ⟶ (Scheme.Modules.pushforward (𝟙 X)).obj M ↦ a.app U s) h
    change s = ((Scheme.Modules.pullbackId X).hom.app M).app U
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M).app U s) at h1
    rw [← Scheme.Hom.pullbackSections_apply (𝟙 X) M U s] at h1
    exact h1.symm
  have hcancel := congrArg
    (fun a : (Scheme.Modules.pullback (𝟙 X)).obj M ⟶ (Scheme.Modules.pullback (𝟙 X)).obj M ↦
      a.app U ((𝟙 X : X ⟶ X).pullbackSections M U s))
    ((Scheme.Modules.pullbackId X).app M).hom_inv_id
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hcancel
  exact (congrArg (((Scheme.Modules.pullbackId X).inv.app M).app U) happ).symm.trans hcancel

private lemma gradedSectionsGradedHom_pullbackId_inv (A : GradedQuasicoherentAlgebra X)
    (U : X.Opens) :
    CommMon.gradedSectionsGradedHom ((pullbackId X).inv.app A).hom U =
      pullbackRestrictGradedSectionsGradedHom (𝟙 X) A (le_rfl : U ≤ (𝟙 X) ⁻¹ᵁ U) := by
  refine GradedRingHom.ext fun x ↦ DFinsupp.ext fun n ↦ ?_
  have hL : (CommMon.gradedSectionsGradedHom ((pullbackId X).inv.app A).hom U x) n =
      (((pullbackId X).inv.app A).hom.hom.hom n).app U (x n) :=
    (congrArg (fun y : ⨁ m, Γ(((pullback (𝟙 X)).obj A).obj.X m, U) ↦ y n)
      (CommMon.gradedSectionsGradedHom_apply ((pullbackId X).inv.app A).hom U x)).trans
      (CommMon.gradedSectionsMap_apply ((pullbackId X).inv.app A).hom U x n)
  have hR : (pullbackRestrictGradedSectionsGradedHom (𝟙 X) A (le_rfl : U ≤ (𝟙 X) ⁻¹ᵁ U) x) n =
      (eqToHom (pullback_obj_obj_X (𝟙 X) A n).symm).app U
        ((𝟙 X : X ⟶ X).pullbackSectionsLE (A.obj.X n) U U le_rfl (x n)) :=
    (congrArg (fun y : ⨁ m, Γ(((pullback (𝟙 X)).obj A).obj.X m, U) ↦ y n)
      (pullbackRestrictGradedSectionsGradedHom_apply (𝟙 X) A le_rfl x)).trans
      (pullbackRestrictGradedSections_apply (𝟙 X) A le_rfl x n)
  have happ := congrArg (fun a : A.obj.X n ⟶ ((pullback (𝟙 X)).obj A).obj.X n ↦ a.app U (x n))
    (pullbackId_inv_app_hom_hom_hom A n)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
  exact hL.trans (happ.trans ((congrArg ((eqToHom (pullback_obj_obj_X (𝟙 X) A n).symm).app U)
    ((pullbackId_inv_app_sections (A.obj.X n) U (x n)).trans
      (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) (A.obj.X n) U (x n)).symm)).trans hR.symm))

private lemma chart_relativeProjIsoOfIso_hom {Z : Scheme.{u}} {P Q : GradedQuasicoherentAlgebra Z}
    (e : Q ≅ P) (w : Z.AffineZariskiSite) :
    P.obj.relativeProjCover.f w ≫ (relativeProjIsoOfIso e).hom =
      Proj.map (CommMon.gradedSectionsGradedHom e.hom.hom w.toOpens)
          (CommMon.irrelevant_le_map_of_isIso (objIsoOfIso e).hom w.toOpens) ≫
        Q.obj.relativeProjCover.f w := by
  rw [relativeProjIsoOfIso_hom]
  exact CommMon.ι_relativeProjMap e.hom.hom
    (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (objIsoOfIso e).hom U) w

/-- **Pseudofunctoriality along `𝟙 X`**: `(relativeProjIsoOfIso ((pullbackId X).app A)).symm.hom`
equals `relativeProjPullbackFst (𝟙 X) A`. -/
theorem relativeProjPullbackFst_id (A : GradedQuasicoherentAlgebra X) :
    relativeProjPullbackFst (𝟙 X) A = (relativeProjIsoOfIso ((pullbackId X).app A)).symm.hom := by
  refine ((pullback (𝟙 X)).obj A).obj.relativeProjCover.hom_ext _ _ fun U ↦ ?_
  change ((pullback (𝟙 X)).obj A).obj.relativeProjCover.f U ≫ relativeProjPullbackFst (𝟙 X) A =
    ((pullback (𝟙 X)).obj A).obj.relativeProjCover.f U ≫
      (relativeProjIsoOfIso ((pullbackId X).app A).symm).hom
  refine (relativeProjCover_f_relativeProjPullbackFst (𝟙 X) A U U le_rfl).trans ?_
  refine Eq.trans ?_ (chart_relativeProjIsoOfIso_hom ((pullbackId X).app A).symm U).symm
  exact congrArg (· ≫ A.obj.relativeProjCover.f U)
    (Proj.map_congr (gradedSectionsGradedHom_pullbackId_inv A U.toOpens).symm _ _)

private lemma pullbackComp_triple_eq {C : Type*} [Category C] {a b c d e : C}
    (h1 : a = b) (h2 : c = d) (h3 : b = c) (u : a ⟶ e) (v : d ⟶ e)
    (huv : u = eqToHom (h1.trans (h3.trans h2)) ≫ v) :
    eqToHom h2.symm ≫ eqToHom h3.symm ≫ eqToHom h1.symm ≫ u = v := by
  subst h1 h2 h3
  simp [huv]

private lemma gradedSectionsGradedHom_pullbackComp_hom {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (A : GradedQuasicoherentAlgebra X) {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ g ⁻¹ᵁ V) :
    (CommMon.gradedSectionsGradedHom ((pullbackComp g f).hom.app A).hom W).comp
        ((pullbackRestrictGradedSectionsGradedHom g ((pullback f).obj A) hWV).comp
          (pullbackRestrictGradedSectionsGradedHom f A hVU)) =
      pullbackRestrictGradedSectionsGradedHom (g ≫ f) A
        (hWV.trans (Set.preimage_mono hVU)) := by
  refine GradedRingHom.ext fun x ↦ DFinsupp.ext fun n ↦ ?_
  simp only [GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
    CommMon.gradedSectionsMap_apply, pullbackRestrictGradedSectionsGradedHom_apply,
    pullbackRestrictGradedSections_apply]
  rw [← g.pullbackSectionsLE_naturality _ V W hWV (eqToHom (pullback_obj_obj_X f A n).symm)]
  have hmor : (Scheme.Modules.pullback g).map (eqToHom (pullback_obj_obj_X f A n).symm) ≫
      eqToHom (pullback_obj_obj_X g ((pullback f).obj A) n).symm ≫
        (((pullbackComp g f).hom.app A).hom.hom.hom n) =
      (Scheme.Modules.pullbackComp g f).hom.app (A.obj.X n) ≫
        eqToHom (pullback_obj_obj_X (g ≫ f) A n).symm := by
    rw [eqToHom_map]
    exact pullbackComp_triple_eq (pullback_obj_obj_X g ((pullback f).obj A) n)
      (congrArg (Scheme.Modules.pullback g).obj (pullback_obj_obj_X f A n)) rfl
      (((pullbackComp g f).hom.app A).hom.hom.hom n) _
      (pullbackComp_hom_app_hom_hom_hom g f A n)
  have htot := congrArg
    (fun a : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj (A.obj.X n)) ⟶
        ((pullback (g ≫ f)).obj A).obj.X n ↦
      a.app W (g.pullbackSectionsLE _ V W hWV (f.pullbackSectionsLE _ U V hVU (x n)))) hmor
  simp only [Scheme.Modules.Hom.comp_app] at htot
  exact htot.trans (congrArg ((eqToHom (pullback_obj_obj_X (g ≫ f) A n).symm).app W)
    (Scheme.Hom.pullbackSectionsLE_comp_hom f (A.obj.X n) U g V hVU hWV (x n)))

private structure CompTripleIndex {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) : Type u where
  U : X.AffineZariskiSite
  V : Y.AffineZariskiSite
  W : Z.AffineZariskiSite
  hVU : V.toOpens ≤ f ⁻¹ᵁ U.toOpens
  hWV : W.toOpens ≤ g ⁻¹ᵁ V.toOpens

private def compTripleProjCover {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (A : GradedQuasicoherentAlgebra X) : ((pullback (g ≫ f)).obj A).obj.relativeProj.OpenCover :=
  Scheme.Cover.mkOfCovers (CompTripleIndex g f)
    (fun t ↦ Proj (((pullback (g ≫ f)).obj A).obj.gradedSectionsGrading t.W.toOpens))
    (fun t ↦ ((pullback (g ≫ f)).obj A).obj.relativeProjCover.f t.W)
    (fun p ↦ by
      let z := ((pullback (g ≫ f)).obj A).obj.relativeProjToBase p
      obtain ⟨U, hU, hzU, -⟩ :=
        exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f (g z)))
      obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show g z ∈ f ⁻¹ᵁ U from hzU)
      obtain ⟨W, hW, hzW, hWV⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ g ⁻¹ᵁ V from hzV)
      have hpW : p ∈ ((pullback (g ≫ f)).obj A).obj.relativeProjToBase ⁻¹ᵁ W := hzW
      rw [((pullback (g ≫ f)).obj A).obj.relativeProjToBase_preimage ⟨W, hW⟩] at hpW
      obtain ⟨q, hq⟩ := hpW
      exact ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, ⟨W, hW⟩, hVU, hWV⟩, q, hq⟩)
    (fun t ↦ ((pullback (g ≫ f)).obj A).obj.isOpenImmersion_relativeProjCover_f t.W)

private lemma four_comp_chart {C : Type*} [Category C] {a b c d e f' g' h' : C}
    {i1 : a ⟶ e} {i2 : b ⟶ f'} {i3 : c ⟶ g'} {i4 : d ⟶ h'}
    {p1 : a ⟶ b} {p2 : b ⟶ c} {p3 : c ⟶ d} {m1 : e ⟶ f'} {m2 : f' ⟶ g'} {m3 : g' ⟶ h'}
    (h1 : i1 ≫ m1 = p1 ≫ i2) (h2 : i2 ≫ m2 = p2 ≫ i3) (h3 : i3 ≫ m3 = p3 ≫ i4) :
    i1 ≫ m1 ≫ m2 ≫ m3 = (p1 ≫ p2 ≫ p3) ≫ i4 := by
  simp only [Category.assoc] at h1 h2 h3 ⊢
  rw [reassoc_of% h1, reassoc_of% h2, h3]

/-- **Pseudofunctoriality along `g ≫ f`**: `(pullbackComp g f).app A` identifies
`relativeProjPullbackFst (g ≫ f) A` with the composite projection. -/
theorem relativeProjPullbackFst_comp {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (A : GradedQuasicoherentAlgebra X) :
    relativeProjPullbackFst (g ≫ f) A = (relativeProjIsoOfIso ((pullbackComp g f).app A)).hom ≫
        relativeProjPullbackFst g ((pullback f).obj A) ≫ relativeProjPullbackFst f A := by
  refine (compTripleProjCover g f A).hom_ext _ _ fun (t : CompTripleIndex g f) ↦ ?_
  have hWU : t.W.toOpens ≤ (g ≫ f) ⁻¹ᵁ t.U.toOpens := t.hWV.trans (Set.preimage_mono t.hVU)
  let c₀ : Proj (((pullback (g ≫ f)).obj A).obj.gradedSectionsGrading t.W.toOpens) ⟶
      Proj (((pullback g).obj ((pullback f).obj A)).obj.gradedSectionsGrading t.W.toOpens) :=
    Proj.map (CommMon.gradedSectionsGradedHom ((pullbackComp g f).hom.app A).hom t.W.toOpens)
      (CommMon.irrelevant_le_map_of_isIso (objIsoOfIso ((pullbackComp g f).app A)).hom t.W.toOpens)
  let c₁ : Proj (((pullback g).obj ((pullback f).obj A)).obj.gradedSectionsGrading t.W.toOpens) ⟶
      Proj (((pullback f).obj A).obj.gradedSectionsGrading t.V.toOpens) :=
    Proj.map (pullbackRestrictGradedSectionsGradedHom g ((pullback f).obj A) t.hWV)
      (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom g ((pullback f).obj A) t.hWV
        t.V.2 t.W.2)
  let c₂ : Proj (((pullback f).obj A).obj.gradedSectionsGrading t.V.toOpens) ⟶
      Proj (A.obj.gradedSectionsGrading t.U.toOpens) :=
    Proj.map (pullbackRestrictGradedSectionsGradedHom f A t.hVU)
      (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom f A t.hVU t.U.2 t.V.2)
  have hcomp : c₀ ≫ c₁ ≫ c₂ = Proj.map (pullbackRestrictGradedSectionsGradedHom (g ≫ f) A hWU)
      (irrelevant_le_map_pullbackRestrictGradedSectionsGradedHom (g ≫ f) A hWU t.U.2 t.W.2) :=
    (congrArg (c₀ ≫ ·) (Proj.map_comp _ _ _ _).symm).trans <| (Proj.map_comp _ _ _ _).symm.trans <|
      Proj.map_congr (gradedSectionsGradedHom_pullbackComp_hom g f A t.hVU t.hWV) _ _
  have h1 : ((pullback (g ≫ f)).obj A).obj.relativeProjCover.f t.W ≫
        (relativeProjIsoOfIso ((pullbackComp g f).app A)).hom =
      c₀ ≫ ((pullback g).obj ((pullback f).obj A)).obj.relativeProjCover.f t.W :=
    chart_relativeProjIsoOfIso_hom ((pullbackComp g f).app A) t.W
  have h2 : ((pullback g).obj ((pullback f).obj A)).obj.relativeProjCover.f t.W ≫
        relativeProjPullbackFst g ((pullback f).obj A) =
      c₁ ≫ ((pullback f).obj A).obj.relativeProjCover.f t.V :=
    relativeProjCover_f_relativeProjPullbackFst g ((pullback f).obj A) t.V t.W t.hWV
  have h3 : ((pullback f).obj A).obj.relativeProjCover.f t.V ≫ relativeProjPullbackFst f A =
      c₂ ≫ A.obj.relativeProjCover.f t.U :=
    relativeProjCover_f_relativeProjPullbackFst f A t.U t.V t.hVU
  change ((pullback (g ≫ f)).obj A).obj.relativeProjCover.f t.W ≫
      relativeProjPullbackFst (g ≫ f) A =
    ((pullback (g ≫ f)).obj A).obj.relativeProjCover.f t.W ≫
      (relativeProjIsoOfIso ((pullbackComp g f).app A)).hom ≫
        relativeProjPullbackFst g ((pullback f).obj A) ≫ relativeProjPullbackFst f A
  refine (relativeProjCover_f_relativeProjPullbackFst (g ≫ f) A t.U t.W hWU).trans ?_
  exact (congrArg (· ≫ A.obj.relativeProjCover.f t.U) hcomp.symm).trans
    (four_comp_chart h1 h2 h3).symm

end Pseudofunctoriality

section OpenAndFiber

/-- **Base change along an open immersion**: `Proj_W(W.ι^* A) ≅ (p_A ⁻¹ᵁ W).toScheme` over `W`. -/
def relativeProjPullbackOpenIso (A : GradedQuasicoherentAlgebra X) (W : X.Opens) :
    ((pullback W.ι).obj A).obj.relativeProj ≅ (A.obj.relativeProjToBase ⁻¹ᵁ W).toScheme :=
  (isPullback_relativeProjPullbackFst W.ι A).isoIsPullback _ _
    (isPullback_morphismRestrict A.obj.relativeProjToBase W).flip

/-- Definitional unfolding of `relativeProjPullbackOpenIso`. -/
lemma relativeProjPullbackOpenIso_def (A : GradedQuasicoherentAlgebra X) (W : X.Opens) :
    relativeProjPullbackOpenIso A W = (isPullback_relativeProjPullbackFst W.ι A).isoIsPullback _ _
      (isPullback_morphismRestrict A.obj.relativeProjToBase W).flip := by rfl

/-- `relativeProjPullbackOpenIso` commutes with the open inclusion into `Proj_X(A)`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackOpenIso_hom_iota
    (A : GradedQuasicoherentAlgebra X) (W : X.Opens) :
    (relativeProjPullbackOpenIso A W).hom ≫ (A.obj.relativeProjToBase ⁻¹ᵁ W).ι =
      relativeProjPullbackFst W.ι A :=
  (isPullback_relativeProjPullbackFst W.ι A).isoIsPullback_hom_fst _ _ _

/-- `relativeProjPullbackOpenIso` is a `W`-scheme isomorphism. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackOpenIso_hom_morphismRestrict
    (A : GradedQuasicoherentAlgebra X) (W : X.Opens) :
    (relativeProjPullbackOpenIso A W).hom ≫ (A.obj.relativeProjToBase ∣_ W) =
      ((pullback W.ι).obj A).obj.relativeProjToBase :=
  (isPullback_relativeProjPullbackFst W.ι A).isoIsPullback_hom_snd _ _ _

/-- Inverse compatibility of `relativeProjPullbackOpenIso` with `relativeProjPullbackFst`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackOpenIso_inv_fst
    (A : GradedQuasicoherentAlgebra X) (W : X.Opens) :
    (relativeProjPullbackOpenIso A W).inv ≫ relativeProjPullbackFst W.ι A =
      (A.obj.relativeProjToBase ⁻¹ᵁ W).ι := by
  rw [← relativeProjPullbackOpenIso_hom_iota, Iso.inv_hom_id_assoc]

/-- Inverse compatibility of `relativeProjPullbackOpenIso` with `relativeProjToBase`. -/
@[reassoc (attr := simp)] theorem relativeProjPullbackOpenIso_inv_toBase
    (A : GradedQuasicoherentAlgebra X) (W : X.Opens) :
    (relativeProjPullbackOpenIso A W).inv ≫ ((pullback W.ι).obj A).obj.relativeProjToBase =
      A.obj.relativeProjToBase ∣_ W := by
  rw [← relativeProjPullbackOpenIso_hom_morphismRestrict, Iso.inv_hom_id_assoc]

/-- **Schematic fibers of relative `Proj`**: the schematic fiber `p_A.fiber x` over
`Spec (X.residueField x)` is canonically isomorphic to `Proj` of global sections of the pullback
along `X.fromSpecResidueField x`. -/
def relativeProjFiberIso (A : GradedQuasicoherentAlgebra X) (x : X) :
    A.obj.relativeProjToBase.fiber x ≅
      Proj (((pullback (X.fromSpecResidueField x)).obj A).obj.gradedSectionsGrading ⊤) :=
  (relativeProjPullbackIso (X.fromSpecResidueField x) A).symm ≪≫
    ((pullback (X.fromSpecResidueField x)).obj A).obj.relativeProjIsoProj

/-- Definitional unfolding of `relativeProjFiberIso`. -/
lemma relativeProjFiberIso_def (A : GradedQuasicoherentAlgebra X) (x : X) :
    relativeProjFiberIso A x = (relativeProjPullbackIso (X.fromSpecResidueField x) A).symm ≪≫
      ((pullback (X.fromSpecResidueField x)).obj A).obj.relativeProjIsoProj := by rfl

/-- `relativeProjFiberIso` is an isomorphism of schemes over `Spec (X.residueField x)`. -/
@[reassoc (attr := simp)] theorem relativeProjFiberIso_hom_toBase
    (A : GradedQuasicoherentAlgebra X) (x : X) :
    (relativeProjFiberIso A x).hom ≫ Proj.toSpecCoeff
        (((pullback (X.fromSpecResidueField x)).obj A).obj.gradedSectionsGrading ⊤) ≫
        Spec.map (Scheme.ΓSpecIso (X.residueField x)).inv =
      A.obj.relativeProjToBase.fiberToSpecResidueField x := by
  change ((relativeProjPullbackIso (X.fromSpecResidueField x) A).inv ≫
      ((pullback (X.fromSpecResidueField x)).obj A).obj.relativeProjIsoProj.hom) ≫ _ =
    Limits.pullback.snd A.obj.relativeProjToBase (X.fromSpecResidueField x)
  rw [← Scheme.isoSpec_Spec_inv, Category.assoc, CommMon.relativeProjIsoProj_hom_toBase]
  exact relativeProjPullbackIso_inv_toBase (X.fromSpecResidueField x) A

/-- Inverse compatibility of `relativeProjFiberIso` with `fiberToSpecResidueField`. -/
@[reassoc (attr := simp)] theorem relativeProjFiberIso_inv_fiberToSpecResidueField
    (A : GradedQuasicoherentAlgebra X) (x : X) :
    (relativeProjFiberIso A x).inv ≫ A.obj.relativeProjToBase.fiberToSpecResidueField x =
      Proj.toSpecCoeff
        (((pullback (X.fromSpecResidueField x)).obj A).obj.gradedSectionsGrading ⊤) ≫
        Spec.map (Scheme.ΓSpecIso (X.residueField x)).inv := by
  rw [← relativeProjFiberIso_hom_toBase, Iso.inv_hom_id_assoc]

/-- Inverse compatibility of `relativeProjFiberIso` with the fiber inclusion `fiberι`. -/
@[reassoc (attr := simp)] theorem relativeProjFiberIso_inv_fiberIota
    (A : GradedQuasicoherentAlgebra X) (x : X) :
    (relativeProjFiberIso A x).inv ≫ A.obj.relativeProjToBase.fiberι x =
      ((pullback (X.fromSpecResidueField x)).obj A).obj.relativeProjIsoProj.inv ≫
        relativeProjPullbackFst (X.fromSpecResidueField x) A := by
  change (((pullback (X.fromSpecResidueField x)).obj A).obj.relativeProjIsoProj.inv ≫
      (relativeProjPullbackIso (X.fromSpecResidueField x) A).hom) ≫
      Limits.pullback.fst A.obj.relativeProjToBase (X.fromSpecResidueField x) = _
  rw [Category.assoc, relativeProjPullbackIso_hom_fst]

/-- Forward compatibility of `relativeProjFiberIso` with the fiber inclusion `fiberι`. -/
@[reassoc (attr := simp)] theorem relativeProjFiberIso_hom_pullbackFst
    (A : GradedQuasicoherentAlgebra X) (x : X) :
    (relativeProjFiberIso A x).hom ≫
        ((pullback (X.fromSpecResidueField x)).obj A).obj.relativeProjIsoProj.inv ≫
        relativeProjPullbackFst (X.fromSpecResidueField x) A =
      A.obj.relativeProjToBase.fiberι x := by
  rw [← relativeProjFiberIso_inv_fiberIota, Iso.hom_inv_id_assoc]

end OpenAndFiber

end

end PaperLib.AlgebraicGeometry.ProjectiveSpectrum
