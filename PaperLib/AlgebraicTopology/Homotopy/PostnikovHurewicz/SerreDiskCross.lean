/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreCellularCoeff
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreMappingPath
public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# Disk and Ball Relative Cross-Product Isomorphisms

This module constructs the natural relative cross-product isomorphisms

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.thetaDisk`:
  `H_q(Y; R) ≅ H_{k+q}(D^k × Y, S^{k-1} × Y; R)`,
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.thetaBall`:
  `H_q(Y; R) ≅ H_{k+q}(B^k × Y, (B^k \ {0}) × Y; R)`,

aligned with the standard cellular fundamental class `TauCeti.singularHomologyDiskBoundaryPairIso`,
together with their compatibility along the radial inclusion and excision
(`thetaDisk_comp_sphereToPunct_eq_thetaBall_comp_ballToDisk`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.B.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Metric Set Topology unitInterval
open scoped Simplicial

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-- The lifted `k`-dimensional sup-norm real space in universe `u`. -/
abbrev ULiftRn (k : ℕ) : Type u := ULift.{u} (Fin k → ℝ)

theorem finrank_uliftRn (k : ℕ) : Module.finrank ℝ (ULiftRn.{u} k) = k := by
  have he : ULiftRn.{u} k ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [he.finrank_eq, Module.finrank_fin_fun]

/-- The closed unit ball in `ULiftRn k` as an object of `TopCat`. -/
abbrev diskTop (k : ℕ) : TopCat.{u} :=
  TopCat.of (closedBall (0 : ULiftRn.{u} k) 1)

/-- The unit sphere inside `diskTop k`. -/
abbrev sphereSub (k : ℕ) : Set (diskTop.{u} k) :=
  {x | (x : ULiftRn.{u} k) ∈ sphere (0 : ULiftRn.{u} k) 1}

/-- The punctured closed unit ball inside `diskTop k`. -/
abbrev diskPunctSub (k : ℕ) : Set (diskTop.{u} k) :=
  {x | (x : ULiftRn.{u} k) ≠ 0}

/-- The open unit ball in `ULiftRn k` as an object of `TopCat`. -/
abbrev ballTop (k : ℕ) : TopCat.{u} :=
  TopCat.of (ball (0 : ULiftRn.{u} k) 1)

/-- The punctured open unit ball inside `ballTop k`. -/
abbrev punctSub (k : ℕ) : Set (ballTop.{u} k) :=
  {x | (x : ULiftRn.{u} k) ≠ 0}

theorem sphereSub_subset_diskPunctSub (k : ℕ) :
    sphereSub.{u} k ⊆ diskPunctSub.{u} k := by
  intro x hx h0
  simp [h0] at hx

/-- Homeomorphism from the Euclidean disk `TopCat.disk k` to the sup-norm closed ball
`diskTop k`. -/
def euclidToDiskHomeo (k : ℕ) : TopCat.disk.{u} k ≃ₜ diskTop.{u} k :=
  (TauCeti.diskHomeomorphClosedBall.{u} k).trans
    { toFun := fun x ↦ ⟨ULift.up x.1,
        mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2)⟩
      invFun := fun y ↦ ⟨y.1.down,
        mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 y.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (Homeomorph.ulift.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _ }

@[simp]
theorem coe_euclidToDiskHomeo_apply (k : ℕ) (z : TopCat.disk.{u} k) :
    ((euclidToDiskHomeo.{u} k z : ULiftRn.{u} k).down : Fin k → ℝ) =
      (TauCeti.diskHomeomorphClosedBall.{u} k z : Fin k → ℝ) := (rfl)

theorem euclidToDiskHomeo_mem_sphere_iff (k : ℕ) (z : TopCat.disk.{u} k) :
    euclidToDiskHomeo.{u} k z ∈ sphereSub.{u} k ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} k) := by
  rw [← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff, ← coe_euclidToDiskHomeo_apply]
  exact mem_sphere_zero_iff_norm

/-- Isomorphism of pairs between `TauCeti.diskBoundaryPair k` and `(diskTop k, sphereSub k)`. -/
def diskBoundaryPairIsoDisk (k : ℕ) :
    TauCeti.diskBoundaryPair.{u} k ≅ TopPair.ofSubset (sphereSub.{u} k) :=
  let φ : TauCeti.diskBoundaryPair.{u} k ⟶ TopPair.ofSubset (sphereSub.{u} k) :=
    TopPair.ofHom (TopCat.isoOfHomeo (euclidToDiskHomeo.{u} k)).hom
      (TopCat.ofHom
        ⟨fun s ↦ ⟨euclidToDiskHomeo.{u} k (TopCat.diskBoundaryInclusion.{u} k s),
            (euclidToDiskHomeo_mem_sphere_iff k _).2 ⟨s, rfl⟩⟩,
          ((euclidToDiskHomeo.{u} k).continuous.comp
            (TopCat.diskBoundaryInclusion.{u} k).hom.continuous).subtype_mk _⟩)
      (by
        ext s
        rfl)
  have : IsIso (TopPair.Hom.fst φ) := inferInstanceAs
    (IsIso (TopCat.isoOfHomeo (euclidToDiskHomeo.{u} k)).hom)
  have : IsIso φ := TopPair.isIso_of_isIso_fst_of_surjective_snd φ fun y ↦ by
    obtain ⟨s, hs⟩ := (euclidToDiskHomeo_mem_sphere_iff k ((euclidToDiskHomeo.{u} k).symm y.1)).1
      (by simpa using y.2)
    refine ⟨s, Subtype.ext ?_⟩
    change euclidToDiskHomeo.{u} k (TopCat.diskBoundaryInclusion.{u} k s) = y.1
    rw [hs, Homeomorph.apply_symm_apply]
  asIso φ

@[simp]
theorem diskBoundaryPairIsoDisk_hom_fst (k : ℕ) :
    TopPair.Hom.fst (diskBoundaryPairIsoDisk.{u} k).hom =
      (TopCat.isoOfHomeo (euclidToDiskHomeo.{u} k)).hom := (rfl)

theorem coe_diskBoundaryPairIsoDisk_hom_snd_apply (k : ℕ) (s : TopCat.diskBoundary.{u} k) :
    (TopPair.Hom.snd (diskBoundaryPairIsoDisk.{u} k).hom s).1 =
      euclidToDiskHomeo.{u} k (TopCat.diskBoundaryInclusion.{u} k s) := (rfl)

variable (R : Type u) [CommRing R]

/-- The cellular fundamental-class isomorphism `H_k(diskTop k, sphereSub k; R) ≅ R`. -/
def diskGenIso (k : ℕ) :
    (TopPair.ofSubset (sphereSub.{u} k)).singularHomology (ModuleCat.of R R) k ≅
      ModuleCat.of R R :=
  (TopPair.singularHomologyMapIso (ModuleCat.of R R) (diskBoundaryPairIsoDisk.{u} k) k).symm ≪≫
    TauCeti.singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) k

theorem diskGenIso_inv (k : ℕ) :
    (diskGenIso R k).inv =
      (TauCeti.singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) k).inv ≫
        TopPair.singularHomologyMap (diskBoundaryPairIsoDisk.{u} k).hom (ModuleCat.of R R) k :=
  (rfl)

theorem isZero_diskPair_of_ne (k a : ℕ) (ha : a ≠ k) :
    IsZero ((TopPair.ofSubset (sphereSub.{u} k)).singularHomology (ModuleCat.of R R) a) :=
  (TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne (ModuleCat.of R R) ha).of_iso
    (TopPair.singularHomologyMapIso (ModuleCat.of R R) (diskBoundaryPairIsoDisk.{u} k) a).symm

private theorem euclidToDiskHomeo_eq_zero_iff (k : ℕ) (z : TopCat.disk.{u} k) :
    ((euclidToDiskHomeo.{u} k z : ULiftRn.{u} k) = 0) ↔ z = TauCeti.diskCenter.{u} k := by
  have h0 : (euclidToDiskHomeo.{u} k (TauCeti.diskCenter.{u} k) : ULiftRn.{u} k) = 0 := by
    apply ULift.ext
    rw [coe_euclidToDiskHomeo_apply, TauCeti.coe_diskHomeomorphClosedBall_apply,
      TauCeti.coe_diskCenter_down, ContinuousLinearEquiv.unitBallHomeomorph_apply, map_zero,
      gaugeRescale_zero]
    rfl
  constructor
  · intro hz
    apply (euclidToDiskHomeo.{u} k).injective
    exact Subtype.ext (hz.trans h0.symm)
  · rintro rfl
    exact h0

/-- Pair map `(diskTop k, sphereSub k) ⟶ (diskTop k, diskPunctSub k)`. -/
def sphereToPunctPair (k : ℕ) :
    TopPair.ofSubset (sphereSub.{u} k) ⟶ TopPair.ofSubset (diskPunctSub.{u} k) :=
  TopPair.ofSubsetMap (𝟙 (diskTop.{u} k)) fun _ hx ↦ sphereSub_subset_diskPunctSub k hx

@[simp]
theorem sphereToPunctPair_fst (k : ℕ) :
    TopPair.Hom.fst (sphereToPunctPair.{u} k) = 𝟙 (diskTop.{u} k) :=
  TopPair.ofSubsetMap_fst _ _

/-- The inclusion `(diskTop k, sphereSub k) ⟶ (diskTop k, diskPunctSub k)` induces an isomorphism
on singular homology in every degree. -/
theorem isIso_singularHomologyMap_sphereToPunctPair (k : ℕ) (M : ModuleCat.{u} R) (m : ℕ) :
    IsIso (TopPair.singularHomologyMap (sphereToPunctPair.{u} k) M m) := by
  let ePunct : TopPair.ofSubset ({TauCeti.diskCenter.{u} k}ᶜ : Set (TopCat.disk.{u} k)) ≅
      TopPair.ofSubset (diskPunctSub.{u} k) :=
    TopPair.ofSubsetIso (euclidToDiskHomeo.{u} k) fun z ↦ by
      change z ≠ TauCeti.diskCenter.{u} k ↔ (euclidToDiskHomeo.{u} k z : ULiftRn.{u} k) ≠ 0
      exact not_congr (euclidToDiskHomeo_eq_zero_iff k z).symm
  have hcomm : (diskBoundaryPairIsoDisk.{u} k).hom ≫ sphereToPunctPair.{u} k =
      TauCeti.diskBoundaryPairToComplDiskCenter.{u} k ≫ ePunct.hom := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst (sphereToPunctPair.{u} k) = 𝟙 (diskTop.{u} k) :=
      TopPair.ofSubsetMap_fst _ _
    have hR : TopPair.Hom.fst ePunct.hom =
        TopCat.ofHom (X := TopCat.disk.{u} k) (Y := diskTop.{u} k) (euclidToDiskHomeo.{u} k) := by
      dsimp only [ePunct]
      exact (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom (euclidToDiskHomeo.{u} k) _)).trans
        (TopPair.ofSubsetMap_fst _ _)
    ext z
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    change TopPair.Hom.fst (sphereToPunctPair.{u} k)
        (TopPair.Hom.fst (diskBoundaryPairIsoDisk.{u} k).hom z) =
      TopPair.Hom.fst ePunct.hom
        (TopPair.Hom.fst (TauCeti.diskBoundaryPairToComplDiskCenter.{u} k) z)
    rw [hL, hR, diskBoundaryPairIsoDisk_hom_fst, TauCeti.diskBoundaryPairToComplDiskCenter_fst]
    rfl
  have hmap := congrArg (fun φ ↦ TopPair.singularHomologyMap φ M m) hcomm
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hmap
  have : IsIso (TopPair.singularHomologyMap
      (TauCeti.diskBoundaryPairToComplDiskCenter.{u} k) M m) :=
    TauCeti.isIso_singularHomologyMap_diskBoundaryPairToComplDiskCenter M k m
  have : IsIso (TopPair.singularHomologyMap (diskBoundaryPairIsoDisk.{u} k).hom M m ≫
      TopPair.singularHomologyMap (sphereToPunctPair.{u} k) M m) := by
    rw [hmap]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (TopPair.singularHomologyMap (diskBoundaryPairIsoDisk.{u} k).hom M m) _

/-- The open-ball inclusion `ballTop k ⟶ diskTop k`. -/
def ballToDiskIncl (k : ℕ) : ballTop.{u} k ⟶ diskTop.{u} k :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.1, ball_subset_closedBall x.2⟩, continuous_subtype_val.subtype_mk _⟩

@[simp]
theorem coe_ballToDiskIncl_apply (k : ℕ) (x : ballTop.{u} k) :
    (ballToDiskIncl.{u} k x : ULiftRn.{u} k) = (x : ULiftRn.{u} k) := (rfl)

theorem mapsTo_ballToDiskIncl_punct (k : ℕ) :
    Set.MapsTo (ballToDiskIncl.{u} k) (punctSub.{u} k) (diskPunctSub.{u} k) :=
  fun _ hx ↦ hx

theorem mapsTo_ballToDiskIncl_whiskerRight (k : ℕ) (Y : TopCat.{u}) :
    Set.MapsTo (ballToDiskIncl.{u} k ▷ Y)
      (CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)
      (CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k) :=
  fun _ hx ↦ hx

/-- The pair inclusion `(ballTop k, punctSub k) ⟶ (diskTop k, diskPunctSub k)`. -/
def ballToDiskPair (k : ℕ) :
    TopPair.ofSubset (punctSub.{u} k) ⟶ TopPair.ofSubset (diskPunctSub.{u} k) :=
  TopPair.ofSubsetMap (ballToDiskIncl.{u} k) (mapsTo_ballToDiskIncl_punct k)

@[simp]
theorem ballToDiskPair_fst (k : ℕ) :
    TopPair.Hom.fst (ballToDiskPair.{u} k) = ballToDiskIncl.{u} k :=
  TopPair.ofSubsetMap_fst _ _

private abbrev diskInteriorSet (k : ℕ) : Set (diskTop.{u} k) :=
  {x | (x : ULiftRn.{u} k) ∈ ball (0 : ULiftRn.{u} k) 1}

private def ballInterHomeo (k : ℕ) :
    ballTop.{u} k ≃ₜ TopCat.of (diskInteriorSet.{u} k) where
  toFun x := ⟨⟨x.1, ball_subset_closedBall x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Excision isomorphism `(ballTop k, punctSub k) ⟶ (diskTop k, diskPunctSub k)` on homology. -/
theorem isIso_singularHomologyMap_ballToDiskPair (k : ℕ) (M : ModuleCat.{u} R) (m : ℕ) :
    IsIso (TopPair.singularHomologyMap (ballToDiskPair.{u} k) M m) := by
  let U : Set (diskTop.{u} k) := diskInteriorSet.{u} k
  let K : Set (diskTop.{u} k) := {x | (x : ULiftRn.{u} k) = 0}
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have hK : IsClosed K := isClosed_singleton.preimage continuous_subtype_val
  have hKU : K ⊆ U := fun x hx ↦ by
    change (x : ULiftRn.{u} k) ∈ ball (0 : ULiftRn.{u} k) 1
    rw [show (x : ULiftRn.{u} k) = 0 from hx]
    exact mem_ball_self one_pos
  have hexc : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := diskTop.{u} k) U Kᶜ) M m) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset M hU hK hKU m
  let e : TopPair.ofSubset (punctSub.{u} k) ≅
      TopPair.ofSubset (X := TopCat.of U) (Subtype.val ⁻¹' Kᶜ) :=
    TopPair.ofSubsetIso (ballInterHomeo.{u} k) fun _ ↦ Iff.rfl
  have hfac : ballToDiskPair.{u} k = e.hom ≫ TopPair.excisionMap (X := diskTop.{u} k) U Kᶜ := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst (ballToDiskPair.{u} k) = ballToDiskIncl.{u} k :=
      TopPair.ofSubsetMap_fst _ _
    have hR : TopPair.Hom.fst e.hom = TopCat.ofHom (ballInterHomeo.{u} k) :=
      (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom _ _)).trans (TopPair.ofSubsetMap_fst _ _)
    ext x
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply]
    change TopPair.Hom.fst (ballToDiskPair.{u} k) x = (TopPair.Hom.fst e.hom x).1
    rw [hL, hR]
    rfl
  rw [hfac, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso

/-- Excision isomorphism `(ballTop k × Y, punctSub k × Y) ⟶ (diskTop k × Y, diskPunctSub k × Y)`. -/
theorem isIso_singularHomologyMap_ballToDiskPair_prod (k : ℕ) (Y : TopCat.{u})
    (M : ModuleCat.{u} R) (m : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap
        (B := CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)
        (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
        (ballToDiskIncl.{u} k ▷ Y) (mapsTo_ballToDiskIncl_whiskerRight k Y)) M m) := by
  let U : Set (diskTop.{u} k ⊗ Y : TopCat.{u}) :=
    CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskInteriorSet.{u} k
  let K : Set (diskTop.{u} k ⊗ Y : TopCat.{u}) :=
    CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' {x | (x : ULiftRn.{u} k) = 0}
  have hU : IsOpen U := (isOpen_ball.preimage continuous_subtype_val).preimage
    (CartesianMonoidalCategory.fst (diskTop.{u} k) Y).hom.continuous
  have hK : IsClosed K := (isClosed_singleton.preimage continuous_subtype_val).preimage
    (CartesianMonoidalCategory.fst (diskTop.{u} k) Y).hom.continuous
  have hKU : K ⊆ U := fun z hz ↦ by
    change (z.1 : ULiftRn.{u} k) ∈ ball (0 : ULiftRn.{u} k) 1
    rw [show (z.1 : ULiftRn.{u} k) = 0 from hz]
    exact mem_ball_self one_pos
  have hexc : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := (diskTop.{u} k ⊗ Y : TopCat.{u})) U Kᶜ) M m) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset M hU hK hKU m
  have hsub : Continuous (fun z : (TopCat.of U : TopCat.{u}) ↦
      (z.1 : (diskTop.{u} k ⊗ Y : TopCat.{u}))) := continuous_subtype_val
  let eH : (ballTop.{u} k ⊗ Y : TopCat.{u}) ≃ₜ TopCat.of U :=
    { toFun := fun z ↦ ⟨(⟨z.1.1, ball_subset_closedBall z.1.2⟩, z.2), z.1.2⟩
      invFun := fun z ↦ (⟨z.1.1.1, z.2⟩, z.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
          continuous_snd).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp
          ((CartesianMonoidalCategory.fst (diskTop.{u} k) Y).hom.continuous.comp hsub)).subtype_mk
          _).prodMk
          ((CartesianMonoidalCategory.snd (diskTop.{u} k) Y).hom.continuous.comp hsub) }
  let e : TopPair.ofSubset (CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k) ≅
      TopPair.ofSubset (X := TopCat.of U) (Subtype.val ⁻¹' Kᶜ) :=
    TopPair.ofSubsetIso eH fun _ ↦ Iff.rfl
  have hfac : TopPair.ofSubsetMap
        (B := CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)
        (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
        (ballToDiskIncl.{u} k ▷ Y) (mapsTo_ballToDiskIncl_whiskerRight k Y) =
      e.hom ≫ TopPair.excisionMap (X := (diskTop.{u} k ⊗ Y : TopCat.{u})) U Kᶜ := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst (TopPair.ofSubsetMap (ballToDiskIncl.{u} k ▷ Y)
        (mapsTo_ballToDiskIncl_whiskerRight k Y)) = ballToDiskIncl.{u} k ▷ Y :=
      TopPair.ofSubsetMap_fst _ _
    have hR : TopPair.Hom.fst e.hom =
        TopCat.ofHom (X := (ballTop.{u} k ⊗ Y : TopCat.{u})) (Y := TopCat.of U) eH := by
      dsimp only [e]
      exact (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom eH _)).trans
        (TopPair.ofSubsetMap_fst _ _)
    ext z
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply]
    change TopPair.Hom.fst (TopPair.ofSubsetMap (ballToDiskIncl.{u} k ▷ Y)
        (mapsTo_ballToDiskIncl_whiskerRight k Y)) z = (TopPair.Hom.fst e.hom z).1
    rw [hL, hR]
    rfl
  rw [hfac, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso

/-- Canonical isomorphism `H_a(diskTop k, sphereSub k; R) ≅ H_a(ballTop k, punctSub k; R)`. -/
def diskToBallBaseIso (k a : ℕ) :
    (TopPair.ofSubset (sphereSub.{u} k)).singularHomology (ModuleCat.of R R) a ≅
      (TopPair.ofSubset (punctSub.{u} k)).singularHomology (ModuleCat.of R R) a :=
  have : IsIso (TopPair.singularHomologyMap (sphereToPunctPair.{u} k) (ModuleCat.of R R) a) :=
    isIso_singularHomologyMap_sphereToPunctPair R k (ModuleCat.of R R) a
  have : IsIso (TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) a) :=
    isIso_singularHomologyMap_ballToDiskPair R k (ModuleCat.of R R) a
  asIso (TopPair.singularHomologyMap (sphereToPunctPair.{u} k) (ModuleCat.of R R) a) ≪≫
    (asIso (TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) a)).symm

theorem diskToBallBaseIso_hom (k a : ℕ) :
    have : IsIso (TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) a) :=
      isIso_singularHomologyMap_ballToDiskPair R k (ModuleCat.of R R) a
    (diskToBallBaseIso R k a).hom =
      TopPair.singularHomologyMap (sphereToPunctPair.{u} k) (ModuleCat.of R R) a ≫
        inv (TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) a) := (rfl)

/-- Canonical generator isomorphism `H_k(ballTop k, punctSub k; R) ≅ R`. -/
def ballGenIso (k : ℕ) :
    (TopPair.ofSubset (punctSub.{u} k)).singularHomology (ModuleCat.of R R) k ≅
      ModuleCat.of R R :=
  (diskToBallBaseIso R k k).symm ≪≫ diskGenIso R k

theorem ballGenIso_inv (k : ℕ) :
    (ballGenIso R k).inv = (diskGenIso R k).inv ≫ (diskToBallBaseIso R k k).hom := (rfl)

theorem isZero_ballPair_of_ne (k a : ℕ) (ha : a ≠ k) :
    IsZero ((TopPair.ofSubset (punctSub.{u} k)).singularHomology (ModuleCat.of R R) a) :=
  (isZero_diskPair_of_ne R k a ha).of_iso (diskToBallBaseIso R k a).symm

/-- Coefficient-unitor isomorphism `H_n(P; R ⊗ R) ≅ H_n(P; R)` on any pair `P`. -/
def coeffLamPair (P : TopPair.{u}) (n : ℕ) :
    P.singularHomology (ModuleCat.of R R ⊗ ModuleCat.of R R) n ≅
      P.singularHomology (ModuleCat.of R R) n :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).mapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).mapIso
      (λ_ (ModuleCat.of R R))).app (TopPair.toSSetPair.obj P))

/-- Coefficient-unitor isomorphism `H_n(X; R ⊗ R) ≅ H_n(X; R)` on any space `X`. -/
def coeffLamSpace (X : TopCat.{u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R ⊗ ModuleCat.of R R)).obj X ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).mapIso
      (λ_ (ModuleCat.of R R))).app (TopCat.toSSet.obj X))

theorem coeffLamPair_hom_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap f (ModuleCat.of R R ⊗ ModuleCat.of R R) n ≫
        (coeffLamPair R Q n).hom =
      (coeffLamPair R P n).hom ≫ TopPair.singularHomologyMap f (ModuleCat.of R R) n := by
  have h := ((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map
    (λ_ (ModuleCat.of R R)).hom).naturality (TopPair.toSSetPair.map f)
  exact ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ n) h)).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

theorem coeffLamSpace_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R ⊗ ModuleCat.of R R) n ≫
        (coeffLamSpace R Y n).hom =
      (coeffLamSpace R X n).hom ≫ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) n := by
  have h := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
    (λ_ (ModuleCat.of R R)).hom).naturality (TopCat.toSSet.map f)
  exact ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ n) h)).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

theorem coeffLamPair_hom_comp_delta (P : TopPair.{u}) (n m : ℕ) (h : m + 1 = n) :
    (coeffLamPair R P n).hom ≫ P.singularHomologyδ (ModuleCat.of R R) n m h =
      P.singularHomologyδ (ModuleCat.of R R ⊗ ModuleCat.of R R) n m h ≫
        (coeffLamSpace R P.snd m).hom := by
  let φ : ModuleCat.of R R ⊗ ModuleCat.of R R ⟶ ModuleCat.of R R := (λ_ (ModuleCat.of R R)).hom
  let scMap : P.singularChainComplexShortComplex (ModuleCat.of R R ⊗ ModuleCat.of R R) ⟶
      P.singularChainComplexShortComplex (ModuleCat.of R R) :=
    { τ₁ := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
        (TopPair.toSSetPair.obj P).left
      τ₂ := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
        (TopPair.toSSetPair.obj P).right
      τ₃ := ((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
        (TopPair.toSSetPair.obj P)
      comm₁₂ := (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).naturality
        (TopPair.toSSetPair.obj P).hom).symm
      comm₂₃ := by
        have hπ := TopPair.singularChainComplexπ_coefficient_naturality P φ
        rw [TauCeti.singularChainComplexFunctor_map_app] at hπ
        exact hπ }
  exact (HomologicalComplex.HomologySequence.δ_naturality scMap
    (P.shortExact_singularChainComplexShortComplex _)
    (P.shortExact_singularChainComplexShortComplex _) n m (by simpa)).symm

theorem coeffLamSpace_hom_comp_pi (P : TopPair.{u}) (n : ℕ) :
    (coeffLamSpace R P.fst n).hom ≫ P.singularHomologyπ (ModuleCat.of R R) n =
      P.singularHomologyπ (ModuleCat.of R R ⊗ ModuleCat.of R R) n ≫
        (coeffLamPair R P n).hom := by
  have hπ := TopPair.singularChainComplexπ_coefficient_naturality P (λ_ (ModuleCat.of R R)).hom
  rw [TauCeti.singularChainComplexFunctor_map_app] at hπ
  exact ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ n) hπ)).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

private theorem isIso_singularHomologyCrossRel_of_concentrated {X Y : TopCat.{u}} {A : Set X}
    (k q : ℕ)
    (hzero : ∀ a, a ≠ k → IsZero ((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a))
    (hisoR : (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) k ≅ ModuleCat.of R R) :
    IsIso (TopCat.singularHomologyCrossRel X Y A (ModuleCat.of R R) (ModuleCat.of R R) k q
      (k + q) rfl) := by
  let K := (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R)
  let L := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)
  have : ∀ a, Module.Projective R (K.X a) := fun a ↦ by
    have : Projective (((TopPair.toSSetPair.obj (TopPair.ofSubset A)).right.chainComplex
        (ModuleCat.of R R)).X a) := by
      dsimp [SSet.chainComplex, SSet.chainComplexFunctor, sigmaConst]
      infer_instance
    have : Projective (K.X a) :=
      SSetPair.projective_chainComplex_X (ModuleCat.of R R) _ a
    exact inferInstance
  have : ∀ a, Module.Projective R (K.homology a) := fun a ↦ by
    by_cases ha : a = k
    · subst ha
      have : Projective (K.homology a) := Projective.of_iso hisoR.symm inferInstance
      exact inferInstance
    · have : Subsingleton (K.homology a) := ModuleCat.isZero_iff_subsingleton.1 (hzero a ha)
      exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton PUnit.{u + 1} (K.homology a))
  have : IsIso (TopCat.singularHomologyKunnethRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)
      (k + q)) :=
    (TopCat.isIso_singularHomologyKunnethRel_iff X Y A (ModuleCat.of R R) (ModuleCat.of R R)
      (k + q)).2 (HomologicalComplex.isIso_homologyKunneth_of_projective K L (k + q))
  have : IsIso (GradedObject.Monoidal.ιTensorObj
      (fun a ↦ (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a)
      (fun b ↦ ((singularHomologyFunctor (ModuleCat.{u} R) b).obj (ModuleCat.of R R)).obj Y)
      k q (k + q) rfl) :=
    GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left _ _ hzero q (k + q) rfl
  rw [← TopCat.ι_singularHomologyKunnethRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)
    (k + q) k q rfl]
  infer_instance

/-- Natural cross-product isomorphism `H_q(Y; R) ≅ H_{k+q}(diskTop k × Y, sphereSub k × Y; R)`. -/
def thetaDisk (k q : ℕ) (Y : TopCat.{u}) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj Y ≅
      (TopPair.ofSubset
        (CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' sphereSub.{u} k)).singularHomology
          (ModuleCat.of R R) (k + q) :=
  have := isIso_singularHomologyCrossRel_of_concentrated R (X := diskTop.{u} k) (Y := Y)
    (A := sphereSub.{u} k) k q (isZero_diskPair_of_ne R k) (diskGenIso R k)
  (λ_ _).symm ≪≫
    whiskerRightIso (diskGenIso R k).symm _ ≪≫
    asIso (TopCat.singularHomologyCrossRel (diskTop.{u} k) Y (sphereSub.{u} k)
      (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl) ≪≫
    coeffLamPair R _ (k + q)

theorem thetaDisk_hom (k q : ℕ) (Y : TopCat.{u}) :
    (thetaDisk R k q Y).hom =
      (λ_ _).inv ≫
        (diskGenIso R k).inv ▷
          ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj Y ≫
        TopCat.singularHomologyCrossRel (diskTop.{u} k) Y (sphereSub.{u} k)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫
        (coeffLamPair R _ (k + q)).hom := (rfl)

/-- Natural cross-product isomorphism `H_q(Y; R) ≅ H_{k+q}(ballTop k × Y, punctSub k × Y; R)`. -/
def thetaBall (k q : ℕ) (Y : TopCat.{u}) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj Y ≅
      (TopPair.ofSubset
        (CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)).singularHomology
          (ModuleCat.of R R) (k + q) :=
  have := isIso_singularHomologyCrossRel_of_concentrated R (X := ballTop.{u} k) (Y := Y)
    (A := punctSub.{u} k) k q (isZero_ballPair_of_ne R k) (ballGenIso R k)
  (λ_ _).symm ≪≫
    whiskerRightIso (ballGenIso R k).symm _ ≪≫
    asIso (TopCat.singularHomologyCrossRel (ballTop.{u} k) Y (punctSub.{u} k)
      (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl) ≪≫
    coeffLamPair R _ (k + q)

theorem thetaBall_hom (k q : ℕ) (Y : TopCat.{u}) :
    (thetaBall R k q Y).hom =
      (λ_ _).inv ≫
        (ballGenIso R k).inv ▷
          ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj Y ≫
        TopCat.singularHomologyCrossRel (ballTop.{u} k) Y (punctSub.{u} k)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫
        (coeffLamPair R _ (k + q)).hom := (rfl)

/-- Compatibility between `thetaDisk` and `thetaBall` along the radial inclusion and excision. -/
theorem thetaDisk_comp_sphereToPunct_eq_thetaBall_comp_ballToDisk (k q : ℕ) (Y : TopCat.{u}) :
    (thetaDisk R k q Y).hom ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap
            (B := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' sphereSub.{u} k)
            (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
            (𝟙 (diskTop.{u} k ⊗ Y)) fun _ hx ↦ sphereSub_subset_diskPunctSub k hx)
          (ModuleCat.of R R) (k + q) =
      (thetaBall R k q Y).hom ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap
            (B := CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)
            (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
            (ballToDiskIncl.{u} k ▷ Y) (mapsTo_ballToDiskIncl_whiskerRight k Y))
          (ModuleCat.of R R) (k + q) := by
  have h1 := TopCat.singularHomologyCrossRel_naturality (diskTop.{u} k) Y (sphereSub.{u} k)
    (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl
    (𝟙 (diskTop.{u} k)) (fun _ hx ↦ sphereSub_subset_diskPunctSub k hx) (𝟙 Y)
  have h2 := TopCat.singularHomologyCrossRel_naturality (ballTop.{u} k) Y (punctSub.{u} k)
    (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl
    (ballToDiskIncl.{u} k) (mapsTo_ballToDiskIncl_punct k) (𝟙 Y)
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at h1
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at h2
  have hbase : (diskGenIso R k).inv ≫
        TopPair.singularHomologyMap (sphereToPunctPair.{u} k) (ModuleCat.of R R) k =
      (ballGenIso R k).inv ≫
        TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) k := by
    simp only [ballGenIso, diskToBallBaseIso, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom,
      Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hlam1 := coeffLamPair_hom_naturality R
    (TopPair.ofSubsetMap
      (B := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' sphereSub.{u} k)
      (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
      (𝟙 (diskTop.{u} k ⊗ Y)) fun _ hx ↦ sphereSub_subset_diskPunctSub k hx)
    (k + q)
  have hlam2 := coeffLamPair_hom_naturality R
    (TopPair.ofSubsetMap
      (B := CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)
      (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
      (ballToDiskIncl.{u} k ▷ Y) (mapsTo_ballToDiskIncl_whiskerRight k Y)) (k + q)
  have hm1 : TopPair.ofSubsetMap (𝟙 (diskTop.{u} k) ⊗ₘ 𝟙 Y)
      (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (diskTop.{u} k)) (𝟙 Y)
        fun _ hx ↦ sphereSub_subset_diskPunctSub k hx) =
      TopPair.ofSubsetMap
        (B := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' sphereSub.{u} k)
        (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
        (𝟙 (diskTop.{u} k ⊗ Y)) fun _ hx ↦ sphereSub_subset_diskPunctSub k hx :=
    TopPair.hom_ext_of_fst _
      ((TopPair.ofSubsetMap_fst _ _).trans
        ((id_tensorHom_id _ _).trans (TopPair.ofSubsetMap_fst _ _).symm))
  have hm2 : TopPair.ofSubsetMap (ballToDiskIncl.{u} k ⊗ₘ 𝟙 Y)
      (TopCat.mapsTo_tensorHom_preimage_fst (ballToDiskIncl.{u} k) (𝟙 Y)
        (mapsTo_ballToDiskIncl_punct k)) =
      TopPair.ofSubsetMap
        (B := CartesianMonoidalCategory.fst (ballTop.{u} k) Y ⁻¹' punctSub.{u} k)
        (B' := CartesianMonoidalCategory.fst (diskTop.{u} k) Y ⁻¹' diskPunctSub.{u} k)
        (ballToDiskIncl.{u} k ▷ Y) (mapsTo_ballToDiskIncl_whiskerRight k Y) :=
    TopPair.hom_ext_of_fst _
      ((TopPair.ofSubsetMap_fst _ _).trans
        ((tensorHom_id _ _).trans (TopPair.ofSubsetMap_fst _ _).symm))
  rw [hm1] at h1
  rw [hm2] at h2
  simp only [thetaDisk, thetaBall, Iso.trans_hom, whiskerRightIso_hom, asIso_hom, Category.assoc]
  rw [← hlam1, ← hlam2, ← reassoc_of% h1, ← reassoc_of% h2, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  exact congrArg ((λ_ _).inv ≫ ·) (congrArg (· ▷ _ ≫ _) hbase)

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
