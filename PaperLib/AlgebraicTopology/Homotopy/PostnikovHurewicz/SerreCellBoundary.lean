/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreLocalTriv

/-!
# Boundary Matrix Formula for the Serre Spectral Sequence First Differential

For a Hurewicz fibration `p : E ⟶ B` with lifting function `Λ` over a simply connected CW complex
`B`, this module computes the `(j, i)` matrix entry of the triple connecting homomorphism
`H_{k+1+q}(E_{k+1}, E_k; R) ⟶ H_{k+q}(E_k, E_{k-1}; R)` in the local probe coordinates of
`SerreLocalTriv`:

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.cellSummand_comp_tripleDelta_comp_probe`:
  the `(j, i)` entry equals `TauCeti.cellularIncidence univ R k i j` times canonical
  simply-connected fibre transport composed with `thetaBall`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.B.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Metric Set Topology Topology.RelCWComplex unitInterval
open scoped Simplicial

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section BoundaryProbe

variable {E B : TopCat.{u}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]

private theorem cellULiftMap_mem_skeletonLT_of_sphere (k : ℕ)
    (j : cell (univ : Set B) (k + 1)) (s : (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) :
    TauCeti.TopCat.cellULiftMap (univ : Set B) (k + 1) j s.1 ∈
      (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := by
  rw [TauCeti.TopCat.cellULiftMap_apply]
  exact cellFrontier_subset_skeletonLT (k + 1) j
    ⟨(s.1 : ULiftRn.{u} (k + 1)).down,
      mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 s.2), rfl⟩

/-- The attaching map of a `(k + 1)`-cell read on the sup-norm sphere `sphereSub (k + 1)`. -/
private def sphereAttachingMap (k : ℕ) (j : cell (univ : Set B) (k + 1)) :
    (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd ⟶
      TauCeti.skeletonObj (univ : Set B) (k + 1) :=
  TopCat.ofHom
    ⟨fun s ↦ ⟨TauCeti.TopCat.cellULiftMap (univ : Set B) (k + 1) j s.1,
        cellULiftMap_mem_skeletonLT_of_sphere k j s⟩,
      ((TauCeti.TopCat.cellULiftMap (univ : Set B) (k + 1) j).hom.continuous.comp
        continuous_subtype_val).subtype_mk (cellULiftMap_mem_skeletonLT_of_sphere k j)⟩

private theorem coe_sphereAttachingMap_apply (k : ℕ) (j : cell (univ : Set B) (k + 1))
    (s : (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) :
    (sphereAttachingMap (B := B) k j s : B) =
      map (k + 1) j (s.1 : ULiftRn.{u} (k + 1)).down :=
  TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) (k + 1) j s.1

private def cellCenterInSkel (k : ℕ) (i : cell (univ : Set B) k) :
    TauCeti.skeletonObj (univ : Set B) (k + 1) :=
  ⟨map k i 0, by
    have hm := map_zero_mem_openCell (B := B) k i
    exact_mod_cast openCell_subset_skeletonLT k i hm⟩

private abbrev openCellInSkel (k : ℕ) (i : cell (univ : Set B) k) :
    Set (TauCeti.skeletonObj (univ : Set B) (k + 1)) :=
  Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i

/-- The base skeletal incidence formula read in the open-ball pair `(ballTop k, punctSub k)`. -/
private theorem baseIncidence_ball_eq_smul (R : Type u) [CommRing R] (k : ℕ)
    (i : cell (univ : Set B) k) (j : cell (univ : Set B) (k + 1)) :
    let φ := sphereAttachingMap (B := B) k j
    let x_i := cellCenterInSkel (B := B) k i
    let U_i := openCellInSkel (B := B) k i
    let W : Set (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd := φ ⁻¹' U_i
    let K : Set (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd := φ ⁻¹' {x_i}
    let ψ : TopCat.of W ⟶ ballTop.{u} k :=
      TopCat.ofHom
        ⟨fun w ↦ openCellBallHomeo.{u} k i ⟨φ w.1, w.2⟩,
          (openCellBallHomeo.{u} k i).continuous.comp
            ((φ.hom.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ w.2)⟩
    have hψ : Set.MapsTo ψ (Subtype.val ⁻¹' Kᶜ) (punctSub.{u} k) := fun w hw h0 ↦
      hw (Subtype.ext ((openCellBallHomeo_eq_zero_iff k i ⟨φ w.1, w.2⟩).1 h0))
    have hExcW : IsIso (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ)
        (ModuleCat.of R R) k) :=
      TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of R R)
        ((TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i).preimage
          φ.hom.continuous)
        (isClosed_singleton.preimage φ.hom.continuous)
        (fun s hs ↦ by
          change (φ s : B) ∈ openCell (C := (univ : Set B)) k i
          rw [show φ s = x_i from hs]
          exact map_zero_mem_openCell k i) k
    (diskGenIso R (k + 1)).inv ≫
      (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k ≫
      (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k ≫
      inv (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ)
        (ModuleCat.of R R) k) ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k =
    TauCeti.cellularIncidence (univ : Set B) R k i j • (ballGenIso R k).inv := by
  intro φ x_i U_i W K ψ hψ hExcW
  have hx_i : (x_i : B) ∈ openCell (C := (univ : Set B)) k i := map_zero_mem_openCell k i
  have hU_i : IsOpen U_i :=
    TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i
  have hExcU : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ)
      (ModuleCat.of R R) k) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of R R)
      hU_i isClosed_singleton (fun y hy ↦ by
        change (y : B) ∈ openCell (C := (univ : Set B)) k i
        rw [show y = x_i from hy]
        exact hx_i) k
  have hExcB : IsIso (TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) k) :=
    isIso_singularHomologyMap_ballToDiskPair R k (ModuleCat.of R R) k
  let eB : TopPair.ofSubset (punctSub.{u} k) ≅
      TopPair.ofSubset (X := TopCat.of U_i) (Subtype.val ⁻¹' ({x_i}ᶜ :
        Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) :=
    TopPair.ofSubsetIso (openCellBallHomeo.{u} k i).symm fun v ↦ by
      change (v : ULiftRn.{u} k) ≠ 0 ↔ (openCellBallHomeo.{u} k i).symm v ≠ x_i
      constructor
      · intro hv hEq
        have h0 := (openCellBallHomeo_eq_zero_iff k i ((openCellBallHomeo.{u} k i).symm v)).2
          (congrArg Subtype.val hEq)
        rw [Homeomorph.apply_symm_apply] at h0
        exact hv h0
      · intro hne h0
        exact hne (Subtype.ext (by
          rw [coe_openCellBallHomeo_symm_apply, h0]
          rfl))
  have heB_fst : TopPair.Hom.fst eB.hom =
      TopCat.ofHom (X := ballTop.{u} k) (Y := TopCat.of U_i) (openCellBallHomeo.{u} k i).symm := by
    dsimp only [eB]
    exact (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom _ _)).trans
      (TopPair.ofSubsetMap_fst _ _)
  let Biso : (TopPair.ofSubset (punctSub.{u} k)).singularHomology (ModuleCat.of R R) k ≅
      (TopPair.ofSubset
        ({x_i}ᶜ : Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))).singularHomology
        (ModuleCat.of R R) k :=
    TopPair.singularHomologyMapIso (ModuleCat.of R R) eB k ≪≫
      asIso (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ)
        (ModuleCat.of R R) k)
  rw [← cancel_mono Biso.hom]
  have hRHS : (ballGenIso R k).inv ≫ Biso.hom =
      TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of R R) x_i hx_i := by
    have hχMem : ∀ x : diskTop.{u} k,
        TauCeti.TopCat.cellULiftMap (univ : Set B) k i x ∈
          (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := fun x ↦ by
      rw [TauCeti.TopCat.cellULiftMap_apply]
      have hmem : map k i (x : ULiftRn.{u} k).down ∈ closedCell (C := (univ : Set B)) k i :=
        ⟨(x : ULiftRn.{u} k).down,
          mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2), rfl⟩
      exact_mod_cast closedCell_subset_skeletonLT k i hmem
    let fχ : diskTop.{u} k ⟶ TauCeti.skeletonObj (univ : Set B) (k + 1) :=
      TopCat.ofHom
        ⟨fun x ↦ ⟨TauCeti.TopCat.cellULiftMap (univ : Set B) k i x, hχMem x⟩,
          (TauCeti.TopCat.cellULiftMap (univ : Set B) k i).hom.continuous.subtype_mk hχMem⟩
    have hMapsχ : Set.MapsTo fχ (diskPunctSub.{u} k)
        ({x_i}ᶜ : Set (TauCeti.skeletonObj (univ : Set B) (k + 1))) := fun x hx hEq ↦ by
      have hEq' : map k i (x : ULiftRn.{u} k).down = map k i 0 :=
        (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k i x).symm.trans
          (congrArg Subtype.val hEq)
      have hball : (x : ULiftRn.{u} k).down ∈ closedBall (0 : Fin k → ℝ) 1 :=
        mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2)
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hball) with hlt | heq1
      · have hv : (⟨(x : ULiftRn.{u} k).down, mem_ball_zero_iff.2 hlt⟩ :
            ball (0 : Fin k → ℝ) 1) = ⟨0, mem_ball_self one_pos⟩ :=
          (TauCeti.openCellHomeomorph k i).injective
            (Subtype.ext (by
              rw [TauCeti.openCellHomeomorph_apply, TauCeti.openCellHomeomorph_apply]
              exact hEq'))
        exact hx (ULift.ext (congrArg Subtype.val hv))
      · have hbd := cellFrontier_subset_skeletonLT (C := (univ : Set B)) k i
          ⟨(x : ULiftRn.{u} k).down, mem_sphere_zero_iff_norm.2 heq1, rfl⟩
        rw [hEq'] at hbd
        exact TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i hbd
    let χ : TopPair.ofSubset (diskPunctSub.{u} k) ⟶
        TopPair.ofSubset ({x_i}ᶜ : Set (TauCeti.skeletonObj (univ : Set B) (k + 1))) :=
      TopPair.ofSubsetMap fχ hMapsχ
    have hχ_fst : TopPair.Hom.fst χ = fχ := TopPair.ofSubsetMap_fst fχ hMapsχ
    have hball_χ : ballToDiskPair.{u} k ≫ χ =
        eB.hom ≫
          TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ := by
      refine TopPair.hom_ext_of_fst _ ?_
      have hL : TopPair.Hom.fst (ballToDiskPair.{u} k ≫ χ) = ballToDiskIncl.{u} k ≫ fχ := by
        rw [TopPair.Hom.fst_comp]
        exact congrArg₂ CategoryStruct.comp (ballToDiskPair_fst k) hχ_fst
      have hR : TopPair.Hom.fst
          (eB.hom ≫ TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i
            {x_i}ᶜ) =
          TopCat.ofHom (X := ballTop.{u} k) (Y := TopCat.of U_i) (openCellBallHomeo.{u} k i).symm ≫
            TopCat.ofHom (ContinuousMap.subtypeVal U_i) := by
        rw [TopPair.Hom.fst_comp]
        have hexc : TopPair.Hom.fst
            (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ) =
            TopCat.ofHom (ContinuousMap.subtypeVal U_i) :=
          ConcreteCategory.hom_ext _ _ fun y ↦ TopPair.excisionMap_fst_apply _ _ y
        exact congrArg₂ CategoryStruct.comp heB_fst hexc
      refine (hL.trans ?_).trans hR.symm
      refine ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext ?_
      change TauCeti.TopCat.cellULiftMap (univ : Set B) k i (ballToDiskIncl.{u} k v) =
        ((openCellBallHomeo.{u} k i).symm v : B)
      rw [TauCeti.TopCat.cellULiftMap_apply, coe_ballToDiskIncl_apply,
        coe_openCellBallHomeo_symm_apply]
    have hdisk_χ : (diskBoundaryPairIsoDisk.{u} k).hom ≫ sphereToPunctPair.{u} k ≫ χ =
        TauCeti.characteristicCellPairMap (univ : Set B) i ≫
          TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i) := by
      refine TopPair.hom_ext_of_fst _ ?_
      have hL : TopPair.Hom.fst
          ((diskBoundaryPairIsoDisk.{u} k).hom ≫ sphereToPunctPair.{u} k ≫ χ) =
          (TopCat.isoOfHomeo (euclidToDiskHomeo.{u} k)).hom ≫ fχ := by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        have hmid : TopPair.Hom.fst (sphereToPunctPair.{u} k) ≫ TopPair.Hom.fst χ = fχ :=
          (congrArg₂ CategoryStruct.comp (sphereToPunctPair_fst k) hχ_fst).trans
            (Category.id_comp fχ)
        exact congrArg₂ CategoryStruct.comp (diskBoundaryPairIsoDisk_hom_fst k) hmid
      have hR : TopPair.Hom.fst
          (TauCeti.characteristicCellPairMap (univ : Set B) i ≫
            TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
              (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i)) =
          TopPair.Hom.fst (TauCeti.characteristicCellPairMap (univ : Set B) i) := by
        rw [TopPair.Hom.fst_comp, TauCeti.skeletonPairToComplSingleton_fst]
        exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      refine (hL.trans ?_).trans hR.symm
      refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      rw [TauCeti.coe_characteristicCellPairMap_fst_apply]
      change TauCeti.TopCat.cellULiftMap (univ : Set B) k i (euclidToDiskHomeo.{u} k z) = _
      rw [TauCeti.TopCat.cellULiftMap_apply, coe_euclidToDiskHomeo_apply]
      exact congrArg (map k i) (TauCeti.coe_diskHomeomorphClosedBall_apply z)
    have hBiso : (diskToBallBaseIso R k k).hom ≫ Biso.hom =
        TopPair.singularHomologyMap (sphereToPunctPair.{u} k ≫ χ) (ModuleCat.of R R) k := by
      rw [diskToBallBaseIso_hom]
      change (TopPair.singularHomologyMap (sphereToPunctPair.{u} k) (ModuleCat.of R R) k ≫
          inv (TopPair.singularHomologyMap (ballToDiskPair.{u} k) (ModuleCat.of R R) k)) ≫
        (TopPair.singularHomologyMap eB.hom (ModuleCat.of R R) k ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ)
            (ModuleCat.of R R) k) = _
      rw [← TopPair.singularHomologyMap_comp, ← hball_χ, TopPair.singularHomologyMap_comp,
        Category.assoc, IsIso.inv_hom_id_assoc, ← TopPair.singularHomologyMap_comp]
    rw [ballGenIso_inv, Category.assoc, hBiso, diskGenIso_inv, Category.assoc,
      ← TopPair.singularHomologyMap_comp, hdisk_χ, TauCeti.cellLocalClass_def]
  have hψB : TopPair.ofSubsetMap ψ hψ ≫ eB.hom ≫
      TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ =
      TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ ≫
        TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hs ↦ hs) := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hexcU : TopPair.Hom.fst
        (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ) =
        TopCat.ofHom (ContinuousMap.subtypeVal U_i) :=
      ConcreteCategory.hom_ext _ _ fun y ↦ TopPair.excisionMap_fst_apply _ _ y
    have hexcW : TopPair.Hom.fst
        (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ) =
        TopCat.ofHom (ContinuousMap.subtypeVal W) :=
      ConcreteCategory.hom_ext _ _ fun w ↦ TopPair.excisionMap_fst_apply _ _ w
    have hL : TopPair.Hom.fst
        (TopPair.ofSubsetMap ψ hψ ≫ eB.hom ≫
          TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ) =
        ψ ≫ TopCat.ofHom (X := ballTop.{u} k) (Y := TopCat.of U_i)
            (openCellBallHomeo.{u} k i).symm ≫
          TopCat.ofHom (ContinuousMap.subtypeVal U_i) := by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      exact congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst ψ hψ)
        (congrArg₂ CategoryStruct.comp heB_fst hexcU)
    have hR : TopPair.Hom.fst
        (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ ≫
          TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hs ↦ hs)) =
        TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ φ := by
      rw [TopPair.Hom.fst_comp]
      exact congrArg₂ CategoryStruct.comp hexcW (TopPair.ofSubsetMap_fst _ _)
    refine (hL.trans ?_).trans hR.symm
    refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    change ((openCellBallHomeo.{u} k i).symm (openCellBallHomeo.{u} k i ⟨φ w.1, w.2⟩)).1 = φ w.1
    rw [Homeomorph.symm_apply_apply]
  have hatt : TopPair.Hom.snd (diskBoundaryPairIsoDisk.{u} (k + 1)).hom ≫ φ =
      TauCeti.cellAttachingMap j := by
    refine ConcreteCategory.hom_ext _ _ fun (s : TopCat.diskBoundary.{u} (k + 1)) ↦ Subtype.ext ?_
    change (φ (TopPair.Hom.snd (diskBoundaryPairIsoDisk.{u} (k + 1)).hom s) : B) =
      (TauCeti.cellAttachingMap j s : B)
    rw [TauCeti.coe_cellAttachingMap_apply, coe_sphereAttachingMap_apply,
      coe_diskBoundaryPairIsoDisk_hom_snd_apply, coe_euclidToDiskHomeo_apply,
      TauCeti.coe_diskHomeomorphClosedBall_apply]
  have hLHS :
      (diskGenIso R (k + 1)).inv ≫
        (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k ≫
        (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ)
          (ModuleCat.of R R) k) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k ≫
        Biso.hom =
      TauCeti.cellularIncidence (univ : Set B) R k i j •
        TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of R R) x_i hx_i := by
    have hB : TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k ≫
          Biso.hom =
        TopPair.singularHomologyMap
          (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ)
          (ModuleCat.of R R) k ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ
            (fun _ hs ↦ hs))
          (ModuleCat.of R R) k := by
      change TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k ≫
          (TopPair.singularHomologyMap eB.hom (ModuleCat.of R R) k ≫
            TopPair.singularHomologyMap
              (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ)
              (ModuleCat.of R R) k) = _
      rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hψB,
        TopPair.singularHomologyMap_comp]
    rw [hB, IsIso.inv_hom_id_assoc]
    have hπnat := TopPair.singularHomologyπ_naturality (R := ModuleCat.of R R)
      (TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hs ↦ hs)) k
    have hφfst : TopPair.Hom.fst
        (TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hs ↦ hs)) = φ :=
      TopPair.ofSubsetMap_fst _ _
    have hπnat' : SSet.homologyMap (TopCat.toSSet.map φ) (ModuleCat.of R R) k ≫
          (TopPair.ofSubset ({x_i}ᶜ :
              Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))).singularHomologyπ
            (ModuleCat.of R R) k =
        (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k ≫
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hs ↦ hs))
            (ModuleCat.of R R) k :=
      (congrArg (fun f ↦ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) k ≫ _)
        hφfst.symm).trans hπnat
    have hδnat := TopPair.singularHomologyδ_naturality (ModuleCat.of R R)
      (diskBoundaryPairIsoDisk.{u} (k + 1)).hom (k + 1) k
    have hgen : (diskGenIso R (k + 1)).inv ≫
          (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ
            (ModuleCat.of R R) (k + 1) k ≫
          SSet.homologyMap (TopCat.toSSet.map φ) (ModuleCat.of R R) k =
        (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) k).inv ≫
          (TauCeti.reducedSingularHomologyι (ModuleCat.of R R) k).app
            (TopCat.diskBoundary.{u} (k + 1)) ≫
          SSet.homologyMap (TopCat.toSSet.map (TauCeti.cellAttachingMap j))
            (ModuleCat.of R R) k := by
      have h1 : TopPair.singularHomologyMap (diskBoundaryPairIsoDisk.{u} (k + 1)).hom
            (ModuleCat.of R R) (k + 1) ≫
            (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ
              (ModuleCat.of R R) (k + 1) k ≫
            SSet.homologyMap (TopCat.toSSet.map φ) (ModuleCat.of R R) k =
          (TauCeti.diskBoundaryPair.{u} (k + 1)).singularHomologyδ (ModuleCat.of R R) (k + 1) k ≫
            SSet.homologyMap (TopCat.toSSet.map (TauCeti.cellAttachingMap j))
              (ModuleCat.of R R) k := by
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (hδnat.symm =≫ _).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine congrArg (_ ≫ ·) ?_
        have hcomp :
            SSet.homologyMap (TopCat.toSSet.map
              (TopPair.Hom.snd (diskBoundaryPairIsoDisk.{u} (k + 1)).hom ≫ φ))
              (ModuleCat.of R R) k =
            SSet.homologyMap (TopCat.toSSet.map
              (TopPair.Hom.snd (diskBoundaryPairIsoDisk.{u} (k + 1)).hom)) (ModuleCat.of R R) k ≫
              SSet.homologyMap (TopCat.toSSet.map φ) (ModuleCat.of R R) k := by
          rw [Functor.map_comp, SSet.homologyMap_comp]
        exact hcomp.symm.trans
          (congrArg (fun f ↦ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) k) hatt)
      refine (diskGenIso_inv R (k + 1) =≫ _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) h1).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (TauCeti.singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ
        (ModuleCat.of R R) k =≫ _).trans ?_
      exact Category.assoc _ _ _
    have hmid :
        (diskGenIso R (k + 1)).inv ≫
          (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ
            (ModuleCat.of R R) (k + 1) k ≫
          (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k ≫
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hs ↦ hs))
            (ModuleCat.of R R) k =
        ((diskGenIso R (k + 1)).inv ≫
          (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ
            (ModuleCat.of R R) (k + 1) k ≫
          SSet.homologyMap (TopCat.toSSet.map φ) (ModuleCat.of R R) k) ≫
          (TopPair.ofSubset ({x_i}ᶜ :
              Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))).singularHomologyπ
            (ModuleCat.of R R) k := by
      refine (congrArg ((diskGenIso R (k + 1)).inv ≫
          (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ
            (ModuleCat.of R R) (k + 1) k ≫
          ·) hπnat'.symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm)
    rw [hmid, hgen]
    refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
    rw [show r = r • (1 : R) by simp]
    simp only [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
    congr 1
    exact TauCeti.singularHomologyπ_cellAttachingMap_eq_cellularIncidence_smul
      (univ : Set B) R x_i hx_i j
  have hLassoc :
      (diskGenIso R (k + 1)).inv ≫
        (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k ≫
        ((TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ)
            (ModuleCat.of R R) k) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k) ≫
        Biso.hom =
      (diskGenIso R (k + 1)).inv ≫
        (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k ≫
        (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) W Kᶜ)
          (ModuleCat.of R R) k) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k ≫
        Biso.hom :=
    congrArg ((diskGenIso R (k + 1)).inv ≫
        (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k ≫
        ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  exact hLassoc.trans (hLHS.trans (by rw [Linear.smul_comp, hRHS]))

/-- The triple of consecutive preimage skeleta `(E_{k+1}, E_k, E_{k-1})`. -/
abbrev preimageSkeletonTriple (p : E ⟶ B) (k : ℕ) : TauCeti.TopTriple.{u} :=
  TauCeti.TopTriple.ofInclusions
    (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k))
    (preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) (k + 1)))

variable [SimplyConnectedSpace B] (Λ : TauCeti.LiftingFunction p.hom) (R : Type u) [CommRing R]

private theorem assoc_4_2_1_3 {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄)
    (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇)
    (h : X₇ ⟶ X₈) (i : X₈ ⟶ X₉) (j : X₉ ⟶ X₁₀) :
    ((a ≫ b ≫ c ≫ d) ≫ e ≫ f) ≫ g ≫ (h ≫ i ≫ j) =
      a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g ≫ h ≫ i ≫ j := by
  simp only [Category.assoc]

private theorem postcomp_assoc_4_3 {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ X₅ : C}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄}
    {u : X₀ ⟶ Y₁} {v : Y₁ ⟶ Y₂} {w : Y₂ ⟶ X₄}
    (h : a ≫ b ≫ c ≫ d = u ≫ v ≫ w) (z : X₄ ⟶ X₅) :
    a ≫ b ≫ c ≫ d ≫ z = u ≫ v ≫ w ≫ z :=
  calc a ≫ b ≫ c ≫ d ≫ z
      = (a ≫ b ≫ c ≫ d) ≫ z := by simp only [Category.assoc]
    _ = (u ≫ v ≫ w) ≫ z := congrArg (· ≫ z) h
    _ = u ≫ v ≫ w ≫ z := by simp only [Category.assoc]

private theorem assoc_whisker_tail {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ X₄ : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (ab : X₀ ⟶ X₂)
    (h : a ≫ b = ab) :
    a ≫ ((b ≫ c) ≫ d) = ab ≫ c ≫ d := by
  calc a ≫ ((b ≫ c) ≫ d)
      = (a ≫ b) ≫ c ≫ d := by simp only [Category.assoc]
    _ = ab ≫ c ≫ d := congrArg (· ≫ c ≫ d) h

omit [SimplyConnectedSpace B] in
private theorem cellBoundaryMap_apply_val (k : ℕ) (j : cell (univ : Set B) (k + 1))
    (s : (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd) (e : p.fiber (map (k + 1) j 0)) :
    (((TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) (p.fiber (map (k + 1) j 0))
        (sphereSub.{u} (k + 1))).hom ≫
      TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
        TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)) (s, e)).1 =
      (Λ.transport (cellRadialPath (k + 1) j s.1) e).1 := by
  have hw := TopPair.Hom.w_apply
    (cellTriv Λ (k + 1) j ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
    ((TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) (p.fiber (map (k + 1) j 0))
      (sphereSub.{u} (k + 1))).hom (s, e))
  have hcoe1 : (((TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) (p.fiber (map (k + 1) j 0))
        (sphereSub.{u} (k + 1))).hom ≫
      TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
        TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)) (s, e)).1 =
      (TopPair.Hom.fst (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
        (TopPair.Hom.fst (cellTriv Λ (k + 1) j) (s.1, e))).1 := by
    have hw' := congrArg Subtype.val hw
    have hpm : TopPair.map
          ((TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) (p.fiber (map (k + 1) j 0))
            (sphereSub.{u} (k + 1))).hom (s, e)) = (s.1, e) :=
      ConcreteCategory.congr_hom
        (TopCat.prodPreimageFstIso_hom_comp_map (diskTop.{u} (k + 1)) (p.fiber (map (k + 1) j 0))
          (sphereSub.{u} (k + 1))) (s, e)
    refine hw'.trans ?_
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, hpm]
  refine hcoe1.trans ?_
  have hcoe2 := TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply
    (p := p) (C := (univ : Set B)) (k + 1) j (TopPair.Hom.fst (cellTriv Λ (k + 1) j) (s.1, e))
  exact hcoe2.trans (cellTriv_fst_apply_snd Λ (k + 1) j s.1 e)

private theorem cellBoundary_local_cross_eq (k q : ℕ) (j : cell (univ : Set B) (k + 1))
    (i : cell (univ : Set B) k) :
    let F_j := p.fiber (map (k + 1) j 0)
    let F_i := p.fiber (map k i 0)
    let Tji := (scFiberTransIso Λ R (map (k + 1) j 0) (map k i 0) q).hom
    let S := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd
    let φ := sphereAttachingMap (B := B) k j
    let x_i := cellCenterInSkel (B := B) k i
    let U_i := openCellInSkel (B := B) k i
    let W : Set S := φ ⁻¹' U_i
    let K : Set S := φ ⁻¹' {x_i}
    let g_j : S ⊗ F_j ⟶ skelPreimageObj p k :=
      (TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) F_j (sphereSub.{u} (k + 1))).hom ≫
        TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
          TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
    ∀ (hMaps_gjPair : Set.MapsTo g_j
        (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ) (fiberPreimageSet p k i)ᶜ)
      (ψ : TopCat.of W ⟶ ballTop.{u} k)
      (_ : ∀ w : TopCat.of W, ψ w = openCellBallHomeo.{u} k i ⟨φ w.1, w.2⟩)
      (hψ : Set.MapsTo ψ (Subtype.val ⁻¹' Kᶜ) (punctSub.{u} k))
      [IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
        (ModuleCat.of R R) k)]
      [IsIso (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
        (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q))],
      TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
          (k + q) rfl ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g_j hMaps_gjPair)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) =
      ((inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
          (ModuleCat.of R R) k) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k) ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{u} k) F_i (punctSub.{u} k)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl := by
  intro F_j F_i Tji S φ x_i U_i W K g_j hMaps_gjPair ψ hψ_def hψ _ _
  have hg_j_val : ∀ (s : S) (e : F_j),
      (g_j (s, e)).1 = (Λ.transport (cellRadialPath (k + 1) j s.1) e).1 :=
    cellBoundaryMap_apply_val Λ k j
  have hpg_j : ∀ (s : S) (e : F_j), p (g_j (s, e)).1 = (φ s : B) := fun s e ↦ by
    rw [hg_j_val, Λ.transport_apply_coe, Λ.apply_lift, Path.coe_toContinuousMap,
      (cellRadialPath (k + 1) j s.1).target, coe_sphereAttachingMap_apply]
  let g_jPair : TopPair.ofSubset (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ) ⟶
      TopPair.ofSubset (fiberPreimageSet p k i)ᶜ :=
    TopPair.ofSubsetMap g_j hMaps_gjPair
  have hOpen_gjW : ∀ z : (TopCat.of W ⊗ F_j : TopCat.{u}),
      g_j (z.1.1, z.2) ∈ openCellPreimageSet p k i := fun z ↦ by
    change p (g_j (z.1.1, z.2)).1 ∈ openCell (C := (univ : Set B)) k i
    rw [hpg_j]
    exact z.1.2
  let f_jW : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) :=
    TopCat.ofHom
      ⟨fun z ↦ ⟨g_j (z.1.1, z.2), hOpen_gjW z⟩,
        (g_j.hom.continuous.comp (continuous_subtype_val.prodMap continuous_id)).subtype_mk
          hOpen_gjW⟩
  have hMaps_gjW : Set.MapsTo f_jW
      (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹' (Subtype.val ⁻¹' Kᶜ))
      (Subtype.val ⁻¹' (fiberPreimageSet p k i)ᶜ) := fun z hz h0 ↦
    hz (Subtype.ext ((hpg_j z.1.1 z.2).symm.trans h0))
  let g_jW : TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹'
        (Subtype.val ⁻¹' Kᶜ)) ⟶
      TopPair.ofSubset (X := TopCat.of (openCellPreimageSet p k i))
        (Subtype.val ⁻¹' (fiberPreimageSet p k i)ᶜ) :=
    TopPair.ofSubsetMap f_jW hMaps_gjW
  have hg_jW_eq : TopPair.Hom.fst g_jW = f_jW := TopPair.ofSubsetMap_fst f_jW hMaps_gjW
  let τ : TopCat.of W ⊗ F_j ⟶ F_i :=
    TopPair.Hom.fst (g_jW ≫ openCellTriv Λ k i) ≫ CartesianMonoidalCategory.snd (ballTop.{u} k) F_i
  let hMapsSkewW : Set.MapsTo
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ) τ)
      (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹' (Subtype.val ⁻¹' Kᶜ))
      (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k) :=
    fun _ hz ↦ hψ hz
  have hcompW : g_jW ≫ openCellTriv Λ k i =
      TopPair.ofSubsetMap
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ) τ)
        hMapsSkewW := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hR := TopPair.ofSubsetMap_fst
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ) τ)
      hMapsSkewW
    refine (?_ : TopPair.Hom.fst (g_jW ≫ openCellTriv Λ k i) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ)
        τ).trans hR.symm
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply Prod.ext
    · rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      have hgw : TopPair.Hom.fst g_jW z = f_jW z :=
        congrArg (fun η : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) ↦ η z) hg_jW_eq
      rw [hgw, (openCellTriv_fst_apply Λ k i (f_jW z)).1]
      exact (congrArg (openCellBallHomeo.{u} k i)
        (Subtype.ext (Subtype.ext (hpg_j z.1.1 z.2)))).trans (hψ_def z.1).symm
    · rfl
  have hT : ∀ w : TopCat.of W,
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (CartesianMonoidalCategory.lift
          (TopCat.ofHom (ContinuousMap.const F_j w)) (𝟙 F_j) ≫ τ) = Tji := by
    intro w
    let γ₁ := cellRadialPath (k + 1) j w.1.1
    let γ₂ := openCellRadialBackPath k i (ψ w)
    have hEqEnd : map k i (ψ w : ULiftRn.{u} k).down =
        map (k + 1) j (w.1.1 : ULiftRn.{u} (k + 1)).down := by
      have hsymm := coe_openCellBallHomeo_symm_apply k i (ψ w)
      rw [← hsymm, hψ_def w]
      change ((openCellBallHomeo.{u} k i).symm (openCellBallHomeo.{u} k i ⟨φ w.1, w.2⟩) : B) = _
      rw [Homeomorph.symm_apply_apply, coe_sphereAttachingMap_apply]
    let γ₂' : Path (map (k + 1) j (w.1.1 : ULiftRn.{u} (k + 1)).down) (map k i 0) :=
      γ₂.cast hEqEnd.symm rfl
    have hslice : CartesianMonoidalCategory.lift
        (TopCat.ofHom (ContinuousMap.const F_j w)) (𝟙 F_j) ≫ τ =
        TauCeti.fiberTransport Λ γ₁ ≫ TauCeti.fiberTransport Λ γ₂' := by
      ext e
      have hgw : TopPair.Hom.fst g_jW (w, e) = f_jW (w, e) :=
        congrArg (fun η : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) ↦ η (w, e))
          hg_jW_eq
      have htr := (openCellTriv_fst_apply Λ k i (f_jW (w, e))).2
      have hvEq : openCellBallHomeo.{u} k i
          ⟨⟨p (f_jW (w, e)).1.1, (f_jW (w, e)).1.2⟩, (f_jW (w, e)).2⟩ = ψ w :=
        (congrArg (openCellBallHomeo.{u} k i) (Subtype.ext (Subtype.ext (hpg_j w.1 e)))).trans
          (hψ_def w).symm
      have hfT : ∀ {b₀ b₁ : B} (γ : Path b₀ b₁) (x : p.fiber b₀),
          TauCeti.fiberTransport Λ γ x = Λ.transport γ x := fun γ x ↦
        congrArg (fun η : C(_, _) ↦ η x) (TauCeti.fiberTransport_hom Λ γ)
      change ((TopPair.Hom.fst (openCellTriv Λ k i) (TopPair.Hom.fst g_jW (w, e))).2 : E) = _
      rw [hgw, htr, ConcreteCategory.comp_apply, hfT, hfT, Λ.transport_apply_coe]
      exact congrFun (congrArg DFunLike.coe
        (Λ.lift_congr (hg_j_val w.1 e) (by
          rw [hvEq]
          rfl) _ _)) 1
    rw [hslice, Functor.map_comp,
      singularHomologyMap_fiberTransport_eq_scFiberTransIso Λ R,
      singularHomologyMap_fiberTransport_eq_scFiberTransIso Λ R,
      scFiberTransIso_trans]
  have hskew := singularHomologyCrossRel_comp_skewMap_ball (R := R) (V := ULiftRn.{u} k)
    one_pos ψ hψ τ q Tji hT
  have hfr : Module.finrank ℝ (ULiftRn.{u} k) = k := finrank_uliftRn k
  have hskew' :
      TopCat.singularHomologyCrossRel (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫
        TopPair.singularHomologyMap (g_jW ≫ openCellTriv Λ k i)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{u} k) F_i (punctSub.{u} k)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl := by
    rw [hcompW]
    revert hskew
    rw [hfr]
    exact id
  have hexcW : TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ) =
      TopCat.ofHom (ContinuousMap.subtypeVal W) :=
    ConcreteCategory.hom_ext _ _ fun w ↦ TopPair.excisionMap_fst_apply _ _ w
  have hMapsExcW : Set.MapsTo (TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ))
      (Subtype.val ⁻¹' Kᶜ) Kᶜ := fun w hw ↦ by
    rw [TopPair.excisionMap_fst_apply]
    exact hw
  have hMapsExcWF : Set.MapsTo (TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ) ▷ F_j)
      (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹' (Subtype.val ⁻¹' Kᶜ))
      (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ) := fun z hz ↦ by
    change TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ) z.1 ∈ Kᶜ
    rw [TopPair.excisionMap_fst_apply]
    exact hz
  let excWF_pair :
      TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹' (Subtype.val ⁻¹' Kᶜ)) ⟶
        TopPair.ofSubset (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ) :=
    TopPair.ofSubsetMap (TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ) ▷ F_j) hMapsExcWF
  have hfacW_exc : excWF_pair ≫ g_jPair =
      g_jW ≫ TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hexcE : TopPair.Hom.fst (TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ) =
        TopCat.ofHom (ContinuousMap.subtypeVal (openCellPreimageSet p k i)) :=
      ConcreteCategory.hom_ext _ _ fun x ↦ TopPair.excisionMap_fst_apply _ _ x
    have hL : TopPair.Hom.fst (excWF_pair ≫ g_jPair) =
        (TopCat.ofHom (ContinuousMap.subtypeVal W) ▷ F_j) ≫ g_j := by
      rw [TopPair.Hom.fst_comp]
      exact (congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst _ _)
        (TopPair.ofSubsetMap_fst _ _)).trans (congrArg (fun η ↦ (η ▷ F_j) ≫ g_j) hexcW)
    have hR : TopPair.Hom.fst
        (g_jW ≫ TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ) =
        f_jW ≫ TopCat.ofHom (ContinuousMap.subtypeVal (openCellPreimageSet p k i)) := by
      rw [TopPair.Hom.fst_comp]
      exact congrArg₂ CategoryStruct.comp hg_jW_eq hexcE
    refine (hL.trans ?_).trans hR.symm
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hcrExc := TopCat.singularHomologyCrossRel_naturality (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ)
    (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl
    (TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ)) hMapsExcW (𝟙 F_j)
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at hcrExc
  have hcrExcInv :
      (inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
          (ModuleCat.of R R) k) ▷ _) ≫
        TopCat.singularHomologyCrossRel (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫
        TopPair.singularHomologyMap (g_jW ≫ openCellTriv Λ k i)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) =
      TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
          (k + q) rfl ≫
        TopPair.singularHomologyMap g_jPair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) := by
    rw [← cancel_epi (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
        (ModuleCat.of R R) k ▷ _)]
    rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
    have hmW : TopPair.ofSubsetMap (TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ) ⊗ₘ 𝟙 F_j)
        (TopCat.mapsTo_tensorHom_preimage_fst _ (𝟙 F_j) hMapsExcW) = excWF_pair :=
      TopPair.hom_ext_of_fst _
        ((TopPair.ofSubsetMap_fst _ _).trans
          ((tensorHom_id _ _).trans (TopPair.ofSubsetMap_fst _ _).symm))
    have hWexc_eq : TopPair.ofSubsetMap
        (B := Subtype.val ⁻¹' Kᶜ) (B' := Kᶜ)
        (TopPair.Hom.fst (TopPair.excisionMap (X := S) W Kᶜ)) hMapsExcW =
        TopPair.excisionMap (X := S) W Kᶜ :=
      TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _)
    have hcrExc' :
        (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
            (ModuleCat.of R R) k ▷ _) ≫
          TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
            (k + q) rfl =
        TopCat.singularHomologyCrossRel (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ)
            (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫
          TopPair.singularHomologyMap excWF_pair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) :=
      (congrArg (fun φ ↦ (TopPair.singularHomologyMap φ (ModuleCat.of R R) k ▷ _) ≫ _)
        hWexc_eq.symm).trans
        (hcrExc.trans
          (congrArg (fun φ ↦ _ ≫ TopPair.singularHomologyMap φ (ModuleCat.of R R ⊗ ModuleCat.of R R)
            (k + q)) hmW))
    rw [reassoc_of% hcrExc', ← TopPair.singularHomologyMap_comp_assoc, hfacW_exc,
      TopPair.singularHomologyMap_comp_assoc, IsIso.hom_inv_id_assoc,
      ← TopPair.singularHomologyMap_comp]
  rw [← hcrExcInv, hskew', whiskerRight_comp_tensorHom_assoc]

/-- **Boundary formula in local probe coordinates.** The triple connecting map
`H_{k+1+q}(E_{k+1}, E_k; R) ⟶ H_{k+q}(E_k, E_{k-1}; R)` sends the `(k + 1)`-cell summand `j`,
read under the `k`-cell probe `probe i`, to `cellularIncidence k i j` times simply-connected
fibre transport composed with `thetaBall i`. -/
theorem cellSummand_comp_tripleDelta_comp_probe (k q : ℕ) (j : cell (univ : Set B) (k + 1))
    (i : cell (univ : Set B) k) :
    cellSummand Λ R (k + 1) q j ≫
        (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        probe Λ R k q i =
      (TauCeti.cellularIncidence (univ : Set B) R k i j •
          (scFiberTransIso Λ R (map (k + 1) j 0) (map k i 0) q).hom) ≫
        (thetaBall R k q (p.fiber (map k i 0))).hom := by
  let F_j := p.fiber (map (k + 1) j 0)
  let F_i := p.fiber (map k i 0)
  let Tji := (scFiberTransIso Λ R (map (k + 1) j 0) (map k i 0) q).hom
  let S := (TopPair.ofSubset (sphereSub.{u} (k + 1))).snd
  let φ := sphereAttachingMap (B := B) k j
  let x_i := cellCenterInSkel (B := B) k i
  let U_i := openCellInSkel (B := B) k i
  let W : Set S := φ ⁻¹' U_i
  let K : Set S := φ ⁻¹' {x_i}
  have hW : IsOpen W :=
    (TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i).preimage
      φ.hom.continuous
  have hK : IsClosed K := isClosed_singleton.preimage φ.hom.continuous
  have hKW : K ⊆ W := fun s hs ↦ by
    change (φ s : B) ∈ openCell (C := (univ : Set B)) k i
    rw [show φ s = x_i from hs]
    exact map_zero_mem_openCell k i
  have hExcW : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := S) W Kᶜ) (ModuleCat.of R R) k) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of R R)
      hW hK hKW k
  have hExcE : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
      (ModuleCat.of R R) (k + q)) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of R R)
      (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
      (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  have hExcE2 : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
      (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset _
      (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
      (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  let g_j : S ⊗ F_j ⟶ skelPreimageObj p k :=
    (TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) F_j (sphereSub.{u} (k + 1))).hom ≫
      TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
        TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
  have hg_j_val : ∀ (s : S) (e : F_j),
      (g_j (s, e)).1 = (Λ.transport (cellRadialPath (k + 1) j s.1) e).1 :=
    cellBoundaryMap_apply_val Λ k j
  have hpg_j : ∀ (s : S) (e : F_j), p (g_j (s, e)).1 = (φ s : B) := fun s e ↦ by
    rw [hg_j_val, Λ.transport_apply_coe, Λ.apply_lift, Path.coe_toContinuousMap,
      (cellRadialPath (k + 1) j s.1).target, coe_sphereAttachingMap_apply]
  have hMaps_gjPair : Set.MapsTo g_j
      (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ) (fiberPreimageSet p k i)ᶜ := fun z hz h0 ↦
    hz (Subtype.ext ((hpg_j z.1 z.2).symm.trans h0))
  let g_jPair : TopPair.ofSubset (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ) ⟶
      TopPair.ofSubset (fiberPreimageSet p k i)ᶜ :=
    TopPair.ofSubsetMap g_j hMaps_gjPair
  let ψ : TopCat.of W ⟶ ballTop.{u} k :=
    TopCat.ofHom
      ⟨fun w ↦ openCellBallHomeo.{u} k i ⟨φ w.1, w.2⟩,
        (openCellBallHomeo.{u} k i).continuous.comp
          ((φ.hom.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ w.2)⟩
  have hψ : Set.MapsTo ψ (Subtype.val ⁻¹' Kᶜ) (punctSub.{u} k) := fun w hw h0 ↦
    hw (Subtype.ext ((openCellBallHomeo_eq_zero_iff k i ⟨φ w.1, w.2⟩).1 h0))
  have hlocal := cellBoundary_local_cross_eq Λ R k q j i hMaps_gjPair ψ (fun _ ↦ rfl) hψ
  have htriple :
      (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i) (ModuleCat.of R R) (k + q) =
      (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) (k + 1)).singularHomologyδ
          (ModuleCat.of R R) (k + 1 + q) (k + q) (by omega) ≫
        (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ).singularHomologyπ
          (ModuleCat.of R R) (k + q) := by
    refine (TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ _ _ _ (by omega) =≫
        _).trans ((Category.assoc _ _ _).trans ?_)
    have hπ := TopPair.singularHomologyπ_naturality (R := ModuleCat.of R R)
      (skelPairToComplFiber (p := p) k i) (k + q)
    have hid2 : SSet.homologyMap (TopCat.toSSet.map
        (TopPair.Hom.fst (skelPairToComplFiber (p := p) k i))) (ModuleCat.of R R) (k + q) =
        𝟙 _ := by
      have h1 :
          TopCat.toSSet.map (TopPair.Hom.fst (skelPairToComplFiber (p := p) k i)) = 𝟙 _ :=
        (congrArg TopCat.toSSet.map (skelPairToComplFiber_fst k i)).trans
          (CategoryTheory.Functor.map_id TopCat.toSSet _)
      exact (congrArg (fun η ↦ SSet.homologyMap η (ModuleCat.of R R) (k + q)) h1).trans
        (SSet.homologyMap_id _ _ _)
    have hπ' : (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ).singularHomologyπ
          (ModuleCat.of R R) (k + q) =
        (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).singularHomologyπ
          (ModuleCat.of R R) (k + q) ≫
          TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i)
            (ModuleCat.of R R) (k + q) :=
      ((Category.id_comp _).symm.trans (hid2.symm =≫ _)).trans hπ
    exact congrArg (_ ≫ ·) hπ'.symm
  have hδpair := TopPair.singularHomologyδ_naturality (ModuleCat.of R R)
    (cellTriv Λ (k + 1) j ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
    (k + 1 + q) (k + q) (by omega)
  have hδcross := singularHomologyCrossRel_comp_delta R (diskTop.{u} (k + 1)) F_j
    (sphereSub.{u} (k + 1)) (ModuleCat.of R R) rfl q (k + 1 + q) (k + q) rfl rfl
  have hπcross := TopCat.singularHomologyCross_comp_singularHomologyπ S F_j Kᶜ
    (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl
  have hπg :
      SSet.homologyMap (TopCat.toSSet.map g_j) (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ).singularHomologyπ
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) =
      (TopPair.ofSubset (CartesianMonoidalCategory.fst S F_j ⁻¹' Kᶜ)).singularHomologyπ
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        TopPair.singularHomologyMap g_jPair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) := by
    have h := TopPair.singularHomologyπ_naturality (R := ModuleCat.of R R ⊗ ModuleCat.of R R)
      g_jPair (k + q)
    have hg : TopPair.Hom.fst g_jPair = g_j := TopPair.ofSubsetMap_fst g_j hMaps_gjPair
    exact (congrArg (fun f ↦
        SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫ _)
      hg.symm).trans h
  have hlamExc :
      inv (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
        (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
        (coeffLamPair R _ (k + q)).hom =
      (coeffLamPair R _ (k + q)).hom ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R) (k + q)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (coeffLamPair_hom_naturality R _ (k + q)).symm
  have hstep1 :
      cellSummand Λ R (k + 1) q j ≫
        (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        probe Λ R k q i =
      (λ_ _).inv ≫
        (((diskGenIso R (k + 1)).inv ≫
          (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ
            (ModuleCat.of R R) (k + 1) k ≫
          (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k) ▷ _) ≫
        TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
          (k + q) rfl ≫
        TopPair.singularHomologyMap g_jPair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        (coeffLamPair R _ (k + q)).hom := by
    have hlamOpen := coeffLamPair_hom_naturality R (openCellTriv Λ k i) (k + q)
    have hlamπ := coeffLamSpace_hom_comp_pi R (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ) (k + q)
    have hlamSnd : SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
            TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)))
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
          (coeffLamSpace R (skelPreimageObj p k) (k + q)).hom =
        (coeffLamSpace R _ (k + q)).hom ≫
          SSet.homologyMap (TopCat.toSSet.map
            (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
              TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)))
            (ModuleCat.of R R) (k + q) :=
      coeffLamSpace_hom_naturality R
        (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
          TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)) (k + q)
    have hlamδ := coeffLamPair_hom_comp_delta R
      (TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} (k + 1)) F_j ⁻¹'
        sphereSub.{u} (k + 1))) (k + 1 + q) (k + q) (by omega)
    have hg_comp : SSet.homologyMap (TopCat.toSSet.map
          (TopCat.prodPreimageFstIso (diskTop.{u} (k + 1)) F_j (sphereSub.{u} (k + 1))).hom)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
            TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)))
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) =
        SSet.homologyMap (TopCat.toSSet.map g_j) (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) := by
      rw [← SSet.homologyMap_comp, ← Functor.map_comp]
      rfl
    have s_pair :
        TopPair.singularHomologyMap (cellTriv Λ (k + 1) j) (ModuleCat.of R R) (k + 1 + q) ≫
          TopPair.singularHomologyMap
            (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
            (ModuleCat.of R R) (k + 1 + q) ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i) (ModuleCat.of R R)
            (k + q) =
        (TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} (k + 1)) F_j ⁻¹'
            sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          SSet.homologyMap (TopCat.toSSet.map
            (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
              TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)))
            (ModuleCat.of R R) (k + q) ≫
          (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ).singularHomologyπ
            (ModuleCat.of R R) (k + q) := by
      refine (congrArg (_ ≫ _ ≫ ·) htriple).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine ((TopPair.singularHomologyMap_comp (cellTriv Λ (k + 1) j) (ModuleCat.of R R)
        (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
        (k + 1 + q)).symm =≫ _).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (hδpair.symm =≫ _).trans (Category.assoc _ _ _)
    have s_lam :
        (coeffLamPair R (TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} (k + 1))
            F_j ⁻¹' sphereSub.{u} (k + 1))) (k + 1 + q)).hom ≫
          TopPair.singularHomologyMap (cellTriv Λ (k + 1) j) (ModuleCat.of R R) (k + 1 + q) ≫
          TopPair.singularHomologyMap
            (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
            (ModuleCat.of R R) (k + 1 + q) ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i) (ModuleCat.of R R)
            (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q) =
        (TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} (k + 1)) F_j ⁻¹'
            sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R ⊗ ModuleCat.of R R)
            (k + 1 + q) (k + q) (by omega) ≫
          SSet.homologyMap (TopCat.toSSet.map
            (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
              TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)))
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
          (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ).singularHomologyπ
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i)
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
          (coeffLamPair R _ (k + q)).hom := by
      have s1 := congrArg (fun η ↦ (coeffLamPair R _ (k + 1 + q)).hom ≫ η ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R) (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q)) s_pair
      simp only [Category.assoc] at s1
      refine s1.trans ?_
      refine ((Category.assoc _ _ _).symm.trans (hlamδ =≫ _)).trans
        ((Category.assoc _ _ _).trans ?_)
      refine congrArg (_ ≫ ·) ?_
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (hlamSnd.symm =≫ _)).trans
        ((Category.assoc _ _ _).trans ?_)
      refine congrArg (_ ≫ ·) ?_
      refine ((Category.assoc _ _ _).symm.trans (hlamπ =≫ _)).trans
        ((Category.assoc _ _ _).trans ?_)
      refine congrArg (_ ≫ ·) ?_
      refine ((Category.assoc _ _ _).symm.trans (hlamExc.symm =≫ _)).trans
        ((Category.assoc _ _ _).trans ?_)
      exact congrArg (_ ≫ ·) hlamOpen.symm
    have s_cross :
        TopCat.singularHomologyCrossRel (diskTop.{u} (k + 1)) F_j (sphereSub.{u} (k + 1))
            (ModuleCat.of R R) (ModuleCat.of R R) (k + 1) q (k + 1 + q) rfl ≫
          (TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} (k + 1)) F_j ⁻¹'
            sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R ⊗ ModuleCat.of R R)
            (k + 1 + q) (k + q) (by omega) ≫
          SSet.homologyMap (TopCat.toSSet.map
            (TopPair.Hom.snd (cellTriv Λ (k + 1) j ≫
              TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)))
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
          (TopPair.ofSubset (fiberPreimageSet p k i)ᶜ).singularHomologyπ
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) =
        (((TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R)
            (k + 1) k rfl ≫
          (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k) ▷ _) ≫
          TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
            (k + q) rfl ≫
          TopPair.singularHomologyMap g_jPair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) := by
      refine ((Category.assoc _ _ _).symm.trans (hδcross =≫ _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans (hg_comp =≫ _)).trans hπg)))).trans
        ?_
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (hπcross =≫ _))).trans ?_
      exact assoc_whisker_tail _ _ _ _ _ (comp_whiskerRight _ _ _).symm
    have h0 :
        cellSummand Λ R (k + 1) q j ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          probe Λ R k q i =
        (λ_ _).inv ≫ ((diskGenIso R (k + 1)).inv ▷ _) ≫
          TopCat.singularHomologyCrossRel (diskTop.{u} (k + 1)) F_j (sphereSub.{u} (k + 1))
            (ModuleCat.of R R) (ModuleCat.of R R) (k + 1) q (k + 1 + q) rfl ≫
          (coeffLamPair R (TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{u} (k + 1))
            F_j ⁻¹' sphereSub.{u} (k + 1))) (k + 1 + q)).hom ≫
          TopPair.singularHomologyMap (cellTriv Λ (k + 1) j) (ModuleCat.of R R) (k + 1 + q) ≫
          TopPair.singularHomologyMap
            (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) (k + 1) j)
            (ModuleCat.of R R) (k + 1 + q) ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          TopPair.singularHomologyMap (skelPairToComplFiber (p := p) k i) (ModuleCat.of R R)
            (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of R R) (k + q) := by
      rw [cellSummand_def, probe_def, thetaDisk_hom]
      exact assoc_4_2_1_3 _ _ _ _ _ _ _ _ _ _
    refine h0.trans ?_
    refine (congrArg ((λ_ _).inv ≫ ((diskGenIso R (k + 1)).inv ▷ _) ≫
      TopCat.singularHomologyCrossRel (diskTop.{u} (k + 1)) F_j (sphereSub.{u} (k + 1))
        (ModuleCat.of R R) (ModuleCat.of R R) (k + 1) q (k + 1 + q) rfl ≫ ·) s_lam).trans ?_
    have s_cross_ext := postcomp_assoc_4_3 s_cross
      (inv (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
        (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
      TopPair.singularHomologyMap (openCellTriv Λ k i)
        (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
      (coeffLamPair R _ (k + q)).hom)
    refine (congrArg ((λ_ _).inv ≫ ((diskGenIso R (k + 1)).inv ▷ _) ≫ ·) s_cross_ext).trans ?_
    rw [comp_whiskerRight_assoc]
  have hbase :
      ((diskGenIso R (k + 1)).inv ≫
        (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k
          rfl ≫
        (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k) ≫
      inv (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := S) W Kᶜ) (ModuleCat.of R R) k) ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k =
      TauCeti.cellularIncidence (univ : Set B) R k i j • (ballGenIso R k).inv := by
    have hb := baseIncidence_ball_eq_smul R k i j
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    exact hb
  let hFj := ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F_j
  let hFi := ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F_i
  let lamPair := (coeffLamPair R (TopPair.ofSubset
    (CartesianMonoidalCategory.fst (ballTop.{u} k) F_i ⁻¹' punctSub.{u} k)) (k + q)).hom
  let alpha := (diskGenIso R (k + 1)).inv ≫
    (TopPair.ofSubset (sphereSub.{u} (k + 1))).singularHomologyδ (ModuleCat.of R R) (k + 1) k
      rfl ≫
    (TopPair.ofSubset Kᶜ).singularHomologyπ (ModuleCat.of R R) k
  have hsuf :
      TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
          (k + q) rfl ≫
        TopPair.singularHomologyMap g_jPair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        inv (TopPair.singularHomologyMap
          (TopPair.excisionMap (X := skelPreimageObj p k)
            (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫ lamPair =
      ((inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
          (ModuleCat.of R R) k) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k) ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{u} k) F_i (punctSub.{u} k)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫ lamPair := by
    calc _
        = (TopCat.singularHomologyCrossRel S F_j Kᶜ (ModuleCat.of R R) (ModuleCat.of R R) k q
            (k + q) rfl ≫
          TopPair.singularHomologyMap g_jPair (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
          inv (TopPair.singularHomologyMap
            (TopPair.excisionMap (X := skelPreimageObj p k)
              (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫
          TopPair.singularHomologyMap (openCellTriv Λ k i)
            (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q)) ≫ lamPair := by
            simp only [Category.assoc]
      _ = (((inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
              (ModuleCat.of R R) k) ≫
            TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k) ⊗ₘ
            Tji) ≫
          TopCat.singularHomologyCrossRel (ballTop.{u} k) F_i (punctSub.{u} k)
            (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl) ≫ lamPair :=
            congrArg (· ≫ lamPair) hlocal
      _ = _ := Category.assoc _ _ _
  have hstep2 :
      (λ_ hFj).inv ≫ (alpha ▷ hFj) ≫
        ((inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := S) W Kᶜ)
          (ModuleCat.of R R) k) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k) ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{u} k) F_i (punctSub.{u} k)
          (ModuleCat.of R R) (ModuleCat.of R R) k q (k + q) rfl ≫ lamPair =
      (TauCeti.cellularIncidence (univ : Set B) R k i j • Tji) ≫
        (thetaBall R k q F_i).hom := by
    have hsmul :
        (TauCeti.cellularIncidence (univ : Set B) R k i j • (ballGenIso R k).inv) ⊗ₘ Tji =
        (ModuleCat.of R R ◁ (TauCeti.cellularIncidence (univ : Set B) R k i j • Tji)) ≫
          ((ballGenIso R k).inv ▷ hFi) := by
      refine ModuleCat.hom_ext <| TensorProduct.ext' fun r y ↦ ?_
      change ((TauCeti.cellularIncidence (univ : Set B) R k i j • (ballGenIso R k).inv).hom r) ⊗ₜ[R]
          (Tji.hom y) =
        ((ballGenIso R k).inv.hom r) ⊗ₜ[R]
          ((TauCeti.cellularIncidence (univ : Set B) R k i j • Tji).hom y)
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, TensorProduct.smul_tmul]
    rw [whiskerRight_comp_tensorHom_assoc, hbase, hsmul, thetaBall_hom]
    simp only [Category.assoc]
    rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
    rfl
  exact hstep1.trans ((congrArg ((λ_ hFj).inv ≫ (alpha ▷ hFj) ≫ ·) hsuf).trans hstep2)

end BoundaryProbe

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
