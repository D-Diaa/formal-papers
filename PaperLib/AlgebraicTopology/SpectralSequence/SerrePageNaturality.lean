/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
public import TauCeti.AlgebraicTopology.Cellular.Naturality

import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreCellBoundary
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreCellularCoeff
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreLocalTriv
import TauCeti.AlgebraicTopology.Cellular.LocalDegree
import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

/-!
# Equivariant First-Page Naturality of the Homological Serre Spectral Sequence

For a Hurewicz fibration `p : E ⟶ B` with lifting function `Λ` over a simply-connected CW complex
`B` and a cellular endomorphism `(φ, g)` satisfying `φ ≫ p = p ≫ g`, this module establishes
naturality of the identification between the `q`-th row `k ↦ E¹_{k, q}` of the homological Serre
spectral sequence and the tensored cellular chain complex `C_*(B; ℤ) ⊗_ℤ H_q(F; ℤ)`, together with
compatibility on passage to `E²`-page homology.

## Main definitions

* `preimageSkeletonPairMap`: morphism of preimage-skeleton pairs `(p⁻¹(X^k), p⁻¹(X^{k-1}))` induced
  by a cellular fibration endomorphism `(φ, g)`.
* `serreFirstPageRowMap`: chain map on `serreFirstPageRow p ℤ q` induced by `(φ, g)`.

## Main results

* `serreFirstPageRowIso_naturality`: naturality of the chain isomorphism between
  `serreFirstPageRow p ℤ q` and `C_*(B; ℤ) ⊗_ℤ H_q(p⁻¹(b₀); ℤ)` under cellular endomorphisms
  `(φ, g)`.
* `serreFirstPageRowHomologyIsoSecondPage_naturality`: naturality of the isomorphism identifying
  the `k`-th homology of `serreFirstPageRow p ℤ q` with `E²_{k, q}`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2, 3.B, and 5.1.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. (2) **54**
  (1951), 425–505.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function HomologicalComplex Limits Metric MonoidalCategory
  Set Topology Topology.RelCWComplex
open TauCeti
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open scoped Topology Topology.Homotopy unitInterval

namespace PaperLib.AlgebraicTopology.SpectralSequence.SerrePageNaturality

private abbrev singHomZ (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

private def cwCellMapMatrixEntry {B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {g : B ⟶ B} (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ)))
    (k : ℕ) (i j : cell (univ : Set B) k) : ℤ :=
  (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
    (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
    TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg (ModuleCat.of ℤ ℤ) k ≫
    (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
    cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i).hom (1 : ℤ)

private lemma cwCellMapMatrixEntry_eq_smul {B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {g : B ⟶ B} (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ)))
    (k : ℕ) (i j : cell (univ : Set B) k) :
    Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
      (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
      TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg (ModuleCat.of ℤ ℤ) k ≫
      (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
      cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i =
    cwCellMapMatrixEntry hg k i j • 𝟙 (ModuleCat.of ℤ ℤ) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
  have hr : (r : ℤ) = r • (1 : ℤ) := (mul_one r).symm
  conv_lhs => rw [hr]
  rw [LinearMap.map_smul]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply,
    smul_eq_mul, mul_comm, cwCellMapMatrixEntry]

private lemma sigmaComparison_inv_proj {B : TopCat.{0}} [CWComplex (univ : Set B)]
    (M : ModuleCat.{0} ℤ) (k : ℕ) (i : cell (univ : Set B) k) :
    (inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ)) ≫
        Limits.Sigma.map fun _ ↦ (λ_ M).hom) ≫ cellCoprodProj (univ : Set B) ℤ M k i =
      (cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ▷ M) ≫ (λ_ M).hom := by
  rw [← cancel_epi (sigmaComparison (tensorRight M)
    (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ))]
  refine Sigma.hom_ext _ _ fun l ↦ ?_
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_map_assoc, iota_cellCoprodProj]
  rw [reassoc_of% (ι_comp_sigmaComparison (tensorRight M)
    (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) l)]
  change _ = (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) l ▷ M) ≫
    (cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ▷ M) ≫ (λ_ M).hom
  rw [← comp_whiskerRight_assoc, iota_cellCoprodProj]
  split_ifs <;> simp

private lemma cellularChainGroupMap_tensorRight_entry {B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] {g : B ⟶ B}
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ)))
    (M : ModuleCat.{0} ℤ) (k : ℕ) (j i : cell (univ : Set B) k) :
    ((Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv) ▷ M) ≫
      (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg (ModuleCat.of ℤ ℤ) k ▷ M) ≫
      ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ▷ M) ≫
      (inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ)) ≫
        Limits.Sigma.map fun _ ↦ (λ_ M).hom) ≫
      cellCoprodProj (univ : Set B) ℤ M k i =
    cwCellMapMatrixEntry hg k i j • (λ_ M).hom := by
  rw [sigmaComparison_inv_proj, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight]
  have h1 := cwCellMapMatrixEntry_eq_smul hg k i j
  simp only [← Category.assoc] at h1; rw [h1]; ext x; simp [ModuleCat.hom_smul]

private lemma cellLocalClass_comp_cellMap {B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {g : B ⟶ B} (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ)))
    (k : ℕ) (i j : cell (univ : Set B) k) :
    let x_i := cellCenterInSkel (B := B) k i
    have hx_i : (x_i : B) ∈ openCell (C := (univ : Set B)) k i :=
      RelCWComplex.map_zero_mem_openCell k i
    (TauCeti.singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) k).inv ≫
      TopPair.singularHomologyMap
        (TauCeti.characteristicCellPairMap (univ : Set B) j ≫
          TauCeti.skeletonPairMap (univ : Set B) (univ : Set B) hg k ≫
          TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i))
        (ModuleCat.of ℤ ℤ) k =
    cwCellMapMatrixEntry hg k i j • TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i
      hx_i := by
  intro x_i hx_i
  have hchar := TauCeti.ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap
    (univ : Set B) (ModuleCat.of ℤ ℤ) k j
  have hlocal : (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
      TopPair.singularHomologyMap
        (TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
          (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i)) (ModuleCat.of ℤ ℤ) k =
      cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ≫
        TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx_i := by
    refine Sigma.hom_ext _ _ fun l ↦ ?_
    rw [iota_cellCoprodProj_assoc]
    by_cases hli : l = i
    · subst hli; rw [ite_eq_left rfl, Category.id_comp]
      exact
        TauCeti.ι_cellularChainGroupIso_inv_comp_singularHomologyMap_skeletonPairToComplSingleton
          (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx_i
    · rw [ite_eq_right hli, Limits.zero_comp]
      exact
        ι_cellularChainGroupIso_inv_comp_singularHomologyMap_skeletonPairToComplSingleton_of_ne
        (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx_i hli
  have hstep : (TauCeti.singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) k).inv ≫
      TopPair.singularHomologyMap
        (TauCeti.characteristicCellPairMap (univ : Set B) j ≫
          TauCeti.skeletonPairMap (univ : Set B) (univ : Set B) hg k ≫
          TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i)) (ModuleCat.of ℤ ℤ) k =
      (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
        TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg (ModuleCat.of ℤ ℤ) k ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
        cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i) ≫
      TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx_i := by
    rw [reassoc_of% hchar, TauCeti.cellularChainGroupMap_def]
    simp only [TopPair.singularHomologyMap_comp, Category.assoc, ← hlocal, Iso.hom_inv_id_assoc]
  rw [hstep, cwCellMapMatrixEntry_eq_smul, Linear.smul_comp, Category.id_comp]

/-- Morphism of preimage-skeleton pairs `(p⁻¹(X^k), p⁻¹(X^{k-1}))` induced by a cellular
fibration endomorphism `(φ, g)` (`\label{def:ss-spn-pair-map}`). -/
def preimageSkeletonPairMap {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ))) (k : ℕ) :
    TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k ⟶
      TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k :=
  let hgu := TauCeti.isCellular_univ_iff.1 hg
  let hf (m : ℕ) : Set.MapsTo φ (p ⁻¹' (skeletonLT (univ : Set B) (m : ℕ∞) : Set B))
      (p ⁻¹' (skeletonLT (univ : Set B) (m : ℕ∞) : Set B)) := fun e he ↦ by
    change p (φ e) ∈ (skeletonLT (univ : Set B) (m : ℕ∞) : Set B)
    rw [← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply]
    exact hgu m he
  TopPair.ofHom
    (TopCat.ofHom ⟨fun e ↦ ⟨φ e.1, hf (k + 1) e.2⟩,
      (φ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun e ↦ ⟨φ e.1, hf k e.2⟩,
      (φ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) (by ext e; rfl)

/-- A cellular fibration endomorphism `(φ, g)` preserves every preimage-skeleton filtration stage
`TauCeti.preimageSkeleton univ p s` (`\label{lem:ss-spn-maps-to}`). -/
lemma mapsTo_preimageSkeleton_of_comm {E B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] {p : E ⟶ B} {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ))) (s : ℤ) :
    Set.MapsTo φ (TauCeti.preimageSkeleton (univ : Set B) p s)
      (TauCeti.preimageSkeleton (univ : Set B) p s) := fun e he ↦ by
  rw [TauCeti.preimageSkeleton_def] at he ⊢
  change p (φ e) ∈ (skeletonLT (univ : Set B) ((s + 1).toNat : ℕ∞) : Set B)
  rw [← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply]
  exact TauCeti.isCellular_univ_iff.1 hg (s + 1).toNat he

private lemma cellSummand_comp_preimageSkeletonPairMap_comp_probe
    {E B : TopCat.{0}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] (Λ : TauCeti.LiftingFunction p.hom)
    {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ)))
    (k q : ℕ) (j i : cell (univ : Set B) k) :
    let sq : CommSq φ p p g := CommSq.mk hcomm
    let Tji := ((singHomZ q).map (sq.fiberMap (map k j 0))) ≫
      (scFiberTransIso Λ ℤ (g (map k j 0)) (map k i 0) q).hom
    cellSummand Λ ℤ k q j ≫
        TopPair.singularHomologyMap (preimageSkeletonPairMap hcomm hg k) (ModuleCat.of ℤ ℤ)
          (k + q) ≫ probe Λ ℤ k q i =
      (cwCellMapMatrixEntry hg k i j • Tji) ≫
        (thetaBall ℤ k q (p.fiber (map k i 0))).hom := by
  intro sq Tji
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let ZZ : ModuleCat.{0} ℤ := Z ⊗ Z
  let F_j := p.fiber (map k j 0); let F_i := p.fiber (map k i 0)
  let x_i := cellCenterInSkel (B := B) k i; let U_i := openCellInSkel (B := B) k i
  have hx_i : (x_i : B) ∈ openCell (C := (univ : Set B)) k i :=
    RelCWComplex.map_zero_mem_openCell k i
  have hU_i : IsOpen U_i :=
    TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i
  have hf_jMem : ∀ x : diskTop.{0} k, TauCeti.TopCat.cellULiftMap (univ : Set B) k j x ∈
      (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := fun x ↦ by
    rw [TauCeti.TopCat.cellULiftMap_apply]
    exact_mod_cast closedCell_subset_skeletonLT k j
      ⟨(x : ULiftRn.{0} k).down,
        mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2), rfl⟩
  let f_j : diskTop.{0} k ⟶ TauCeti.skeletonObj (univ : Set B) (k + 1) :=
    TopCat.ofHom ⟨fun x ↦ ⟨TauCeti.TopCat.cellULiftMap (univ : Set B) k j x, hf_jMem x⟩,
      (TauCeti.TopCat.cellULiftMap (univ : Set B) k j).hom.continuous.subtype_mk hf_jMem⟩
  let φ_g : diskTop.{0} k ⟶ TauCeti.skeletonObj (univ : Set B) (k + 1) :=
    f_j ≫ TauCeti.skeletonMap (univ : Set B) (univ : Set B) hg (k + 1)
  have hφ_g_val : ∀ x : diskTop.{0} k,
      (φ_g x : B) = g (map k j (x : ULiftRn.{0} k).down) := fun x ↦ by
    change ((TauCeti.skeletonMap (univ : Set B) (univ : Set B) hg (k + 1)).hom.toFun
      (f_j x) : B) = _
    rw [TauCeti.skeletonMap_apply]
    exact congrArg g (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k j x)
  let W : Set (diskTop.{0} k) := φ_g ⁻¹' U_i; let K : Set (diskTop.{0} k) := φ_g ⁻¹' {x_i}
  have hW : IsOpen W := hU_i.preimage φ_g.hom.continuous
  have hK : IsClosed K := isClosed_singleton.preimage φ_g.hom.continuous
  have hKW : K ⊆ W := fun x hx ↦ by
    change (φ_g x : B) ∈ openCell (C := (univ : Set B)) k i
    rw [show φ_g x = x_i from hx]; exact hx_i
  have hSphK : sphereSub.{0} k ⊆ Kᶜ := fun x hx hEq ↦ by
    have hmem : map k j (x : ULiftRn.{0} k).down ∈ (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) :=
      cellFrontier_subset_skeletonLT k j
        ⟨(x : ULiftRn.{0} k).down, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hx), rfl⟩
    have hxi : (x_i : B) ∈ (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) := by
      rw [← congrArg Subtype.val hEq, hφ_g_val]; exact TauCeti.isCellular_univ_iff.1 hg k hmem
    exact TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i hxi
  let inclK : TopPair.ofSubset (sphereSub.{0} k) ⟶ TopPair.ofSubset Kᶜ :=
    TopPair.ofSubsetMap (𝟙 (diskTop.{0} k)) hSphK
  let ψ : TopCat.of W ⟶ ballTop.{0} k :=
    TopCat.ofHom ⟨fun w ↦ openCellBallHomeo.{0} k i ⟨φ_g w.1, w.2⟩,
      (openCellBallHomeo.{0} k i).continuous.comp
        ((φ_g.hom.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ w.2)⟩
  have hψ : Set.MapsTo ψ (Subtype.val ⁻¹' Kᶜ) (punctSub.{0} k) := fun w hw h0 ↦
    hw (Subtype.ext ((openCellBallHomeo_eq_zero_iff k i ⟨φ_g w.1, w.2⟩).1 h0))
  let excW := TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ
  let excE := TopPair.excisionMap (X := skelPreimageObj p k)
    (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ
  let excU := TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ
  have _ : IsIso (TopPair.singularHomologyMap excW Z k) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset Z hW hK hKW k
  have _ : IsIso (TopPair.singularHomologyMap excE Z (k + q)) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset Z
      (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
      (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  have _ : IsIso (TopPair.singularHomologyMap excE ZZ (k + q)) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset ZZ
      (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
      (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  have _ : IsIso (TopPair.singularHomologyMap excU Z k) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset Z hU_i isClosed_singleton
      (fun y hy ↦ by
        change (y : B) ∈ openCell (C := (univ : Set B)) k i; rw [show y = x_i from hy]; exact hx_i)
      k
  have hbase :
      (diskGenIso ℤ k).inv ≫ TopPair.singularHomologyMap inclK Z k ≫
        inv (TopPair.singularHomologyMap excW Z k) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) Z k =
      cwCellMapMatrixEntry hg k i j • (ballGenIso ℤ k).inv := by
    let eB : TopPair.ofSubset (punctSub.{0} k) ≅ TopPair.ofSubset (X := TopCat.of U_i)
        (Subtype.val ⁻¹' ({x_i}ᶜ : Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) :=
      TopPair.ofSubsetIso (openCellBallHomeo.{0} k i).symm fun v ↦
        ⟨fun hv hEq ↦ hv <| by
          have h0 := (openCellBallHomeo_eq_zero_iff k i ((openCellBallHomeo.{0} k i).symm v)).2
            (congrArg Subtype.val hEq)
          rwa [Homeomorph.apply_symm_apply] at h0,
         fun hne h0 ↦ hne (Subtype.ext (by rw [coe_openCellBallHomeo_symm_apply, h0]; rfl))⟩
    have heBf : TopPair.Hom.fst eB.hom =
        TopCat.ofHom (X := ballTop.{0} k) (Y := TopCat.of U_i) (openCellBallHomeo.{0} k i).symm :=
      (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom _ _)).trans (TopPair.ofSubsetMap_fst _ _)
    let Biso := TopPair.singularHomologyMapIso Z eB k ≪≫
      asIso (TopPair.singularHomologyMap excU Z k)
    rw [← cancel_mono Biso.hom]
    have hRHS : (ballGenIso ℤ k).inv ≫ Biso.hom =
        TauCeti.cellLocalClass (univ : Set B) Z x_i hx_i := by
      have hχMem : ∀ x : diskTop.{0} k, TauCeti.TopCat.cellULiftMap (univ : Set B) k i x ∈
          (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := fun x ↦ by
        rw [TauCeti.TopCat.cellULiftMap_apply]
        exact_mod_cast closedCell_subset_skeletonLT k i
          ⟨(x : ULiftRn.{0} k).down,
            mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2), rfl⟩
      let fχ : diskTop.{0} k ⟶ TauCeti.skeletonObj (univ : Set B) (k + 1) :=
        TopCat.ofHom ⟨fun x ↦ ⟨TauCeti.TopCat.cellULiftMap (univ : Set B) k i x, hχMem x⟩,
          (TauCeti.TopCat.cellULiftMap (univ : Set B) k i).hom.continuous.subtype_mk hχMem⟩
      have hMapsχ : Set.MapsTo fχ (diskPunctSub.{0} k)
          ({x_i}ᶜ : Set (TauCeti.skeletonObj (univ : Set B) (k + 1))) := fun x hx hEq ↦ by
        have hEq' : map k i (x : ULiftRn.{0} k).down = map k i 0 :=
          (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k i x).symm.trans
            (congrArg Subtype.val hEq)
        have hball : (x : ULiftRn.{0} k).down ∈ closedBall (0 : Fin k → ℝ) 1 :=
          mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2)
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hball) with hlt | heq1
        · have hv : (⟨(x : ULiftRn.{0} k).down, mem_ball_zero_iff.2 hlt⟩ :
              ball (0 : Fin k → ℝ) 1) = ⟨0, mem_ball_self one_pos⟩ :=
            (TauCeti.openCellHomeomorph k i).injective (Subtype.ext (by
              rw [TauCeti.openCellHomeomorph_apply, TauCeti.openCellHomeomorph_apply]; exact hEq'))
          exact hx (ULift.ext (congrArg Subtype.val hv))
        · have hbd := cellFrontier_subset_skeletonLT (C := (univ : Set B)) k i
            ⟨(x : ULiftRn.{0} k).down, mem_sphere_zero_iff_norm.2 heq1, rfl⟩
          rw [hEq'] at hbd; exact TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i hbd
      let χ := TopPair.ofSubsetMap fχ hMapsχ
      have hχ_fst : TopPair.Hom.fst χ = fχ := TopPair.ofSubsetMap_fst fχ hMapsχ
      have hball_χ : ballToDiskPair.{0} k ≫ χ = eB.hom ≫ excU := by
        refine TopPair.hom_ext_of_fst _ ?_
        have hL : TopPair.Hom.fst (ballToDiskPair.{0} k ≫ χ) = ballToDiskIncl.{0} k ≫ fχ := by
          rw [TopPair.Hom.fst_comp]
          exact congrArg₂ CategoryStruct.comp (ballToDiskPair_fst k) hχ_fst
        have hR : TopPair.Hom.fst (eB.hom ≫ excU) =
            TopCat.ofHom (X := ballTop.{0} k) (Y := TopCat.of U_i)
                (openCellBallHomeo.{0} k i).symm ≫
              TopCat.ofHom (ContinuousMap.subtypeVal U_i) := by
          rw [TopPair.Hom.fst_comp]
          exact congrArg₂ CategoryStruct.comp heBf
            (ConcreteCategory.hom_ext _ _ fun y ↦ TopPair.excisionMap_fst_apply _ _ y)
        refine (hL.trans ?_).trans hR.symm
        refine ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext ?_
        change TauCeti.TopCat.cellULiftMap (univ : Set B) k i (ballToDiskIncl.{0} k v) =
          ((openCellBallHomeo.{0} k i).symm v : B)
        rw [TauCeti.TopCat.cellULiftMap_apply, coe_ballToDiskIncl_apply,
          coe_openCellBallHomeo_symm_apply]
      have hdisk_χ : (diskBoundaryPairIsoDisk.{0} k).hom ≫ sphereToPunctPair.{0} k ≫ χ =
          TauCeti.characteristicCellPairMap (univ : Set B) i ≫
            TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
              (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i) := by
        refine TopPair.hom_ext_of_fst _ ?_
        have hL : TopPair.Hom.fst
            ((diskBoundaryPairIsoDisk.{0} k).hom ≫ sphereToPunctPair.{0} k ≫ χ) =
            (TopCat.isoOfHomeo (euclidToDiskHomeo.{0} k)).hom ≫ fχ := by
          rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
          exact congrArg₂ CategoryStruct.comp (diskBoundaryPairIsoDisk_hom_fst k)
            ((congrArg₂ CategoryStruct.comp (sphereToPunctPair_fst k) hχ_fst).trans
              (Category.id_comp fχ))
        have hR : TopPair.Hom.fst (TauCeti.characteristicCellPairMap (univ : Set B) i ≫
            TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
              (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i)) =
            TopPair.Hom.fst (TauCeti.characteristicCellPairMap (univ : Set B) i) := by
          rw [TopPair.Hom.fst_comp, TauCeti.skeletonPairToComplSingleton_fst]
          exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        refine (hL.trans ?_).trans hR.symm
        refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        rw [TauCeti.coe_characteristicCellPairMap_fst_apply]
        change TauCeti.TopCat.cellULiftMap (univ : Set B) k i (euclidToDiskHomeo.{0} k z) = _
        rw [TauCeti.TopCat.cellULiftMap_apply, coe_euclidToDiskHomeo_apply]
        exact congrArg (map k i) (TauCeti.coe_diskHomeomorphClosedBall_apply z)
      have _ := isIso_singularHomologyMap_ballToDiskPair ℤ k Z k
      have hBiso : (diskToBallBaseIso ℤ k k).hom ≫ Biso.hom =
          TopPair.singularHomologyMap (sphereToPunctPair.{0} k ≫ χ) Z k := by
        rw [diskToBallBaseIso_hom]
        change (TopPair.singularHomologyMap _ Z k ≫ inv (TopPair.singularHomologyMap _ Z k)) ≫
          (TopPair.singularHomologyMap eB.hom Z k ≫ TopPair.singularHomologyMap excU Z k) = _
        rw [← TopPair.singularHomologyMap_comp, ← hball_χ, TopPair.singularHomologyMap_comp,
          Category.assoc, IsIso.inv_hom_id_assoc, ← TopPair.singularHomologyMap_comp]
      rw [ballGenIso_inv, Category.assoc, hBiso, diskGenIso_inv, Category.assoc,
        ← TopPair.singularHomologyMap_comp, hdisk_χ, TauCeti.cellLocalClass_def]
    have hψB : TopPair.ofSubsetMap ψ hψ ≫ eB.hom ≫ excU =
        excW ≫ TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ_g (fun _ hs ↦ hs) := by
      refine TopPair.hom_ext_of_fst _ ?_
      have hL : TopPair.Hom.fst (TopPair.ofSubsetMap ψ hψ ≫ eB.hom ≫ excU) =
          ψ ≫ TopCat.ofHom (X := ballTop.{0} k) (Y := TopCat.of U_i)
              (openCellBallHomeo.{0} k i).symm ≫
            TopCat.ofHom (ContinuousMap.subtypeVal U_i) := by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        exact congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst ψ hψ)
          (congrArg₂ CategoryStruct.comp heBf
            (ConcreteCategory.hom_ext _ _ fun y ↦ TopPair.excisionMap_fst_apply _ _ y))
      have hR : TopPair.Hom.fst (excW ≫ TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ_g
          (fun _ hs ↦ hs)) = TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ φ_g := by
        rw [TopPair.Hom.fst_comp]
        exact congrArg₂ CategoryStruct.comp
          (ConcreteCategory.hom_ext _ _ fun w ↦ TopPair.excisionMap_fst_apply _ _ w)
          (TopPair.ofSubsetMap_fst _ _)
      refine (hL.trans ?_).trans hR.symm
      refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
      change ((openCellBallHomeo.{0} k i).symm
        (openCellBallHomeo.{0} k i ⟨φ_g w.1, w.2⟩)).1 = φ_g w.1
      rw [Homeomorph.symm_apply_apply]
    have hfacPair : (diskBoundaryPairIsoDisk.{0} k).hom ≫ inclK ≫
        TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ_g (fun _ hs ↦ hs) =
        TauCeti.characteristicCellPairMap (univ : Set B) j ≫
          TauCeti.skeletonPairMap (univ : Set B) (univ : Set B) hg k ≫
          TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i) := by
      refine TopPair.hom_ext_of_fst _ ?_
      have hL : TopPair.Hom.fst ((diskBoundaryPairIsoDisk.{0} k).hom ≫ inclK ≫
          TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ_g (fun _ hs ↦ hs)) =
          (TopCat.isoOfHomeo (euclidToDiskHomeo.{0} k)).hom ≫ φ_g := by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        exact congrArg₂ CategoryStruct.comp (diskBoundaryPairIsoDisk_hom_fst k)
          ((congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst _ _)
            (TopPair.ofSubsetMap_fst _ _)).trans (Category.id_comp φ_g))
      have hR : TopPair.Hom.fst (TauCeti.characteristicCellPairMap (univ : Set B) j ≫
          TauCeti.skeletonPairMap (univ : Set B) (univ : Set B) hg k ≫
          TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx_i)) =
          TopPair.Hom.fst (TauCeti.characteristicCellPairMap (univ : Set B) j) ≫
            TauCeti.skeletonMap (univ : Set B) (univ : Set B) hg (k + 1) := by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TauCeti.skeletonPairToComplSingleton_fst,
          TauCeti.skeletonPairMap_fst]
        exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      refine (hL.trans ?_).trans hR.symm
      refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      have hLv : (φ_g (euclidToDiskHomeo.{0} k z) : B) =
          g (map k j (TauCeti.diskHomeomorphClosedBall k z).1) := by
        rw [hφ_g_val, coe_euclidToDiskHomeo_apply, TauCeti.coe_diskHomeomorphClosedBall_apply]
      let yz : TauCeti.skeletonObj (univ : Set B) (k + 1) :=
        TopPair.Hom.fst (TauCeti.characteristicCellPairMap (univ : Set B) j) z
      have hRv : ((TauCeti.skeletonMap (univ : Set B) (univ : Set B) hg (k + 1)).hom.toFun
          yz : B) = g (map k j (TauCeti.diskHomeomorphClosedBall k z).1) := by
        rw [TauCeti.skeletonMap_apply]
        exact congrArg g ((TauCeti.coe_characteristicCellPairMap_fst_apply (C := (univ : Set B))
          j z).trans (congrArg (map k j) (TauCeti.coe_diskHomeomorphClosedBall_apply z).symm))
      exact hLv.trans hRv.symm
    have hB : TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) Z k ≫ Biso.hom =
        TopPair.singularHomologyMap excW Z k ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ_g
          (fun _ hs ↦ hs)) Z k := by
      change TopPair.singularHomologyMap _ Z k ≫
        (TopPair.singularHomologyMap eB.hom Z k ≫ TopPair.singularHomologyMap excU Z k) = _
      rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hψB,
        TopPair.singularHomologyMap_comp]
    rw [Linear.smul_comp, hRHS]; simp only [Category.assoc]
    rw [hB, IsIso.inv_hom_id_assoc, diskGenIso_inv, Category.assoc,
      ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hfacPair]
    exact cellLocalClass_comp_cellMap hg k i j
  let g_j : diskTop.{0} k ⊗ F_j ⟶ skelPreimageObj p k :=
    TopPair.Hom.fst (cellTriv Λ k j ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j ≫
      preimageSkeletonPairMap hcomm hg k)
  have hg_j_val : ∀ (x : diskTop.{0} k) (e : F_j),
      (g_j (x, e)).1 = φ (Λ.transport (cellRadialPath k j x) e).1 := fun x e ↦ by
    have h1 : (g_j (x, e)).1 = φ ((TopPair.Hom.fst
        (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j)
        (TopPair.Hom.fst (cellTriv Λ k j) (x, e))).1) := rfl
    have h2 := TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply
      (p := p) (C := (univ : Set B)) k j (TopPair.Hom.fst (cellTriv Λ k j) (x, e))
    exact h1.trans (congrArg φ (h2.trans (cellTriv_fst_apply_snd Λ k j x e)))
  have hpg_j : ∀ (x : diskTop.{0} k) (e : F_j), p (g_j (x, e)).1 = (φ_g x : B) := fun x e ↦ by
    rw [hg_j_val, ← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply,
      Λ.transport_apply_coe, Λ.apply_lift, Path.coe_toContinuousMap,
      (cellRadialPath k j x).target, hφ_g_val]
  let g_jPair : TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{0} k) F_j ⁻¹' Kᶜ) ⟶
      TopPair.ofSubset (fiberPreimageSet p k i)ᶜ :=
    TopPair.ofSubsetMap g_j fun z hz h0 ↦ hz (Subtype.ext ((hpg_j z.1 z.2).symm.trans h0))
  have hOpen_gjW : ∀ z : (TopCat.of W ⊗ F_j : TopCat.{0}),
      g_j (z.1.1, z.2) ∈ openCellPreimageSet p k i := fun z ↦ by
    change p (g_j (z.1.1, z.2)).1 ∈ openCell (C := (univ : Set B)) k i
    rw [hpg_j]; exact z.1.2
  let f_jW : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) :=
    TopCat.ofHom ⟨fun z ↦ ⟨g_j (z.1.1, z.2), hOpen_gjW z⟩,
      (g_j.hom.continuous.comp (continuous_subtype_val.prodMap continuous_id)).subtype_mk
        hOpen_gjW⟩
  let g_jW := TopPair.ofSubsetMap f_jW (B := CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹'
      (Subtype.val ⁻¹' Kᶜ)) (B' := Subtype.val ⁻¹' (fiberPreimageSet p k i)ᶜ)
    fun z hz h0 ↦ hz (Subtype.ext ((hpg_j z.1.1 z.2).symm.trans h0))
  have hgjW_fst : TopPair.Hom.fst g_jW = f_jW := TopPair.ofSubsetMap_fst f_jW _
  let τ : TopCat.of W ⊗ F_j ⟶ F_i :=
    TopPair.Hom.fst (g_jW ≫ openCellTriv Λ k i) ≫ CartesianMonoidalCategory.snd (ballTop.{0} k) F_i
  have hcompW : g_jW ≫ openCellTriv Λ k i = TopPair.ofSubsetMap
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ) τ)
      (fun _ hz ↦ hψ hz) := by
    refine TopPair.hom_ext_of_fst _ ?_
    refine (?_ : TopPair.Hom.fst (g_jW ≫ openCellTriv Λ k i) = _).trans
      (TopPair.ofSubsetMap_fst _ _).symm
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply Prod.ext
    · rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      have hgw : TopPair.Hom.fst g_jW z = f_jW z :=
        congrArg (fun η : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) ↦ η z) hgjW_fst
      rw [hgw, (openCellTriv_fst_apply Λ k i (f_jW z)).1]
      exact congrArg (openCellBallHomeo.{0} k i) (Subtype.ext (Subtype.ext (hpg_j z.1.1 z.2)))
    · rfl
  have hT : ∀ w : TopCat.of W, (singHomZ q).map (CartesianMonoidalCategory.lift
      (TopCat.ofHom (ContinuousMap.const F_j w)) (𝟙 F_j) ≫ τ) = Tji := fun w ↦ by
    let γ₁ := cellRadialPath k j w.1; let γ₂ := openCellRadialBackPath k i (ψ w)
    have hEqEnd : map k i (ψ w : ULiftRn.{0} k).down = g (map k j (w.1 : ULiftRn.{0} k).down) := by
      rw [← coe_openCellBallHomeo_symm_apply k i (ψ w)]
      change ((openCellBallHomeo.{0} k i).symm (openCellBallHomeo.{0} k i ⟨φ_g w.1, w.2⟩) : B) = _
      rw [Homeomorph.symm_apply_apply, hφ_g_val]
    have hslice : CartesianMonoidalCategory.lift
        (TopCat.ofHom (ContinuousMap.const F_j w)) (𝟙 F_j) ≫ τ =
        TauCeti.fiberTransport Λ γ₁ ≫ sq.fiberMap (map k j (w.1 : ULiftRn.{0} k).down) ≫
          TauCeti.fiberTransport Λ (γ₂.cast hEqEnd.symm rfl) := by
      ext e
      have hgw : TopPair.Hom.fst g_jW (w, e) = f_jW (w, e) :=
        congrArg (fun η : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) ↦ η (w, e))
          hgjW_fst
      have hvEq : openCellBallHomeo.{0} k i
          ⟨⟨p (f_jW (w, e)).1.1, (f_jW (w, e)).1.2⟩, (f_jW (w, e)).2⟩ = ψ w :=
        congrArg (openCellBallHomeo.{0} k i) (Subtype.ext (Subtype.ext (hpg_j w.1 e)))
      have hfT : ∀ {b₁ b₂ : B} (γ : Path b₁ b₂) (x : p.fiber b₁),
          TauCeti.fiberTransport Λ γ x = Λ.transport γ x := fun γ x ↦
        congrArg (fun η : C(_, _) ↦ η x) (TauCeti.fiberTransport_hom Λ γ)
      change ((TopPair.Hom.fst (openCellTriv Λ k i) (TopPair.Hom.fst g_jW (w, e))).2 : E) = _
      rw [hgw, (openCellTriv_fst_apply Λ k i (f_jW (w, e))).2, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, hfT, hfT, Λ.transport_apply_coe]
      have hstart : (f_jW (w, e)).1.1 = (sq.fiberMap (map k j (w.1 : ULiftRn.{0} k).down)
          (Λ.transport γ₁ e)).1 :=
        (hg_j_val w.1 e).trans (sq.fiberMap_apply_coe _ (Λ.transport γ₁ e)).symm
      exact congrFun (congrArg DFunLike.coe
        (Λ.lift_congr hstart (by rw [hvEq]; rfl) _ _)) 1
    rw [hslice, Functor.map_comp, Functor.map_comp,
      singularHomologyMap_fiberTransport_eq_scFiberTransIso Λ ℤ,
      singularHomologyMap_fiberTransport_eq_scFiberTransIso Λ ℤ,
      ← fiberHomologyTransport_eq_scFiberTransIso Λ ℤ _ _ q γ₁,
      TauCeti.TopCat.fiberHomologyTransport_naturality_assoc (serreFibrations_of_liftingFunction Λ)
        Z q sq (serreFibrations_of_liftingFunction Λ) γ₁,
      fiberHomologyTransport_eq_scFiberTransIso Λ ℤ _ _ q (γ₁.map g.hom.continuous),
      scFiberTransIso_trans]
  have hskew' : TopCat.singularHomologyCrossRel (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ) Z Z k q
        (k + q) rfl ≫
      TopPair.singularHomologyMap (g_jW ≫ openCellTriv Λ k i) ZZ (k + q) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) Z k ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{0} k) F_i (punctSub.{0} k) Z Z k q
          (k + q) rfl := by
    have hsk := singularHomologyCrossRel_comp_skewMap_ball (R := ℤ) (V := ULiftRn.{0} k)
      one_pos ψ hψ τ q Tji hT
    rw [hcompW]; revert hsk; rw [finrank_uliftRn k]; exact id
  have hexcW : TopPair.Hom.fst excW = TopCat.ofHom (ContinuousMap.subtypeVal W) :=
    ConcreteCategory.hom_ext _ _ fun w ↦ TopPair.excisionMap_fst_apply _ _ w
  have hexcE : TopPair.Hom.fst excE =
      TopCat.ofHom (ContinuousMap.subtypeVal (openCellPreimageSet p k i)) :=
    ConcreteCategory.hom_ext _ _ fun x ↦ TopPair.excisionMap_fst_apply _ _ x
  have hMapsExcW : Set.MapsTo (TopPair.Hom.fst excW) (Subtype.val ⁻¹' Kᶜ) Kᶜ := fun w hw ↦ by
    dsimp only [excW]; rw [TopPair.excisionMap_fst_apply]; exact hw
  let excWF : TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹'
        (Subtype.val ⁻¹' Kᶜ)) ⟶
      TopPair.ofSubset (CartesianMonoidalCategory.fst (diskTop.{0} k) F_j ⁻¹' Kᶜ) :=
    TopPair.ofSubsetMap (TopPair.Hom.fst excW ▷ F_j) fun z hz ↦ by
      change TopPair.Hom.fst excW z.1 ∈ Kᶜ; dsimp only [excW]
      rw [TopPair.excisionMap_fst_apply]; exact hz
  have hfacW_exc : excWF ≫ g_jPair = g_jW ≫ excE := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst (excWF ≫ g_jPair) =
        (TopCat.ofHom (ContinuousMap.subtypeVal W) ▷ F_j) ≫ g_j := by
      rw [TopPair.Hom.fst_comp]
      exact (congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst _ _)
        (TopPair.ofSubsetMap_fst _ _)).trans (congrArg (fun η ↦ (η ▷ F_j) ≫ g_j) hexcW)
    have hR : TopPair.Hom.fst (g_jW ≫ excE) =
        f_jW ≫ TopCat.ofHom (ContinuousMap.subtypeVal (openCellPreimageSet p k i)) := by
      rw [TopPair.Hom.fst_comp]; exact congrArg₂ CategoryStruct.comp hgjW_fst hexcE
    exact (hL.trans (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)).trans hR.symm
  have hlocal :
      TopCat.singularHomologyCrossRel (diskTop.{0} k) F_j Kᶜ Z Z k q (k + q) rfl ≫
        TopPair.singularHomologyMap g_jPair ZZ (k + q) ≫
        inv (TopPair.singularHomologyMap excE ZZ (k + q)) ≫
        TopPair.singularHomologyMap (openCellTriv Λ k i) ZZ (k + q) =
      ((inv (TopPair.singularHomologyMap excW Z k) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) Z k) ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{0} k) F_i (punctSub.{0} k) Z Z k q
          (k + q) rfl := by
    rw [← cancel_epi (TopPair.singularHomologyMap excW Z k ▷ _)]
    have hcrExc := TopCat.singularHomologyCrossRel_naturality (TopCat.of W) F_j
      (Subtype.val ⁻¹' Kᶜ) Z Z k q (k + q) rfl (TopPair.Hom.fst excW) hMapsExcW (𝟙 F_j)
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at hcrExc
    have hWexc_eq : TopPair.ofSubsetMap (B := Subtype.val ⁻¹' Kᶜ) (B' := Kᶜ)
        (TopPair.Hom.fst excW) hMapsExcW = excW :=
      TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _)
    have hmW : TopPair.ofSubsetMap (TopPair.Hom.fst excW ⊗ₘ 𝟙 F_j)
        (TopCat.mapsTo_tensorHom_preimage_fst _ (𝟙 F_j) hMapsExcW) = excWF :=
      TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans
        ((tensorHom_id _ _).trans (TopPair.ofSubsetMap_fst _ _).symm))
    have hcrExc' :
        (TopPair.singularHomologyMap excW Z k ▷ _) ≫
          TopCat.singularHomologyCrossRel (diskTop.{0} k) F_j Kᶜ Z Z k q (k + q) rfl =
        TopCat.singularHomologyCrossRel (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ) Z Z k q
            (k + q) rfl ≫
          TopPair.singularHomologyMap excWF ZZ (k + q) :=
      (congrArg (fun φ ↦ (TopPair.singularHomologyMap φ Z k ▷ _) ≫ _) hWexc_eq.symm).trans
        (hcrExc.trans (congrArg (fun φ ↦ _ ≫ TopPair.singularHomologyMap φ ZZ (k + q)) hmW))
    rw [reassoc_of% hcrExc', ← TopPair.singularHomologyMap_comp_assoc, hfacW_exc,
      TopPair.singularHomologyMap_comp_assoc, IsIso.hom_inv_id_assoc,
      ← TopPair.singularHomologyMap_comp, hskew', whiskerRight_comp_tensorHom_assoc,
      ← Category.assoc _ (inv _), IsIso.hom_inv_id, Category.id_comp]
  have hpairEq : ((cellTriv Λ k j ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j) ≫
      preimageSkeletonPairMap hcomm hg k) ≫ skelPairToComplFiber (p := p) k i =
      TopPair.ofSubsetMap (𝟙 (diskTop.{0} k) ⊗ₘ 𝟙 F_j)
        (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (diskTop.{0} k)) (𝟙 F_j) hSphK) ≫ g_jPair := by
    refine TopPair.hom_ext_of_fst _ ?_
    have hL : TopPair.Hom.fst (((cellTriv Λ k j ≫
        TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j) ≫
        preimageSkeletonPairMap hcomm hg k) ≫ skelPairToComplFiber (p := p) k i) = g_j := by
      rw [TopPair.Hom.fst_comp, skelPairToComplFiber_fst]
      change TopPair.Hom.fst _ ≫ 𝟙 _ = _
      rw [Category.comp_id]; dsimp only [g_j]; rw [Category.assoc]
    have hR : TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 (diskTop.{0} k) ⊗ₘ 𝟙 F_j)
        (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (diskTop.{0} k)) (𝟙 F_j) hSphK) ≫ g_jPair) =
        g_j := by
      rw [TopPair.Hom.fst_comp]
      exact (congrArg₂ CategoryStruct.comp (TopPair.ofSubsetMap_fst _ _)
        (TopPair.ofSubsetMap_fst _ _)).trans
          (by rw [tensorHom_id, id_whiskerRight]; exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    exact hL.trans hR.symm
  have hcrIncl := TopCat.singularHomologyCrossRel_naturality (diskTop.{0} k) F_j (sphereSub.{0} k)
    Z Z k q (k + q) rfl (𝟙 (diskTop.{0} k)) hSphK (𝟙 F_j)
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at hcrIncl
  have hlamExc : inv (TopPair.singularHomologyMap excE ZZ (k + q)) ≫
        (coeffLamPair ℤ _ (k + q)).hom =
      (coeffLamPair ℤ _ (k + q)).hom ≫ inv (TopPair.singularHomologyMap excE Z (k + q)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (coeffLamPair_hom_naturality ℤ _ (k + q)).symm
  have hsmul : (cwCellMapMatrixEntry hg k i j • (ballGenIso ℤ k).inv) ⊗ₘ Tji =
      (Z ◁ (cwCellMapMatrixEntry hg k i j • Tji)) ≫ ((ballGenIso ℤ k).inv ▷ _) := by
    rw [MonoidalCategory.tensorHom_def']
    change (tensorLeft Z).map Tji ≫
        (tensorRight _).map (cwCellMapMatrixEntry hg k i j • (ballGenIso ℤ k).inv) =
      (tensorLeft Z).map (cwCellMapMatrixEntry hg k i j • Tji) ≫
        (tensorRight _).map (ballGenIso ℤ k).inv
    rw [Functor.map_smul, Functor.map_smul, Linear.comp_smul, Linear.smul_comp]
  have hbase' : (((diskGenIso ℤ k).inv ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (diskTop.{0} k)) hSphK) Z k) ≫
      inv (TopPair.singularHomologyMap excW Z k)) ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) Z k =
      cwCellMapMatrixEntry hg k i j • (ballGenIso ℤ k).inv := by
    simpa only [Category.assoc] using hbase
  rw [cellSummand_def, probe_def, thetaDisk_hom, thetaBall_hom]; simp only [Category.assoc]
  rw [← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, hpairEq, TopPair.singularHomologyMap_comp_assoc,
    ← reassoc_of% (coeffLamPair_hom_naturality ℤ _ (k + q)),
    ← reassoc_of% (coeffLamPair_hom_naturality ℤ _ (k + q)), ← reassoc_of% hlamExc,
    ← coeffLamPair_hom_naturality, reassoc_of% hcrIncl.symm]
  have hloc' := congrArg (· ≫ (coeffLamPair ℤ _ (k + q)).hom) hlocal
  simp only [Category.assoc] at hloc'
  rw [hloc', whiskerRight_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc,
    ← Category.assoc (diskGenIso ℤ k).inv, ← Category.assoc ((diskGenIso ℤ k).inv ≫ _),
    hbase', hsmul, MonoidalCategory.leftUnitor_inv_naturality_assoc]
  rfl

private lemma topPair_ofInclusion_eqToHom_comm {E : TopCat.{0}}
    {A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : Set E}
    (φ : E ⟶ E) (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (h₁' : A₁' ⊆ B₁') (h₂' : A₂' ⊆ B₂')
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hA' : A₁' = A₂') (hB' : B₁' = B₂')
    (f : TopPair.ofInclusion h₁ ⟶ TopPair.ofInclusion h₁')
    (g : TopPair.ofInclusion h₂ ⟶ TopPair.ofInclusion h₂')
    (hf : ∀ x : TopCat.of B₁, (TopPair.Hom.fst f x).1 = φ x.1)
    (hg : ∀ x : TopCat.of B₂, (TopPair.Hom.fst g x).1 = φ x.1) :
    f ≫ eqToHom (by subst hA' hB'; rfl) = eqToHom (by subst hA hB; rfl) ≫ g := by
  subst hA hB hA' hB'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext ((hf x).trans (hg x).symm))

/-- Chain endomorphism on the `q`-th first-page row `serreFirstPageRow p ℤ q` induced by a
cellular fibration endomorphism `(φ, g)` (`\label{def:ss-spn-row-map}`). -/
def serreFirstPageRowMap {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ))) (q : ℕ) :
    serreFirstPageRow p ℤ q ⟶ serreFirstPageRow p ℤ q :=
  let hE := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let φSS := TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ) hE hE φ
    (mapsTo_preimageSkeleton_of_comm hcomm hg)
  { f := fun k ↦ (φSS.hom 2 le_rfl).f (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
    comm' := fun _ _ _ ↦ (φSS.hom 2 le_rfl).comm _ _ }

/-- **Equivariant First-Page Row Naturality** (`\label{thm:ss-spn-row-nat}`): for a Hurewicz
fibration `p : E ⟶ B` with lifting function `Λ` over a simply-connected CW complex `B`, the
chain isomorphism identifying `serreFirstPageRow p ℤ q` with `C_*(B; ℤ) ⊗_ℤ H_q(p⁻¹(b₀); ℤ)`
intertwines `serreFirstPageRowMap` with the tensor product of the cellular chain map and the
induced fibre homology endomorphism. -/
theorem serreFirstPageRowIso_naturality {E B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace B]
    {p : E ⟶ B} (Λ : TauCeti.LiftingFunction p.hom) (b₀ : B)
    {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ))) (q : ℕ) :
    let M := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (p.fiber b₀)
    let sq : CommSq φ p p g := CommSq.mk hcomm
    let ψF : M ⟶ M :=
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map (sq.fiberMap b₀) ≫
        (scFiberTransIso Λ ℤ (g b₀) b₀ q).hom
    let α := TauCeti.cellularChainComplexMap (univ : Set B) (univ : Set B) hg (ModuleCat.of ℤ ℤ)
    let e := serreFirstPageRowIsoCellularChainComplexOfLifting Λ ℤ b₀ q ≪≫
      (cellularChainComplexTensorIso (univ : Set B) ℤ M).symm
    serreFirstPageRowMap hcomm hg q ≫ e.hom =
      e.hom ≫ (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψF) (.down ℕ)).app
          (TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of ℤ ℤ))) := by
  intro M sq ψF α e; ext k : 1
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let eFull : (∐ fun _ : cell (univ : Set B) k ↦ M) ≅
      TauCeti.cellularChainGroup (univ : Set B) Z k ⊗ M :=
    (Limits.Sigma.mapIso fun _ ↦ (λ_ M).symm) ≪≫
      asIso (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z)) ≪≫
      whiskerRightIso (TauCeti.cellularChainGroupIso (univ : Set B) Z k).symm M
  have heFull_hom : eFull.hom = (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
      sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z) ≫
      ((TauCeti.cellularChainGroupIso (univ : Set B) Z k).inv ▷ M) := by
    have hmap : (Limits.Sigma.mapIso fun _ : cell (univ : Set B) k ↦ (λ_ M).symm).hom =
        Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv :=
      Sigma.hom_ext _ _ fun _ ↦ by simp
    dsimp only [eFull]
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, whiskerRightIso_hom, hmap]
  have heFull_inv : eFull.inv = ((TauCeti.cellularChainGroupIso (univ : Set B) Z k).hom ▷ M) ≫
      inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z)) ≫
      (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).hom) := by
    have hmap : (Limits.Sigma.mapIso fun _ : cell (univ : Set B) k ↦ (λ_ M).symm).inv =
        Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).hom :=
      Sigma.hom_ext _ _ fun _ ↦ by simp
    dsimp only [eFull]
    simp only [Iso.trans_inv, Iso.symm_inv, asIso_inv, whiskerRightIso_inv, Category.assoc, hmap]
  have he_f : e.hom.f k = (serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫
      (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom ≫
      eqToHom (congrArg (tensorRight M).obj
        (TauCeti.cellularChainComplex_X (univ : Set B) Z k).symm) := by
    have hcancel : e.hom.f k = (serreFirstPageXIsoPreimagePair p ℤ k q ≪≫
        (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).symm ≪≫ eFull ≪≫
        eqToIso (congrArg (tensorRight M).obj
          (TauCeti.cellularChainComplex_X (univ : Set B) Z k).symm)).hom := by
      change ((HomologicalComplex.Hom.isoOfComponents _ _ ≪≫
        cellularChainComplexTensorIso (univ : Set B) ℤ M) ≪≫
        (cellularChainComplexTensorIso (univ : Set B) ℤ M).symm).hom.f k = _
      rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      simp only [HomologicalComplex.Hom.isoOfComponents_hom_f, Iso.trans_hom, Iso.symm_hom,
        asIso_hom, whiskerRightIso_hom, eqToIso.hom, eFull, Category.assoc]
      rfl
    rw [hcancel]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  have h1st : (serreFirstPageRowMap hcomm hg q).f k ≫
      (serreFirstPageXIsoPreimagePair p ℤ k q).hom =
      (serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫
      TopPair.singularHomologyMap (preimageSkeletonPairMap hcomm hg k) Z (k + q) := by
    let hE := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
    have hnat := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality
      Z hE hE φ (mapsTo_preimageSkeleton_of_comm hcomm hg)
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
      (-(k + q : ℕ)) (by omega) (k + q) rfl
    have hpairEq := topPair_ofInclusion_eqToHom_comm φ
      (hE (Int.le_add_one le_rfl : ((k : ℤ) - 1) ≤ ((k : ℤ) - 1) + 1))
      (Set.preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k))
      (hE (Int.le_add_one le_rfl : ((k : ℤ) - 1) ≤ ((k : ℤ) - 1) + 1))
      (Set.preimage_mono (f := p) (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k))
      (by rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) - 1 + 1).toNat = k by omega])
      (by rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) - 1 + 1 + 1).toNat = k + 1 by omega])
      (by rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) - 1 + 1).toNat = k by omega])
      (by rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) - 1 + 1 + 1).toNat = k + 1 by omega])
      (TauCeti.filteredSpaceStepMap hE hE φ (mapsTo_preimageSkeleton_of_comm hcomm hg)
        (Int.le_add_one le_rfl))
      (preimageSkeletonPairMap hcomm hg k)
      (fun x ↦ TauCeti.filteredSpaceStepMap_fst_apply hE hE φ _ _ x) (fun _ ↦ rfl)
    have hhm := congrArg (fun m ↦ TopPair.singularHomologyMap m Z (k + q)) hpairEq
    have heqH : ∀ {P₁ P₂ : TopPair.{0}} (h : P₁ = P₂),
        TopPair.singularHomologyMap (eqToHom h) Z (k + q) =
          eqToHom (congrArg (fun P : TopPair.{0} ↦ P.singularHomology Z (k + q)) h) := by
      rintro P _ rfl; simp
    rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp, heqH] at hhm
    have hhm' : TopPair.singularHomologyMap (TauCeti.filteredSpaceStepMap hE hE φ
        (mapsTo_preimageSkeleton_of_comm hcomm hg) (Int.le_add_one le_rfl)) Z (k + q) ≫
        eqToHom (congrArg (fun P : TopPair.{0} ↦ P.singularHomology Z (k + q))
          (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
            (p := p) k ((k : ℤ) - 1) rfl)) =
        eqToHom (congrArg (fun P : TopPair.{0} ↦ P.singularHomology Z (k + q))
          (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
            (p := p) k ((k : ℤ) - 1) rfl)) ≫
        TopPair.singularHomologyMap (preimageSkeletonPairMap hcomm hg k) Z (k + q) := by
      simpa only [heqH] using hhm
    change (serreFirstPageRowMap hcomm hg q).f k ≫
      (eqToIso (serreFirstPageRow_X p ℤ q k) ≪≫
        TauCeti.filteredSpaceSpectralSequenceFirstPageXIso Z hE
          (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
          (-(k + q : ℕ)) (by omega) (k + q) rfl ≪≫
        eqToIso _).hom =
      (eqToIso (serreFirstPageRow_X p ℤ q k) ≪≫
        TauCeti.filteredSpaceSpectralSequenceFirstPageXIso Z hE
          (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
          (-(k + q : ℕ)) (by omega) (k + q) rfl ≪≫
        eqToIso _).hom ≫
      TopPair.singularHomologyMap (preimageSkeletonPairMap hcomm hg k) Z (k + q)
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    change ((TauCeti.filteredSpaceSpectralSequenceMap Z hE hE φ
        (mapsTo_preimageSkeleton_of_comm hcomm hg)).hom 2 le_rfl).f _ ≫
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso Z hE
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
        (-(k + q : ℕ)) (by omega) (k + q) rfl).hom ≫ eqToHom _ =
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso Z hE
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
        (-(k + q : ℕ)) (by omega) (k + q) rfl).hom ≫ eqToHom _ ≫
      TopPair.singularHomologyMap (preimageSkeletonPairMap hcomm hg k) Z (k + q)
    rw [reassoc_of% hnat, hhm']
  have hmid :
      TopPair.singularHomologyMap (preimageSkeletonPairMap hcomm hg k) Z (k + q) ≫
        (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom =
      (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom ≫
        (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg Z k ⊗ₘ ψF) := by
    refine (cancel_mono eFull.inv).1 <| (cancel_epi (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).hom).1 ?_
    refine Sigma.hom_ext _ _ fun j ↦
      coprod_hom_ext_of_cellCoprodProj (univ : Set B) ℤ M k fun i ↦ ?_
    have hL : Sigma.ι (fun _ : cell (univ : Set B) k ↦ M) j ≫
        ((preimageSkeletonIsoCoprod Λ ℤ b₀ k q).hom ≫ (TopPair.singularHomologyMap
          (preimageSkeletonPairMap hcomm hg k) Z (k + q) ≫
          (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom) ≫ eFull.inv) ≫
        cellCoprodProj (univ : Set B) ℤ M k i = cwCellMapMatrixEntry hg k i j • ψF := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (Sigma.ι _ j), iota_preimageSkeletonIsoCoprod_hom, Category.assoc,
        preimageSkeletonIsoCoprod_inv_comp_cellCoprodProj Λ ℤ b₀ k q i,
        ← Category.assoc (cellSummand Λ ℤ k q j), ← Category.assoc (cellSummand Λ ℤ k q j ≫ _),
        Category.assoc (cellSummand Λ ℤ k q j),
        cellSummand_comp_preimageSkeletonPairMap_comp_probe Λ hcomm hg k q j i]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.hom_inv_id_assoc]
      congr 1; let γ := (PathConnectedSpace.joined b₀ (map k j 0)).somePath
      have htrans : (scFiberTransIso Λ ℤ ((TopCat.Hom.hom g) b₀)
            ((TopCat.Hom.hom g) (map k j 0)) q).hom ≫
          (scFiberTransIso Λ ℤ (g (map k j 0)) (map k i 0) q).hom =
          (scFiberTransIso Λ ℤ (g b₀) (map k i 0) q).hom :=
        scFiberTransIso_trans Λ ℤ (g b₀) (g (map k j 0)) (map k i 0) q
      rw [← fiberHomologyTransport_eq_scFiberTransIso Λ ℤ b₀ (map k j 0) q γ,
        TauCeti.TopCat.fiberHomologyTransport_naturality_assoc
          (serreFibrations_of_liftingFunction Λ) Z q sq
          (serreFibrations_of_liftingFunction Λ) γ,
        fiberHomologyTransport_eq_scFiberTransIso Λ ℤ _ _ q (γ.map g.hom.continuous),
        reassoc_of% htrans, ← scFiberTransIso_trans Λ ℤ (g b₀) b₀ (map k i 0) q,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hR : Sigma.ι (fun _ : cell (univ : Set B) k ↦ M) j ≫
        ((preimageSkeletonIsoCoprod Λ ℤ b₀ k q).hom ≫ ((preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫
          eFull.hom ≫ (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg
            Z k ⊗ₘ ψF)) ≫ eFull.inv) ≫
        cellCoprodProj (univ : Set B) ℤ M k i = cwCellMapMatrixEntry hg k i j • ψF := by
      rw [heFull_hom, heFull_inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_map_assoc]
      have hsc : Sigma.ι (fun _ : cell (univ : Set B) k ↦ (𝟙_ (ModuleCat.{0} ℤ) ⊗ M)) j ≫
          sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z) =
          Sigma.ι (fun _ : cell (univ : Set B) k ↦ Z) j ▷ M :=
        ι_comp_sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z) j
      rw [reassoc_of% hsc, ← comp_whiskerRight_assoc, tensorHom_def, Category.assoc]
      have hcommR : (TauCeti.cellularChainGroup (univ : Set B) Z k ◁ ψF) ≫
          ((TauCeti.cellularChainGroupIso (univ : Set B) Z k).hom ▷ M) ≫
          inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z)) ≫
          (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).hom) ≫
          cellCoprodProj (univ : Set B) ℤ M k i =
        ((TauCeti.cellularChainGroupIso (univ : Set B) Z k).hom ▷ M) ≫
          inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ Z)) ≫
          (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).hom) ≫
          cellCoprodProj (univ : Set B) ℤ M k i ≫ ψF := by
        dsimp only [Z]
        have hproj := sigmaComparison_inv_proj (B := B) M k i
        simp only [Category.assoc] at hproj ⊢
        rw [whisker_exchange_assoc, hproj, reassoc_of% hproj, whisker_exchange_assoc]
        exact congrArg (_ ≫ _ ≫ ·) (MonoidalCategory.leftUnitor_naturality ψF)
      rw [hcommR]
      have hentry := cellularChainGroupMap_tensorRight_entry hg M k j i
      simp only [Category.assoc] at hentry ⊢
      rw [reassoc_of% hentry, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id_assoc]
    exact hL.trans hR.symm
  simp only [HomologicalComplex.comp_f, he_f]
  rw [← Category.assoc, h1st, Category.assoc, Category.assoc, reassoc_of% hmid]
  simp only [Category.assoc]
  refine congrArg ((serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫
    (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom ≫ ·) ?_
  change (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hg Z k ⊗ₘ ψF) ≫
    eqToHom (congrArg (tensorRight M).obj
      (TauCeti.cellularChainComplex_X (univ : Set B) Z k).symm) =
    eqToHom (congrArg (tensorRight M).obj
      (TauCeti.cellularChainComplex_X (univ : Set B) Z k).symm) ≫
    (α.f k ▷ M) ≫ (_ ◁ ψF)
  rw [tensorHom_def, Category.assoc, TauCeti.cellularChainComplexMap_f, comp_whiskerRight,
    comp_whiskerRight, Category.assoc, Category.assoc]
  have heqR : ∀ {X Y : ModuleCat.{0} ℤ} (h : X = Y),
      (X ◁ ψF) ≫ eqToHom (congrArg (tensorRight M).obj h) =
        eqToHom (congrArg (tensorRight M).obj h) ≫ (Y ◁ ψF) := by rintro X _ rfl; simp
  have heqW : ∀ {X Y : ModuleCat.{0} ℤ} (h : X = Y),
      eqToHom h ▷ M = eqToHom (congrArg (tensorRight M).obj h) := by rintro X _ rfl; simp
  rw [heqW (TauCeti.cellularChainComplex_X (univ : Set B) Z k),
    heqW (TauCeti.cellularChainComplex_X (univ : Set B) Z k).symm,
    ← heqR (TauCeti.cellularChainComplex_X (univ : Set B) Z k).symm,
    ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **Equivariant First-Page Row Homology to `E²`-Page Naturality**
(`\label{thm:ss-spn-page2-nat}`): the isomorphism `serreFirstPageRowHomologyIsoSecondPage`
intertwines homology of `serreFirstPageRowMap` with the `E²`-page endomorphism induced by
`(φ, g)`. -/
theorem serreFirstPageRowHomologyIsoSecondPage_naturality
    {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} {φ : E ⟶ E} {g : B ⟶ B} (hcomm : φ ≫ p = p ≫ g)
    (hg : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (g.hom.restrictPreimage univ))) (q k : ℕ) :
    let hE := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
    let φSS := TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ) hE hE φ
      (mapsTo_preimageSkeleton_of_comm hcomm hg)
    homologyMap (serreFirstPageRowMap hcomm hg q) k ≫
      (serreFirstPageRowHomologyIsoSecondPage p ℤ q k).hom =
    (serreFirstPageRowHomologyIsoSecondPage p ℤ q k).hom ≫
      (φSS.hom 3 (by omega)).f (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) := by
  intro hE φSS
  let SE := TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ
  let pq : ℤ × ℤ := (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
  have hcomm23 := φSS.comm 2 3 pq rfl le_rfl
  cases k with
  | zero =>
    let S_row := (serreFirstPageRow p ℤ q).sc 0; let S_E := (SE.page 2).sc pq
    let f_row : S_row ⟶ S_row :=
      (HomologicalComplex.shortComplexFunctor _ _ 0).map (serreFirstPageRowMap hcomm hg q)
    let f_E : S_E ⟶ S_E := (HomologicalComplex.shortComplexFunctor _ _ pq).map (φSS.hom 2 le_rfl)
    have hcomm_π : ∀ (S : ShortComplex (ModuleCat.{0} ℤ)) (hgS : S.g = 0) (ψ : S ⟶ S),
        (shortComplexHomologyIsoCokernel S hgS).hom ≫
          cokernel.desc S.f (ψ.τ₂ ≫ cokernel.π S.f)
            (by rw [← Category.assoc, ← ψ.comm₁₂, Category.assoc, cokernel.condition,
              Limits.comp_zero]) =
        ShortComplex.homologyMap ψ ≫ (shortComplexHomologyIsoCokernel S hgS).hom := fun S hgS ψ ↦ by
      refine (cancel_epi S.homologyπ).1 ?_
      have h1 : S.homologyπ ≫ (shortComplexHomologyIsoCokernel S hgS).hom =
          S.iCycles ≫ cokernel.π S.f := by
        let h := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel S
        have h2 : (shortComplexHomologyIsoCokernel S hgS).hom = h.homologyIso.hom ≫ h.ι := by
          change S.homologyIsoKernelDesc.hom ≫ (kernelIsoOfEq _).hom ≫ kernelZeroIsoSource.hom = _
          rw [kernelZeroIsoSource_hom, kernelIsoOfEq_hom_comp_ι]; rfl
        have hp : S.pOpcycles ≫ h.opcyclesIso.hom = cokernel.π S.f := by
          rw [← h.p_comp_opcyclesIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
        rw [h2, h.homologyIso_hom_comp_ι, S.homology_π_ι_assoc, hp]
      rw [← Category.assoc, h1, Category.assoc, cokernel.π_desc, ← Category.assoc,
        ShortComplex.homologyπ_naturality_assoc, h1, ← Category.assoc, ShortComplex.cyclesMap_i,
        Category.assoc]
    have hprevR : (ComplexShape.down ℕ).prev 0 = 1 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    have hprevE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq = (1 - (q : ℤ) - 2, 0) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev_eq' (by simp [pq, ComplexShape.up'])
    have hX1 : S_row.X₁ = S_E.X₁ := by
      change (serreFirstPageRow p ℤ q).X ((ComplexShape.down ℕ).prev 0) =
        (SE.page 2).X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq)
      rw [hprevR, hprevE, serreFirstPageRow_X]; congr 1
    have hcomm0 : eqToHom hX1 ≫ S_E.f = S_row.f ≫ eqToHom (serreFirstPageRow_X p ℤ q 0) := by
      change eqToHom hX1 ≫ (SE.page 2).d ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq) pq =
        (serreFirstPageRow p ℤ q).d ((ComplexShape.down ℕ).prev 0) 0 ≫
          eqToHom (serreFirstPageRow_X p ℤ q 0)
      have hp1 : (1 - (q : ℤ) - 2 * ((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ) - 1) = (1 - (q : ℤ) - 2, 0) := by
        ext <;> simp
      have hp0 : (1 - (q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) - 1) = pq := by
        ext <;> simp [pq]
      rw [complex_d_congr (SE.page 2) hprevE rfl,
        complex_d_congr (serreFirstPageRow p ℤ q) hprevR rfl,
        serreFirstPageRow_d, complex_d_congr (SE.page 2) hp1 hp0]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
      rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans]
    have hcond0 : S_row.f ≫ eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f = 0 := by
      rw [← Category.assoc, ← hcomm0, Category.assoc, cokernel.condition, Limits.comp_zero]
    have hEqCok :
        cokernel.desc S_row.f (f_row.τ₂ ≫ cokernel.π S_row.f)
          (by rw [← Category.assoc, ← f_row.comm₁₂, Category.assoc, cokernel.condition,
            Limits.comp_zero]) ≫
        cokernel.desc S_row.f (eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f) hcond0 =
        cokernel.desc S_row.f (eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f) hcond0 ≫
        cokernel.desc S_E.f (f_E.τ₂ ≫ cokernel.π S_E.f)
          (by rw [← Category.assoc, ← f_E.comm₁₂, Category.assoc, cokernel.condition,
            Limits.comp_zero]) := by
      refine coequalizer.hom_ext ?_
      simp only [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]; rfl
    have hgR : S_row.g = 0 := (serreFirstPageRow p ℤ q).shape 0 _ (fun h ↦ by
      change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega)
    have hnextE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq = (3 - (q : ℤ), -2) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next_eq' (by simp [pq, ComplexShape.up']; omega)
    have hgE : S_E.g = 0 := by
      have hz : IsZero ((SE.page 2).X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq)) := by
        rw [hnextE]
        exact isZero_serreSpectralSequence_page_two_X_of_snd_lt_neg_one p ℤ (3 - (q : ℤ), -2)
          (by omega)
      exact hz.eq_of_tgt _ _
    change ShortComplex.homologyMap f_row ≫ ((shortComplexHomologyIsoCokernel S_row hgR).hom ≫
      cokernel.desc S_row.f (eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f) hcond0 ≫
      (shortComplexHomologyIsoCokernel S_E hgE).inv) ≫ (SE.iso 2 3 pq rfl le_rfl).hom =
      ((shortComplexHomologyIsoCokernel S_row hgR).hom ≫
      cokernel.desc S_row.f (eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f) hcond0 ≫
      (shortComplexHomologyIsoCokernel S_E hgE).inv) ≫ (SE.iso 2 3 pq rfl le_rfl).hom ≫
      (φSS.hom 3 (by omega)).f pq
    rw [← hcomm23, ← Category.assoc _ (HomologicalComplex.homologyMap _ _),
      ← Category.assoc (ShortComplex.homologyMap _)]
    congr 1
    change ShortComplex.homologyMap f_row ≫
        ((shortComplexHomologyIsoCokernel S_row hgR).hom ≫
        cokernel.desc S_row.f (eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f) hcond0 ≫
        (shortComplexHomologyIsoCokernel S_E hgE).inv) =
      ((shortComplexHomologyIsoCokernel S_row hgR).hom ≫
        cokernel.desc S_row.f (eqToHom (serreFirstPageRow_X p ℤ q 0) ≫ cokernel.π S_E.f) hcond0 ≫
        (shortComplexHomologyIsoCokernel S_E hgE).inv) ≫ ShortComplex.homologyMap f_E
    rw [← cancel_mono (shortComplexHomologyIsoCokernel S_E hgE).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← reassoc_of% (hcomm_π S_row hgR f_row), ← hcomm_π S_E hgE f_E, Iso.inv_hom_id_assoc,
      hEqCok]
  | succ m =>
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ ≫
        (SE.iso 2 3 pq rfl le_rfl).hom =
      (ShortComplex.homologyMap _ ≫ (SE.iso 2 3 pq rfl le_rfl).hom) ≫
        (φSS.hom 3 (by omega)).f pq
    rw [Category.assoc, ← hcomm23, ← Category.assoc _ (ShortComplex.homologyMap _),
      ← Category.assoc (ShortComplex.homologyMap _)]
    congr 1
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ =
      ShortComplex.homologyMap _ ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ pq).map
          (φSS.hom 2 le_rfl))
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    have hidx : ∀ (i : ℕ) (j : ℤ × ℤ) (_ : (1 - (q : ℤ) - 2 * (i : ℤ), (i : ℤ) - 1) = j)
        (hX : (serreFirstPageRow p ℤ q).X i = (SE.page 2).X j),
        (serreFirstPageRowMap hcomm hg q).f i ≫ eqToHom hX =
          eqToHom hX ≫ (φSS.hom 2 le_rfl).f j := by
      rintro i _ rfl hX
      change (φSS.hom 2 le_rfl).f (1 - (q : ℤ) - 2 * (i : ℤ), (i : ℤ) - 1) ≫ 𝟙 _ =
        𝟙 _ ≫ (φSS.hom 2 le_rfl).f (1 - (q : ℤ) - 2 * (i : ℤ), (i : ℤ) - 1)
      rw [Category.comp_id, Category.id_comp]
    have hprevR : (ComplexShape.down ℕ).prev (m + 1) = m + 2 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)
    have hnextR : (ComplexShape.down ℕ).next (m + 1) = m :=
      (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)
    have hprevE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq =
        (1 - (q : ℤ) - 2 * ((m + 2 : ℕ) : ℤ), ((m + 2 : ℕ) : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev_eq' (by simp [pq, ComplexShape.up']; omega)
    have hnextE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq =
        (1 - (q : ℤ) - 2 * (m : ℤ), (m : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next_eq' (by simp [pq, ComplexShape.up']; omega)
    have hEq1 : (1 - (q : ℤ) - 2 * (((ComplexShape.down ℕ).prev (m + 1) : ℕ) : ℤ),
        (((ComplexShape.down ℕ).prev (m + 1) : ℕ) : ℤ) - 1) =
        (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq := by rw [hprevR, hprevE]
    have hEq3 : (1 - (q : ℤ) - 2 * (((ComplexShape.down ℕ).next (m + 1) : ℕ) : ℤ),
        (((ComplexShape.down ℕ).next (m + 1) : ℕ) : ℤ) - 1) =
        (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq := by rw [hnextR, hnextE]
    apply ShortComplex.Hom.ext
    · exact hidx _ _ hEq1 (by rw [hprevR, hprevE, serreFirstPageRow_X])
    · exact hidx _ _ rfl (serreFirstPageRow_X p ℤ q (m + 1))
    · exact hidx _ _ hEq3 (by rw [hnextR, hnextE, serreFirstPageRow_X])

end PaperLib.AlgebraicTopology.SpectralSequence.SerrePageNaturality

end
