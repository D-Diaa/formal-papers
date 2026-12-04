module

public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary

import TauCeti.AlgebraicTopology.Cellular.Incidence
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.CWComplex.Abstract.Trans
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.Covering.Convex

/-!
# Dyer's Single-3-Cell Attachment Construction

This module formalizes Dyer's single-$3$-cell attachment construction (`[Ha00, Theorem 3.5]`) and
the Euler-characteristic obstruction to homotopy equivalence with a finite $2$-complex.

Given a finite path-connected Hausdorff $2$-dimensional CW complex $Y$ with basepoint $y_0$ and a
split-unimodular cellular $2$-cycle
$$e_2' : \mathbb{Z}[\pi_1(Y, y_0)] \longrightarrow C_2(\widetilde Y; \mathbb{Z})$$
(that is, $e_2'$ is a split monomorphism in $\mathrm{Rep}_{\mathbb{Z}}(\pi_1(Y, y_0))$ satisfying
$e_2' \circ \partial_2 = 0$), Hurewicz's theorem on the simply connected universal cover
$\widetilde Y$ represents the generator of $e_2'$ by a continuous map
$\widetilde\varphi : S^2 \to \widetilde Y$. Attaching a single $3$-cell to $Y$ along the
composite $\varphi = p \circ \widetilde\varphi : S^2 \to Y$ yields a finite path-connected
Hausdorff $3$-dimensional CW complex $X = Y \cup_\varphi D^3$ such that:

* $\pi_1(X, i(y_0)) \simeq^* \pi_1(Y, y_0)$,
* $\chi(X) = \chi(Y) - 1$, and
* $X$ is a Wall D2 complex (`TauCeti.IsD2Complex X`), because the boundary
  $\partial_3 : C_3(\widetilde X; \mathbb{Z}) \to C_2(\widetilde X; \mathbb{Z})$ coincides with the
  split monomorphism $e_2'$ under the $\pi_1$-equivariant identification of $2$-skeleta.

Combined with homotopy invariance of $\pi_1$ and $\chi$, if every finite path-connected
$2$-complex $Z$ with $\pi_1(Z) \simeq^* \pi_1(X)$ satisfies $\chi(X) < \chi(Z)$, then $X$ is not
homotopy equivalent to any finite $2$-complex.

## Main declarations

* `TauCeti.dyerAttachingMapLift`, `TauCeti.dyerAttachingMap`, `TauCeti.dyerThreeComplex`,
  `TauCeti.dyerThreeComplex_def`, `TauCeti.dyerIncl`: the lifted sphere map
  $\widetilde\varphi : S^2 \to \widetilde Y$, its projection $\varphi : S^2 \to Y$, the
  single-$3$-cell attachment $Y \cup_\varphi D^3$, and the canonical inclusion
  $Y \hookrightarrow X$.
* `TauCeti.cwComplexDyerThreeComplex`, `TauCeti.finite_cwComplexDyerThreeComplex`,
  `TauCeti.pathConnectedSpace_dyerThreeComplex`,
  `TauCeti.isEmpty_cell_dyerThreeComplex_of_four_le`,
  `TauCeti.card_cell_dyerThreeComplex_of_lt_three`, `TauCeti.card_cell_dyerThreeComplex_three`:
  CW structure, finiteness, path-connectedness, dimension bound $\le 3$, and exact cell counts of
  `TauCeti.dyerThreeComplex`.
* `TauCeti.dyerFundamentalGroupMulEquiv`, `TauCeti.cwEulerChar_dyerThreeComplex`,
  `TauCeti.isD2Complex_dyerThreeComplex`: fundamental group isomorphism, Euler characteristic drop
  $\chi(X) = \chi(Y) - 1$, and Wall D2 complex property.
* `TauCeti.freePUnitIsoLeftRegular`, `TauCeti.dyerFreePUnitHom`, `TauCeti.dyerFreePUnitHom_def`,
  `TauCeti.dyerFreePUnitHom_apply_single`, `TauCeti.dyerFreePUnitHom_comp_d_eq_zero`,
  `TauCeti.isSplitMono_dyerFreePUnitHom`, `TauCeti.exists_dyerThreeComplex_of_splitTwoCycle`,
  `TauCeti.exists_dyerThreeComplex_of_leftRegular`: convenience bridges from a cellular $2$-cycle
  with a splitting functional $s : C_2(\widetilde Y) \to \mathbb{Z}[\pi_1(Y, y_0)]$ or a split
  monomorphism $\mathbb{Z}[\pi_1(Y, y_0)] \to C_2(\widetilde Y)$ to Dyer's D2 $3$-complex.
* `TauCeti.isEmpty_homotopyEquiv_twoComplex_of_cwEulerChar_lt`: Euler-characteristic obstruction to
  homotopy equivalence with any finite Hausdorff $2$-complex.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits Metric Set Topology
  Topology.RelCWComplex
open scoped ContinuousMap

namespace TauCeti

section DyerConstruction

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CWComplex (@univ Y)]
  [RelCWComplex.Finite (@univ Y)] [PathConnectedSpace Y]
  (y₀ : Y) (hdimY : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Y) n))
  (e₂' : Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1} ⟶
    (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2)

/-- The canonical basis element $1 \in \mathbb{Z}[\pi_1(Y, y_0)]$ of
`Rep.free ℤ (π₁(Y, y₀)) PUnit`, mapped into $C_2(\widetilde Y; \mathbb{Z})$ by `e₂'`. -/
private def dyerCycleElement :
    (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 :=
  e₂'.hom (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1))

private lemma dyerCycleElement_d_eq_zero
    (hcycle : e₂' ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0) :
    (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 (dyerCycleElement y₀ e₂') = 0 := by
  have h := congrArg (fun f ↦ f.hom (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1))) hcycle
  simpa [dyerCycleElement] using h

variable (hcycle : e₂' ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0)

/-- The singular homology class in $H_2(\widetilde Y; \mathbb{Z})$ corresponding to the cellular
$2$-cycle `dyerCycleElement y₀ e₂'`. -/
private def dyerSingularClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover y₀)) := by
  let hG := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional y₀
  let C' : Set (UniversalCover y₀) :=
    (UniversalCover.proj : UniversalCover y₀ → Y) ⁻¹' univ
  let _ : CWComplex C' := cwComplexPreimage (univ : Set Y) hG.isCoveringMap
  have _ : T2Space (UniversalCover y₀) := hG.isCoveringMap.t2Space
  let K := ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
    (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (universalCoverCellularChainComplexRep Y y₀ ℤ)
  let z : K.X 2 := dyerCycleElement y₀ e₂'
  have hz : K.d 2 1 z = 0 := dyerCycleElement_d_eq_zero y₀ e₂' hcycle
  let c : K.cycles 2 :=
    (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv.hom
      ((K.sc' 3 2 1).moduleCatCyclesIso.inv.hom ⟨z, hz⟩)
  exact (universalCoverCellularSingularHomologyIso Y y₀ ℤ 2).hom ((K.homologyπ 2).hom c)

omit [RelCWComplex.Finite (@univ Y)] [PathConnectedSpace Y] in
private lemma universalCover_subsingleton_homotopyGroup_lt_two
    [RelCWComplex.FiniteDimensional (@univ Y)] :
    ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) (UniversalCover y₀)
      (UniversalCover.basepointLift y₀)) := by
  have _ : SimplyConnectedSpace (UniversalCover y₀) := UniversalCover.simplyConnectedSpace y₀
  intro k hk
  interval_cases k
  · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  · exact (HomotopyGroup.pi1EquivFundamentalGroup (X := UniversalCover y₀)
      (x := UniversalCover.basepointLift y₀)).subsingleton

/-- A generalized $2$-loop in $\widetilde Y$ whose attaching sphere carries `dyerSingularClass`
in $H_2(\widetilde Y; \mathbb{Z})$ on the nose. -/
private def dyerGenLoop :
    GenLoop (Fin 2) (UniversalCover y₀) (UniversalCover.basepointLift y₀) := by
  let hε := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz 1
  let ε : ℤˣ := hε.choose
  let hsc := universalCover_subsingleton_homotopyGroup_lt_two y₀
  let α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover y₀)) :=
    ((ε⁻¹ : ℤˣ) : ℤ) • dyerSingularClass y₀ e₂' hcycle
  let g := Additive.toMul ((HomotopyGroup.hurewiczAddEquiv hsc).symm α)
  exact Quotient.out g

private lemma singularHomologyMap_dyerGenLoop :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (GenLoop.diskBoundaryMap (dyerGenLoop y₀ e₂' hcycle))).hom
      ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) 2).app (TopCat.diskBoundary.{0} 3)
        ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 2).inv 1)) =
      dyerSingularClass y₀ e₂' hcycle := by
  let hε := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz 1
  let ε : ℤˣ := hε.choose
  have hspec := hε.choose_spec (TopCat.of (UniversalCover y₀))
    (UniversalCover.basepointLift y₀) (dyerGenLoop y₀ e₂' hcycle)
  rw [hspec]
  let hsc := universalCover_subsingleton_homotopyGroup_lt_two y₀
  let α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover y₀)) :=
    ((ε⁻¹ : ℤˣ) : ℤ) • dyerSingularClass y₀ e₂' hcycle
  have hout : (⟦dyerGenLoop y₀ e₂' hcycle⟧ :
      HomotopyGroup (Fin 2) (UniversalCover y₀) (UniversalCover.basepointLift y₀)) =
      Additive.toMul ((HomotopyGroup.hurewiczAddEquiv hsc).symm α) :=
    Quotient.out_eq _
  have hhur :
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (dyerGenLoop y₀ e₂' hcycle)).hom 1 = α := by
    have h1 := HomotopyGroup.hurewiczAddEquiv_apply hsc
      ((HomotopyGroup.hurewiczAddEquiv hsc).symm α)
    rw [AddEquiv.apply_symm_apply] at h1
    refine (congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : ℤ))
      (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) 1 (dyerGenLoop y₀ e₂' hcycle)).symm).trans ?_
    rw [hout, ← HomotopyGroup.hurewiczHom_apply]
    exact h1.symm
  rw [hhur]
  change (ε : ℤ) • ((ε⁻¹ : ℤˣ) : ℤ) • dyerSingularClass y₀ e₂' hcycle =
    dyerSingularClass y₀ e₂' hcycle
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- The lifted attaching map $\widetilde\varphi : S^2 \to \widetilde Y$ of Dyer's single $3$-cell,
whose induced map on $H_2(-; \mathbb{Z})$ sends $[S^2]$ to the cycle class of `e₂'(1)`. -/
def dyerAttachingMapLift :
    TopCat.diskBoundary.{0} 3 ⟶ TopCat.of (UniversalCover y₀) :=
  GenLoop.diskBoundaryMap (dyerGenLoop y₀ e₂' hcycle)

/-- Attaching map $\varphi = p \circ \widetilde\varphi : S^2 \to Y$ of Dyer's single $3$-cell. -/
def dyerAttachingMap :
    TopCat.diskBoundary.{0} 3 ⟶ TopCat.of Y :=
  dyerAttachingMapLift y₀ e₂' hcycle ≫
    TopCat.ofHom ⟨UniversalCover.proj, UniversalCover.continuous_proj y₀⟩

/-- **Dyer's single-$3$-cell attachment** $Y \cup_\varphi D^3$ along a split-unimodular cellular
$2$-cycle `e₂'`. -/
def dyerThreeComplex : Type :=
  cellAttachment (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)

/-- Defining equation of `TauCeti.dyerThreeComplex`. -/
theorem dyerThreeComplex_def :
    dyerThreeComplex y₀ e₂' hcycle =
      cellAttachment (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle) := (rfl)

instance instTopologicalSpaceDyerThreeComplex :
    TopologicalSpace (dyerThreeComplex y₀ e₂' hcycle) :=
  inferInstanceAs (TopologicalSpace
    (cellAttachment (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)))

instance instT2SpaceDyerThreeComplex :
    T2Space (dyerThreeComplex y₀ e₂' hcycle) :=
  inferInstanceAs (T2Space
    (cellAttachment (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)))

/-- The inclusion $Y \hookrightarrow Y \cup_\varphi D^3$ into Dyer's $3$-complex. -/
def dyerIncl :
    TopCat.of Y ⟶ TopCat.of (dyerThreeComplex y₀ e₂' hcycle) :=
  cellAttachmentIncl (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)

/-- The canonical CW complex structure on `TauCeti.dyerThreeComplex`, obtained by attaching one
$3$-cell to the finite $2$-complex `Y`. -/
@[instance_reducible]
def cwComplexDyerThreeComplex :
    CWComplex (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) :=
  (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
    ).toRelativeCWComplex.cwComplexTrans (N := 3)
    (fun _ hm ↦ hdimY hm)
    (fun _ hm ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _)

/-- Equivalence identifying the $m$-cells of `dyerThreeComplex` with the $m$-cells of `Y` plus the
single attached $3$-cell in dimension $3$. -/
private def dyerCellEquiv (m : ℕ) :
    @cell _ _ (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) ∅
        (cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle).instRelCWComplex m ≃
      cell (univ : Set Y) m ⊕
        ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
          ).toRelativeCWComplex.attachCells m (not_isMax m)).ι :=
  (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
    ).toRelativeCWComplex.cwComplexTransCellEquiv (N := 3)
    (fun _ hm ↦ hdimY hm)
    (fun _ hm ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _) m

/-- `dyerThreeComplex` has no cells in dimensions $\ge 4$. -/
theorem isEmpty_cell_dyerThreeComplex_of_four_le :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    ∀ ⦃n : ℕ⦄, 4 ≤ n →
      IsEmpty (cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) n) := by
  intro _ m hm
  have _ : IsEmpty (cell (univ : Set Y) m) := hdimY (by omega)
  have _ : IsEmpty (((cellAttachmentAttachCells
      (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
    (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
  exact (dyerCellEquiv y₀ hdimY e₂' hcycle m).isEmpty_congr.mpr inferInstance

/-- `dyerThreeComplex` is a finite CW complex. -/
theorem finite_cwComplexDyerThreeComplex :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    RelCWComplex.Finite (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) := by
  let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  have hcell (m : ℕ) :
      _root_.Finite (cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) m) := by
    have _ : _root_.Finite (cell (univ : Set Y) m) := RelCWComplex.FiniteType.finite_cell m
    by_cases hm : m = 3
    · subst hm
      have _ : _root_.Finite (((cellAttachmentAttachCells
          (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
          ).toRelativeCWComplex.attachCells 3 (not_isMax 3)).ι) :=
        Finite.of_equiv PUnit
          ((cellAttachmentAttachCells
            (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
            ).toRelativeCWComplexAttachCellsEquiv).symm
      exact Finite.of_equiv _ (dyerCellEquiv y₀ hdimY e₂' hcycle 3).symm
    · have _ : IsEmpty (((cellAttachmentAttachCells
          (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
          ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
        (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι hm _
      exact Finite.of_equiv _ (dyerCellEquiv y₀ hdimY e₂' hcycle m).symm
  have _ : RelCWComplex.FiniteDimensional (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) :=
    ⟨Filter.eventually_atTop.2
      ⟨4, isEmpty_cell_dyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle⟩⟩
  have _ : RelCWComplex.FiniteType (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) := ⟨hcell⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType
    (univ : Set (dyerThreeComplex y₀ e₂' hcycle))

/-- `dyerThreeComplex` is path-connected. -/
theorem pathConnectedSpace_dyerThreeComplex :
    PathConnectedSpace (dyerThreeComplex y₀ e₂' hcycle) := by
  have hpi0 := (bijective_homotopyGroupMap_cellAttachmentIncl
    (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle) (N := Fin 0) (by simp) y₀).2
  have _ : Subsingleton (π_ 0 Y y₀) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  have _ : Subsingleton (π_ 0 (dyerThreeComplex y₀ e₂' hcycle)
      (dyerIncl y₀ e₂' hcycle y₀)) := hpi0.subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨⟦dyerIncl y₀ e₂' hcycle y₀⟧⟩,
      (HomotopyGroup.pi0EquivZerothHomotopy
        (x := dyerIncl y₀ e₂' hcycle y₀)).symm.subsingleton⟩

/-- Attaching a $3$-cell induces an isomorphism
$\pi_1(Y \cup_\varphi D^3, i(y_0)) \simeq^* \pi_1(Y, y_0)$. -/
def dyerFundamentalGroupMulEquiv :
    FundamentalGroup (dyerThreeComplex y₀ e₂' hcycle) (dyerIncl y₀ e₂' hcycle y₀) ≃*
      FundamentalGroup Y y₀ :=
  (MulEquiv.ofBijective (FundamentalGroup.mapOfEq (dyerIncl y₀ e₂' hcycle).hom rfl) <|
    (HomotopyGroup.bijective_map_iff_bijective_mapOfEq (dyerIncl y₀ e₂' hcycle).hom rfl).1
      (bijective_homotopyGroupMap_cellAttachmentIncl
        (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
        (N := Fin 1) (by simp) y₀)).symm

@[simp]
lemma dyerFundamentalGroupMulEquiv_symm_apply (g : FundamentalGroup Y y₀) :
    (dyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm g =
      FundamentalGroup.mapOfEq (dyerIncl y₀ e₂' hcycle).hom rfl g := by
  unfold dyerFundamentalGroupMulEquiv
  rfl

/-- For every $m < 3$, `dyerThreeComplex` has the same number of $m$-cells as `Y`. -/
theorem card_cell_dyerThreeComplex_of_lt_three {m : ℕ} (hm : m < 3) :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    Nat.card (cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) m) =
      Nat.card (cell (univ : Set Y) m) := by
  intro _
  have _ : _root_.Finite (cell (univ : Set Y) m) := RelCWComplex.FiniteType.finite_cell m
  have _ : IsEmpty (((cellAttachmentAttachCells
      (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
    (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
  rw [Nat.card_congr (dyerCellEquiv y₀ hdimY e₂' hcycle m), Nat.card_sum,
    Nat.card_of_isEmpty (α := ((cellAttachmentAttachCells
      (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι), add_zero]

/-- `dyerThreeComplex` has exactly one $3$-cell. -/
theorem card_cell_dyerThreeComplex_three :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    Nat.card (cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) 3) = 1 := by
  intro _
  have _ : IsEmpty (cell (univ : Set Y) 3) := hdimY le_rfl
  let att := cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
  have _ : _root_.Finite ((att.toRelativeCWComplex.attachCells 3 (not_isMax 3)).ι) :=
    Finite.of_equiv PUnit att.toRelativeCWComplexAttachCellsEquiv.symm
  rw [Nat.card_congr (dyerCellEquiv y₀ hdimY e₂' hcycle 3), Nat.card_sum,
    Nat.card_of_isEmpty (α := cell (univ : Set Y) 3), zero_add,
    Nat.card_congr att.toRelativeCWComplexAttachCellsEquiv]
  exact Nat.card_unique (α := PUnit.{1})

/-- Attaching a single $3$-cell lowers the CW Euler characteristic by $1$:
$\chi(Y \cup_\varphi D^3) = \chi(Y) - 1$. -/
theorem cwEulerChar_dyerThreeComplex :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    cwEulerChar (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) =
      cwEulerChar (univ : Set Y) - 1 := by
  intro _
  have _ : RelCWComplex.Finite (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) :=
    finite_cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  rw [cwEulerChar_eq_sum_range (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) (N := 4)
      (fun n hn ↦ isEmpty_cell_dyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle hn),
    cwEulerChar_eq_sum_range (univ : Set Y) (N := 3) (fun n hn ↦ hdimY hn),
    Finset.sum_range_succ]
  have hsum :
      ∑ m ∈ Finset.range 3,
          (-1 : ℤ) ^ m *
            (Nat.card (cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) m) : ℤ) =
        ∑ m ∈ Finset.range 3, (-1 : ℤ) ^ m * (Nat.card (cell (univ : Set Y) m) : ℤ) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [card_cell_dyerThreeComplex_of_lt_three y₀ hdimY e₂' hcycle (Finset.mem_range.mp hm)]
  rw [hsum, card_cell_dyerThreeComplex_three y₀ hdimY e₂' hcycle]
  norm_num
  ring

/-- The unique $3$-cell of `dyerThreeComplex`. -/
private def dyerTopCell :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) 3 :=
  let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  (dyerCellEquiv y₀ hdimY e₂' hcycle 3).symm (.inr
    ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplexAttachCellsEquiv.symm PUnit.unit))

private lemma unique_cell_dyerThreeComplex_three :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    ∀ j : cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) 3,
      j = dyerTopCell y₀ hdimY e₂' hcycle := by
  intro _ j
  have hsub : Subsingleton (cell (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) 3) :=
    (Nat.card_eq_one_iff_unique.mp (card_cell_dyerThreeComplex_three y₀ hdimY e₂' hcycle)).1
  exact hsub.elim j _

private lemma coe_cellAttachingMap_dyerTopCell (z : TopCat.diskBoundary.{0} 3) :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    ((cellAttachingMap (dyerTopCell y₀ hdimY e₂' hcycle) z :
      skeletonLT (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) ((3 : ℕ) : ℕ∞)) :
      dyerThreeComplex y₀ e₂' hcycle) =
      dyerIncl y₀ e₂' hcycle (dyerAttachingMap y₀ e₂' hcycle z) := by
  let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  rw [coe_cellAttachingMap_apply]
  let φ := dyerAttachingMap y₀ e₂' hcycle
  let c := (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex
  let k := (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
    ).toRelativeCWComplexAttachCellsEquiv.symm PUnit.unit
  have hmap := TopCat.RelativeCWComplex.map_cwComplexTransCellEquiv_symm_inr
    (X := TopCat.of Y) c (N := 3) (fun _ hm' ↦ hdimY hm')
    (fun _ hm' ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _) 3 k (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 z))
  refine hmap.trans ?_
  rw [Homeomorph.symm_apply_apply]
  have hι : (⟨3, not_isMax 3, k⟩ : c.Cells).ι =
      cellAttachmentCell (fun _ : PUnit.{1} ↦ φ) PUnit.unit := by
    have h := (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex_cells_ι k
    have hk : (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplexAttachCellsEquiv k = PUnit.unit :=
      Equiv.apply_symm_apply _ PUnit.unit
    rw [hk, cellAttachmentAttachCells_cell] at h
    exact h
  rw [hι]
  exact (ConcreteCategory.congr_hom
    (cellAttachment_boundary (fun _ : PUnit.{1} ↦ φ) PUnit.unit) z).symm

/-- **Dyer's single-$3$-cell attachment is a Wall D2 complex** (`[Ha00, Theorem 3.5]`): if
`e₂'` is a split-unimodular cellular $2$-cycle of $Y$, then $X = Y \cup_\varphi D^3$ satisfies
`TauCeti.IsD2Complex X`. -/
theorem isD2Complex_dyerThreeComplex (hsplit : IsSplitMono e₂') :
    let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
    IsD2Complex (dyerThreeComplex y₀ e₂' hcycle) := by
  let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  have _ : RelCWComplex.Finite (univ : Set (dyerThreeComplex y₀ e₂' hcycle)) :=
    finite_cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  have _ : PathConnectedSpace (dyerThreeComplex y₀ e₂' hcycle) :=
    pathConnectedSpace_dyerThreeComplex y₀ e₂' hcycle
  have hdim4 := isEmpty_cell_dyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle
  let X := dyerThreeComplex y₀ e₂' hcycle
  let i := dyerIncl y₀ e₂' hcycle
  let x₀ : X := i y₀
  -- By `isD2Complex_iff_isSplitMono`, it suffices to show `∂₃^X` is a split monomorphism in
  -- `Rep ℤ (π₁(X, x₀))`.
  rw [isD2Complex_iff_isSplitMono x₀ hdim4]
  let ψ : FundamentalGroup Y y₀ ≃* FundamentalGroup X x₀ :=
    (dyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm
  let hGY := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional y₀
  let hGX := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let CY : Set (UniversalCover y₀) :=
    (UniversalCover.proj : UniversalCover y₀ → Y) ⁻¹' univ
  let CX : Set (UniversalCover x₀) :=
    (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
  let _ : CWComplex CY := cwComplexPreimage (univ : Set Y) hGY.isCoveringMap
  let _ : CWComplex CX := cwComplexPreimage (univ : Set X) hGX.isCoveringMap
  have _ : T2Space (UniversalCover y₀) := hGY.isCoveringMap.t2Space
  have _ : T2Space (UniversalCover x₀) := hGX.isCoveringMap.t2Space
  -- Lift `i : Y → X` to `ĩ : Ỹ → X̃`.
  let itilde : C(UniversalCover y₀, UniversalCover x₀) := UniversalCover.mapOfEq i.hom rfl
  let fTop : TopCat.of CY ⟶ TopCat.of CX :=
    TopCat.ofHom ⟨fun e ↦ ⟨itilde e.1, mem_univ _⟩,
      (itilde.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- `fTop` is cellular, mapping each lifted `m`-cell of `Ỹ` to the corresponding lifted `m`-cell
  -- of `X̃` (via `Sum.inl`).
  have hf_cell : IsCellular CY CX fTop := by
    refine isCellular_of_map_eq CY CX (fun _ h ↦ h.elim) fun m c ↦ ?_
    let p := cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m c
    let jX : cell (univ : Set X) m := (dyerCellEquiv y₀ hdimY e₂' hcycle m).symm (.inl p.1)
    have hmap_inl : ⇑(map m jX) = i ∘ map m p.1 :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of Y) _ _ _ m p.1
    have hproj0 : (itilde (map m c 0)).proj = map m jX 0 := by
      have hc0 : (map m c 0).proj = map m p.1 0 := by
        have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m).symm p = c :=
          Equiv.symm_apply_apply _ c
        rw [← hc]
        exact apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p
          (mem_closedBall_self zero_le_one)
      rw [UniversalCover.proj_mapOfEq, hc0, congr_fun hmap_inl 0]
      rfl
    let pX : Σ j : cell (univ : Set X) m, UniversalCover.proj ⁻¹' {map m j 0} :=
      ⟨jX, ⟨itilde (map m c 0), hproj0⟩⟩
    let cX : cell CX m := (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap m).symm pX
    refine ⟨cX, fun x hx _ ↦ ?_⟩
    change itilde (map m c x) = map m cX x
    have hcomp : UniversalCover.proj ∘
        (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ itilde (map m c y)) =
        UniversalCover.proj ∘ (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ map m cX y) := by
      funext y
      have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m).symm p = c :=
        Equiv.symm_apply_apply _ c
      have h1 : (itilde (map m c y)).proj = i (map m p.1 y) := by
        rw [UniversalCover.proj_mapOfEq, ← hc,
          apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p y.2]
      have h2 : (map m cX y).proj = map m jX y :=
        apply_map_cellPreimageEquiv_symm (univ : Set X) hGX.isCoveringMap pX y.2
      exact h1.trans ((congr_fun hmap_inl y).symm.trans h2.symm)
    have hcont1 : Continuous (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ itilde (map m c y)) :=
      itilde.continuous.comp
        (continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CY) m c))
    have hcont2 : Continuous (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ map m cX y) :=
      continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CX) m cX)
    have h0 : itilde (map m c 0) = map m cX 0 :=
      (map_cellPreimageEquiv_symm_zero (univ : Set X) hGX.isCoveringMap pX).symm
    have hpre : PreconnectedSpace (closedBall (0 : Fin m → ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_closedBall (0 : Fin m → ℝ) 1).isPreconnected
    exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont1 hcont2 hcomp
      ⟨0, mem_closedBall_self zero_le_one⟩ h0) ⟨x, hx⟩
  -- For any `m ≤ 2`, `fTop` induces a bijection on `m`-cells of `Ỹ` and `X̃`, hence an
  -- isomorphism `C_m(Ỹ) ≅ C_m(X̃)`.
  have hf_smul (g : FundamentalGroup Y y₀) (e : CY) :
      fTop (⟨g • e.1, mem_univ _⟩ : CY) = ⟨ψ g • (fTop e).1, mem_univ _⟩ := by
    apply Subtype.ext
    change itilde (g • e.1) = ψ g • itilde e.1
    rw [dyerFundamentalGroupMulEquiv_symm_apply]
    exact UniversalCover.mapOfEq_smul i.hom rfl g e.1
  -- Construct `f₂ : C₂(Ỹ) ⟶ Res(ψ)(C₂(X̃))` in `Rep ℤ (π₁ Y)` and show it is an isomorphism.
  let cellMap2 : cell CY 2 → cell CX 2 := fun c ↦
    let p := cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c
    let jX : cell (univ : Set X) 2 := (dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm (.inl p.1)
    have hmap_inl : ⇑(map 2 jX) = i ∘ map 2 p.1 :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of Y) _ _ _ 2 p.1
    have hproj0 : (itilde (map 2 c 0)).proj = map 2 jX 0 := by
      have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).symm p = c :=
        Equiv.symm_apply_apply _ c
      have hc0 : (map 2 c 0).proj = map 2 p.1 0 := by
        rw [← hc]
        exact apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p
          (mem_closedBall_self zero_le_one)
      rw [UniversalCover.proj_mapOfEq, hc0, congr_fun hmap_inl 0]
      rfl
    (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2).symm
      ⟨jX, ⟨itilde (map 2 c 0), hproj0⟩⟩
  have hcellMap2_fst (c : cell CY 2) :
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c)).1 =
        (dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm
          (.inl (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c).1) :=
    congrArg Sigma.fst (Equiv.apply_symm_apply _ _)
  have hcellMap2_snd (c : cell CY 2) :
      ((cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c)).2 :
        UniversalCover x₀) = itilde (map 2 c 0) :=
    congrArg (fun s ↦ s.2.1) (Equiv.apply_symm_apply
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2) _)
  have hcellMap2_eq (c : cell CY 2) :
      cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2
          (cellularChainBasis CY ℤ 2 c) =
        cellularChainBasis CX ℤ 2 (cellMap2 c) := by
    refine cellularChainGroupMap_cellularChainBasis CY CX hf_cell ℤ fun x hx _ ↦ ?_
    change itilde (map 2 c x) = map 2 (cellMap2 c) x
    let p := cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c
    let jX : cell (univ : Set X) 2 := (dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm (.inl p.1)
    have hmap_inl : ⇑(map 2 jX) = i ∘ map 2 p.1 :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of Y) _ _ _ 2 p.1
    have hcomp : UniversalCover.proj ∘
        (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ itilde (map 2 c y)) =
        UniversalCover.proj ∘
        (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ map 2 (cellMap2 c) y) := by
      funext y
      have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).symm p = c :=
        Equiv.symm_apply_apply _ c
      have h1 : (itilde (map 2 c y)).proj = i (map 2 p.1 y) := by
        rw [UniversalCover.proj_mapOfEq, ← hc,
          apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p y.2]
      have h2 : (map 2 (cellMap2 c) y).proj = map 2 jX y := by
        have hp2 := apply_map_cellPreimageEquiv_symm (univ : Set X) hGX.isCoveringMap
          (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c)) y.2
        rw [Equiv.symm_apply_apply, hcellMap2_fst c] at hp2
        exact hp2
      exact h1.trans ((congr_fun hmap_inl y).symm.trans h2.symm)
    have hcont1 :
        Continuous (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ itilde (map 2 c y)) :=
      itilde.continuous.comp
        (continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CY) 2 c))
    have hcont2 :
        Continuous (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ map 2 (cellMap2 c) y) :=
      continuousOn_iff_continuous_domRestrict.1
        (RelCWComplex.continuousOn (C := CX) 2 (cellMap2 c))
    have h0 : itilde (map 2 c 0) = map 2 (cellMap2 c) 0 := by
      have hm0 := map_cellPreimageEquiv_symm_zero (univ : Set X) hGX.isCoveringMap
        (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c))
      rw [Equiv.symm_apply_apply] at hm0
      exact (hcellMap2_snd c).symm.trans hm0.symm
    have hpre : PreconnectedSpace (closedBall (0 : Fin 2 → ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_closedBall (0 : Fin 2 → ℝ) 1).isPreconnected
    exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont1 hcont2 hcomp
      ⟨0, mem_closedBall_self zero_le_one⟩ h0) ⟨x, hx⟩
  let _ : MulAction (FundamentalGroup Y y₀) (cell CY 2) :=
    cellPreimageMulAction (univ : Set Y) hGY 2
  let _ : MulAction (FundamentalGroup X x₀) (cell CX 2) :=
    cellPreimageMulAction (univ : Set X) hGX 2
  have hcellMap2_smul (g : FundamentalGroup Y y₀) (c : cell CY 2) :
      cellMap2 (g • c) = ψ g • cellMap2 c := by
    apply (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2).injective
    have hfst : (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 (g • c))).1 =
        (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (ψ g • cellMap2 c)).1 := by
      rw [hcellMap2_fst, cellPreimageEquiv_smul_fst, cellPreimageEquiv_smul_fst, hcellMap2_fst]
    refine Sigma.ext hfst ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hfst])).mpr ?_
    rw [hcellMap2_snd, coe_cellPreimageEquiv_smul_snd, hcellMap2_snd, map_smul_cellPreimage]
    change UniversalCover.mapOfEq i.hom rfl (g • map 2 c 0) =
      (dyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm g •
        UniversalCover.mapOfEq i.hom rfl (map 2 c 0)
    rw [dyerFundamentalGroupMulEquiv_symm_apply]
    exact UniversalCover.mapOfEq_smul i.hom rfl g (map 2 c 0)
  have hf_intertwine2 (g : FundamentalGroup Y y₀) :
      (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom ∘ₗ
          cellularChainRepresentation (univ : Set Y) hGY ℤ 2 g =
        cellularChainRepresentation (univ : Set X) hGX ℤ 2 (ψ g) ∘ₗ
          (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom := by
    apply (cellularChainBasis CY ℤ 2).ext
    intro c
    simp only [LinearMap.comp_apply]
    rw [cellularChainRepresentation_cellularChainBasis, hcellMap2_eq, hcellMap2_eq,
      cellularChainRepresentation_cellularChainBasis, hcellMap2_smul]
  let f₂Rep : Rep.of (cellularChainRepresentation (univ : Set Y) hGY ℤ 2) ⟶
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.of (cellularChainRepresentation (univ : Set X) hGX ℤ 2)) :=
    Rep.ofHom
      { toLinearMap := (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom
        isIntertwining' g := hf_intertwine2 g }
  let f₂ : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        ((universalCoverCellularChainComplexRep X x₀ ℤ).X 2) :=
    eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2) ≫ f₂Rep ≫
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
        (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2).symm)
  -- Show `f₂` is an isomorphism by showing `cellMap2` is bijective.
  have hf₂_iso : IsIso f₂ := by
    have hX2_empty : IsEmpty (((cellAttachmentAttachCells
        (fun _ : PUnit.{1} ↦ dyerAttachingMap y₀ e₂' hcycle)
        ).toRelativeCWComplex.attachCells 2 (not_isMax 2)).ι) :=
      (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
    have hf₂_basis_bijective : Function.Bijective
        (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom := by
      have hcellMap_bij : Function.Bijective cellMap2 := by
        constructor
        · intro c₁ c₂ hEq
          have hj_eq : (dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm
              (.inl (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁).1) =
              (dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm
              (.inl (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂).1) := by
            rw [← hcellMap2_fst c₁, ← hcellMap2_fst c₂, hEq]
          have hjY : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁).1 =
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂).1 :=
            Sum.inl.inj ((dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm.injective hj_eq)
          have hval_eq : itilde (map 2 c₁ 0) = itilde (map 2 c₂ 0) := by
            rw [← hcellMap2_snd c₁, ← hcellMap2_snd c₂, hEq]
          have hproj_same : (map 2 c₁ 0).proj = (map 2 c₂ 0).proj := by
            have h1 := apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁)
              (mem_closedBall_self zero_le_one)
            have h2 := apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂)
              (mem_closedBall_self zero_le_one)
            rw [Equiv.symm_apply_apply] at h1 h2
            rw [h1, h2, hjY]
          obtain ⟨g, hg⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hproj_same
          have hsmul : ψ g • itilde (map 2 c₂ 0) = itilde (map 2 c₂ 0) := by
            have hg' : g • map 2 c₂ 0 = map 2 c₁ 0 := hg
            have hmap_smul : itilde (g • map 2 c₂ 0) = ψ g • itilde (map 2 c₂ 0) := by
              change UniversalCover.mapOfEq i.hom rfl (g • map 2 c₂ 0) =
                (dyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm g •
                  UniversalCover.mapOfEq i.hom rfl (map 2 c₂ 0)
              rw [dyerFundamentalGroupMulEquiv_symm_apply]
              exact UniversalCover.mapOfEq_smul i.hom rfl g (map 2 c₂ 0)
            rw [← hmap_smul, hg', hval_eq]
          have hg1 : g = 1 :=
            ψ.injective ((IsCancelSMul.right_cancel (ψ g) 1 (itilde (map 2 c₂ 0))
              (hsmul.trans (one_smul _ _).symm)).trans (map_one ψ).symm)
          have hcenter : map 2 c₁ 0 = map 2 c₂ 0 := by
            have hg' : g • map 2 c₂ 0 = map 2 c₁ 0 := hg
            rw [← hg', hg1, one_smul]
          apply (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).injective
          refine Sigma.ext hjY ?_
          have h1 := map_cellPreimageEquiv_symm_zero (univ : Set Y) hGY.isCoveringMap
            (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁)
          have h2 := map_cellPreimageEquiv_symm_zero (univ : Set Y) hGY.isCoveringMap
            (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂)
          rw [Equiv.symm_apply_apply] at h1 h2
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hjY])).mpr
            (h1.symm.trans (hcenter.trans h2))
        · intro cX
          let pX := cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 cX
          rcases hj : dyerCellEquiv y₀ hdimY e₂' hcycle 2 pX.1 with jY | k
          · have hjX : pX.1 = (dyerCellEquiv y₀ hdimY e₂' hcycle 2).symm (.inl jY) :=
              (Equiv.eq_symm_apply _).mpr hj
            have hmap_inl : ⇑(map 2 pX.1) = i ∘ map 2 jY := by
              rw [hjX]
              exact TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
                (X := TopCat.of Y) _ _ _ 2 jY
            obtain ⟨eY, heY⟩ := UniversalCover.proj_surjective (x₀ := y₀) (map 2 jY 0)
            have hproj_itilde : (itilde eY).proj = pX.2.1.proj := by
              rw [UniversalCover.proj_mapOfEq, heY]
              have hp2 : pX.2.1.proj = map 2 pX.1 0 := pX.2.2
              rw [hp2, congr_fun hmap_inl 0]
              rfl
            obtain ⟨gX, hgX⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hproj_itilde.symm
            let gY : FundamentalGroup Y y₀ := ψ.symm gX
            let eY' : UniversalCover y₀ := gY • eY
            have heY' : eY'.proj = map 2 jY 0 := by
              rw [UniversalCover.proj_smul, heY]
            let cY : cell CY 2 :=
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).symm ⟨jY, ⟨eY', heY'⟩⟩
            refine ⟨cY, ?_⟩
            apply (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2).injective
            have hcY_fst : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 cY).1 = jY :=
              congrArg Sigma.fst (Equiv.apply_symm_apply _ _)
            have hfst : (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 cY)).1 =
                pX.1 := by
              rw [hcellMap2_fst cY, hcY_fst, hjX]
            refine Sigma.ext hfst ?_
            refine (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hfst])).mpr ?_
            rw [hcellMap2_snd cY]
            have hcY0 : map 2 cY 0 = eY' :=
              map_cellPreimageEquiv_symm_zero (univ : Set Y) hGY.isCoveringMap
                ⟨jY, ⟨eY', heY'⟩⟩
            rw [hcY0]
            have hgX' : gX • itilde eY = pX.2.1 := hgX
            have hsmul' : itilde (gY • eY) = ψ gY • itilde eY := by
              change UniversalCover.mapOfEq i.hom rfl (gY • eY) =
                (dyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm gY •
                  UniversalCover.mapOfEq i.hom rfl eY
              rw [dyerFundamentalGroupMulEquiv_symm_apply]
              exact UniversalCover.mapOfEq_smul i.hom rfl gY eY
            change itilde (gY • eY) = pX.2.1
            rw [hsmul', MulEquiv.apply_symm_apply, hgX']
          · exact hX2_empty.elim k
      let eCell : cell CY 2 ≃ cell CX 2 := Equiv.ofBijective cellMap2 hcellMap_bij
      let bY := cellularChainBasis CY ℤ 2
      let bX := cellularChainBasis CX ℤ 2
      have hlin : (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom =
          (bY.equiv bX eCell).toLinearMap := by
        apply bY.ext
        intro c
        rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, hcellMap2_eq c]
        rfl
      rw [hlin]
      exact (bY.equiv bX eCell).bijective
    have _ : IsIso f₂Rep := by
      have _ :
          IsIso ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ)).map f₂Rep) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hf₂_basis_bijective
      exact isIso_of_reflects_iso f₂Rep
        (forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ))
    have _ : IsIso ((Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
        (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2).symm)) :=
      Functor.map_isIso _ _
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance inferInstance)
  -- Pick the canonical lifted $3$-cell `cTilde3 : cell CX 3` whose boundary sphere map is
  -- `dyerAttachingMapLift ≫ itilde`.
  let c₃ : cell (univ : Set X) 3 := dyerTopCell y₀ hdimY e₂' hcycle
  let s₀ : TopCat.diskBoundary.{0} 3 :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let x₀Ball : closedBall (0 : Fin 3 → ℝ) 1 :=
    diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 s₀)
  have hproj_s₀ :
      (itilde (dyerAttachingMapLift y₀ e₂' hcycle s₀)).proj = map 3 c₃ x₀Ball := by
    rw [UniversalCover.proj_mapOfEq]
    have h1 := coe_cellAttachingMap_dyerTopCell y₀ hdimY e₂' hcycle s₀
    rw [coe_cellAttachingMap_apply] at h1
    exact h1.symm
  -- Lift `map 3 c₃` on `closedBall 0 1` sending `x₀Ball` to `itilde(φ̃(s₀))`.
  let cellBall₃ : C(closedBall (0 : Fin 3 → ℝ) 1, X) :=
    ⟨fun y ↦ map 3 c₃ y,
      continuousOn_iff_continuous_domRestrict.1
        (RelCWComplex.continuousOn (C := (univ : Set X)) 3 c₃)⟩
  obtain ⟨L, ⟨hLx₀, hLproj⟩, -⟩ :=
    hGX.isCoveringMap.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1) cellBall₃
      x₀Ball (itilde (dyerAttachingMapLift y₀ e₂' hcycle s₀)) hproj_s₀
  have hL0 : (L ⟨0, mem_closedBall_self zero_le_one⟩).proj = map 3 c₃ 0 :=
    congr_fun hLproj ⟨0, mem_closedBall_self zero_le_one⟩
  let cTilde3 : cell CX 3 :=
    (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 3).symm
      ⟨c₃, ⟨L ⟨0, mem_closedBall_self zero_le_one⟩, hL0⟩⟩
  -- `map 3 cTilde3` equals `L` on `closedBall 0 1`, and equals `itilde ∘ φ̃` on `S²`.
  have hmap_cTilde3_eq_L (y : closedBall (0 : Fin 3 → ℝ) 1) : map 3 cTilde3 y = L y := by
    have hcomp : UniversalCover.proj ∘
        (fun w : closedBall (0 : Fin 3 → ℝ) 1 ↦ map 3 cTilde3 w) =
        UniversalCover.proj ∘ L := by
      funext w
      exact (apply_map_cellPreimageEquiv_symm (univ : Set X) hGX.isCoveringMap _ w.2).trans
        (congr_fun hLproj w).symm
    have hcont : Continuous (fun w : closedBall (0 : Fin 3 → ℝ) 1 ↦ map 3 cTilde3 w) :=
      continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CX) 3 cTilde3)
    have h0 : map 3 cTilde3 0 = L ⟨0, mem_closedBall_self zero_le_one⟩ :=
      map_cellPreimageEquiv_symm_zero (univ : Set X) hGX.isCoveringMap _
    have hpre : PreconnectedSpace (closedBall (0 : Fin 3 → ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_closedBall (0 : Fin 3 → ℝ) 1).isPreconnected
    exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont L.continuous hcomp
      ⟨0, mem_closedBall_self zero_le_one⟩ h0) y
  have hcoe_att_cTilde3 (z : TopCat.diskBoundary.{0} 3) :
      ((cellAttachingMap cTilde3 z : skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀) =
        itilde (dyerAttachingMapLift y₀ e₂' hcycle z) := by
    have hcomp : UniversalCover.proj ∘ (fun w : TopCat.diskBoundary.{0} 3 ↦
          ((cellAttachingMap cTilde3 w :
            skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀)) =
        UniversalCover.proj ∘ (fun w : TopCat.diskBoundary.{0} 3 ↦
          itilde (dyerAttachingMapLift y₀ e₂' hcycle w)) := by
      funext w
      change ((cellAttachingMap cTilde3 w :
          skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀).proj =
        (itilde (dyerAttachingMapLift y₀ e₂' hcycle w)).proj
      rw [coe_cellAttachingMap_apply, hmap_cTilde3_eq_L, UniversalCover.proj_mapOfEq]
      have hLw : (L (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 w))).proj =
          map 3 c₃ (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 w)) :=
        congr_fun hLproj (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 w))
      rw [hLw]
      have h1 := coe_cellAttachingMap_dyerTopCell y₀ hdimY e₂' hcycle w
      rw [coe_cellAttachingMap_apply] at h1
      exact h1
    have hcont1 : Continuous (fun w : TopCat.diskBoundary.{0} 3 ↦
        ((cellAttachingMap cTilde3 w :
          skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀)) :=
      continuous_subtype_val.comp (cellAttachingMap cTilde3).hom.continuous
    have hcont2 : Continuous (fun w : TopCat.diskBoundary.{0} 3 ↦
        itilde (dyerAttachingMapLift y₀ e₂' hcycle w)) :=
      itilde.continuous.comp (dyerAttachingMapLift y₀ e₂' hcycle).hom.continuous
    have hs₀ :
        ((cellAttachingMap cTilde3 s₀ :
          skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀) =
        itilde (dyerAttachingMapLift y₀ e₂' hcycle s₀) := by
      rw [coe_cellAttachingMap_apply, hmap_cTilde3_eq_L, hLx₀]
    have hpc_sph : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
    have hpre_sph : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
    have hpre : PreconnectedSpace (TopCat.diskBoundary.{0} 3) :=
      Homeomorph.ulift.symm.surjective.denseRange.preconnectedSpace
        Homeomorph.ulift.symm.continuous
    exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont1 hcont2 hcomp s₀ hs₀) z
  -- Compute `∂₃(cellularChainBasis CX ℤ 3 cTilde3) = f₂(dyerCycleElement)`!
  have hd₃_cTilde3 :
      (cellularDifferential CX (ModuleCat.of ℤ ℤ) 2).hom (cellularChainBasis CX ℤ 3 cTilde3) =
        (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom
          ((eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)).hom
            (dyerCycleElement y₀ e₂')) := by
    let R := ModuleCat.of ℤ ℤ
    -- Step A: `cellAttachingMap cTilde3` factors as
    -- `φ̃ ≫ (CY ≃ Ỹ)⁻¹ ≫ (sk2(CY) ≃ CY)⁻¹ ≫ skMap fTop 3`
    have hCY_sk3 : (skeletonLT CY ((3 : ℕ) : ℕ∞) : Set (UniversalCover y₀)) = CY := by
      apply subset_antisymm (skeletonLT CY ((3 : ℕ) : ℕ∞)).subset_complex
      intro e he
      rw [← CWComplex.union (C := CY)] at he
      simp only [mem_iUnion] at he
      obtain ⟨m, c, w, hw, rfl⟩ := he
      have hm3 : m < 3 := by
        by_contra h
        exact (hdimY (not_lt.mp h)).elim (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m c).1
      rw [coe_skeletonLT, empty_union]
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨by exact_mod_cast hm3,
        mem_iUnion.mpr ⟨c, w, hw, rfl⟩⟩⟩
    let eCY : UniversalCover y₀ ≃ₜ CY :=
      (Homeomorph.Set.univ (UniversalCover y₀)).symm.trans
        (Homeomorph.setCongr preimage_univ.symm)
    let eSkY : CY ≃ₜ skeletonLT CY ((3 : ℕ) : ℕ∞) := (Homeomorph.setCongr hCY_sk3).symm
    let isoYSk : TopCat.of (UniversalCover y₀) ≅ skeletonObj CY 3 :=
      @TopCat.isoOfHomeo (TopCat.of (UniversalCover y₀)) (skeletonObj CY 3) (eCY.trans eSkY)
    let φY : TopCat.diskBoundary.{0} 3 ⟶ skeletonObj CY 3 :=
      dyerAttachingMapLift y₀ e₂' hcycle ≫ isoYSk.hom
    have hatt_factor : cellAttachingMap cTilde3 = φY ≫ skeletonMap CY CX hf_cell 3 := by
      refine TopCat.ext fun z ↦ Subtype.ext ?_
      refine (hcoe_att_cTilde3 z).trans ?_
      change itilde (dyerAttachingMapLift y₀ e₂' hcycle z) =
        ((skeletonMap CY CX hf_cell 3).hom.toFun (φY z)).1
      rw [skeletonMap_apply]
      rfl
    -- Step B: compute `∂₃(basis cTilde3)` via
    -- `ι_cellularChainGroupIso_inv_comp_cellularDifferential`.
    let genS2 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj
        (TopCat.diskBoundary.{0} 3) :=
      ((reducedSingularHomologyι R 2).app (TopCat.diskBoundary.{0} 3)).hom
        ((reducedSingularHomologyTopCatSphereIso R 2).inv.hom (1 : ℤ))
    have hstepB : (cellularDifferential CX R 2).hom (cellularChainBasis CX ℤ 3 cTilde3) =
        (skeletonPairπ CX R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap cTilde3)) R 2).hom genS2) := by
      rw [cellularChainBasis_apply]
      have h := ι_cellularChainGroupIso_inv_comp_cellularDifferential CX R 2 cTilde3
      exact congrArg (fun m ↦ m.hom (1 : ℤ)) h
    rw [hstepB, hatt_factor, TopCat.toSSet.map_comp, SSet.homologyMap_comp]
    -- Step C: naturality of `skeletonPairπ` under `fTop`:
    have hnat_π : SSet.homologyMap (TopCat.toSSet.map (skeletonMap CY CX hf_cell 3)) R 2 ≫
        skeletonPairπ CX R 2 =
        skeletonPairπ CY R 2 ≫ cellularChainGroupMap CY CX hf_cell R 2 := by
      have h := TopPair.singularHomologyπ_naturality (skeletonPairMap CY CX hf_cell 2) (R := R) 2
      rw [skeletonPairMap_fst, ← cellularChainGroupMap_def] at h
      exact h
    have hstepC : (skeletonPairπ CX R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map φY) R 2 ≫
            SSet.homologyMap (TopCat.toSSet.map (skeletonMap CY CX hf_cell 3)) R 2).hom genS2) =
        (cellularChainGroupMap CY CX hf_cell R 2).hom
          ((skeletonPairπ CY R 2).hom
            ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) := by
      have h := congrArg (fun m ↦ m.hom ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2))
        hnat_π
      erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
      erw [ModuleCat.comp_apply]
      exact h
    rw [hstepC]
    congr 1
    -- Step D: show `skeletonPairπ CY (H₂(φY)([S²])) = eqToHom (dyerCycleElement)`!
    let K := ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
      (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (universalCoverCellularChainComplexRep Y y₀ ℤ)
    let zK : K.X 2 := dyerCycleElement y₀ e₂'
    have hzK : K.d 2 1 zK = 0 := dyerCycleElement_d_eq_zero y₀ e₂' hcycle
    let cK : K.cycles 2 :=
      (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv.hom
        ((K.sc' 3 2 1).moduleCatCyclesIso.inv.hom ⟨zK, hzK⟩)
    let isoF := cellularChainComplexRepForget₂Iso (univ : Set Y) hGY ℤ
    have hK_eq : K = ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
        (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (cellularChainComplexRep (univ : Set Y) hGY ℤ) :=
      congrArg (((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
        (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj)
        (universalCoverCellularChainComplexRep_def Y y₀ ℤ)
    let cY : (cellularChainComplex CY R).cycles 2 :=
      (HomologicalComplex.cyclesMap (eqToHom hK_eq ≫ isoF.hom) 2).hom cK
    have hiCycles_cY : ((cellularChainComplex CY R).iCycles 2).hom cY =
        (eqToHom (cellularChainComplex_X CY R 2).symm).hom
          ((eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)).hom zK) := by
      have h1 := HomologicalComplex.cyclesMap_i (eqToHom hK_eq ≫ isoF.hom) 2
      have h2 := congrArg (fun m ↦ m.hom cK) h1
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      have hcKi : (K.iCycles 2).hom cK = zK := by
        have ha := congrArg
          (fun m ↦ m.hom ((K.sc' 3 2 1).moduleCatCyclesIso.inv.hom ⟨zK, hzK⟩))
          (K.cyclesIsoSc'_inv_iCycles 3 2 1 (by simp) (by simp))
        have hb := congrArg (fun m ↦ m.hom ⟨zK, hzK⟩)
          (K.sc' 3 2 1).moduleCatCyclesIso_inv_iCycles
        exact ha.trans hb
      rw [hcKi] at h2
      refine h2.trans ?_
      have hcomp_f : ((eqToHom hK_eq ≫ isoF.hom).f 2).hom zK =
          (isoF.hom.f 2).hom
            ((eqToHom (congrArg
              (fun C : ChainComplex (ModuleCat.{0} ℤ) ℕ ↦ C.X 2) hK_eq)).hom zK) := by
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
          HomologicalComplex.eqToHom_f hK_eq 2]
      rw [hcomp_f, cellularChainComplexRepForget₂Iso_hom_f]
      have hEqX : K.X 2 =
          ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ)).obj
            (Rep.of (cellularChainRepresentation (univ : Set Y) hGY ℤ 2))) :=
        congrArg ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ)).obj)
          (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)
      have hEq_chain : (eqToHom (congrArg
          (fun C : ChainComplex (ModuleCat.{0} ℤ) ℕ ↦ C.X 2) hK_eq) ≫
          eqToHom (by
            rw [Functor.mapHomologicalComplex_obj_X, cellularChainComplex_X,
              cellularChainComplexRep_X]
            rfl)) =
          eqToHom hEqX ≫ eqToHom (cellularChainComplex_X CY R 2).symm := by
        simp only [eqToHom_trans]
      have h3 := congrArg (fun m ↦ m.hom zK) hEq_chain
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
      refine h3.trans ?_
      congr 1
      have hmap_eqToHom := eqToHom_map
        (forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ))
        (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)
      exact (congrArg (fun m ↦ m.hom zK) hmap_eqToHom).symm
    -- Now compare the singular homology class of `φY` with `cellularCyclesIso CY R 2 cY`!
    let eHomeo : CY ≃ₜ UniversalCover y₀ :=
      (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ (UniversalCover y₀))
    let isoCY : TopCat.of CY ≅ TopCat.of (UniversalCover y₀) :=
      @TopCat.isoOfHomeo (TopCat.of CY) (TopCat.of (UniversalCover y₀)) eHomeo
    have hφY_eq : (SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2 =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoYSk.hom).hom
          (dyerSingularClass y₀ e₂' hcycle) := by
      have h := singularHomologyMap_dyerGenLoop y₀ e₂' hcycle
      have hcomp := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_comp
        (dyerAttachingMapLift y₀ e₂' hcycle) isoYSk.hom)
      have hcomp' := congrArg (fun m ↦ m.hom genS2) hcomp
      exact hcomp'.trans (congrArg _ h)
    have hsing_eq : ((complexBasePair CY).singularHomologyπ R 2).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.inv).hom
          (dyerSingularClass y₀ e₂' hcycle)) =
        ((skeletonBasePair CY 2).singularHomologyMap (skeletonBasePairToComplex CY 2) R 2).hom
          ((cellularCyclesIso CY R 2).hom.hom cY) := by
      have h1 : dyerSingularClass y₀ e₂' hcycle =
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.hom).hom
            ((cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
              (((cellularChainComplex CY R).homologyπ 2).hom cY)) := by
        dsimp only [dyerSingularClass]
        have hnat_π := HomologicalComplex.homologyπ_naturality (eqToHom hK_eq ≫ isoF.hom) 2
        have hnat_π' := congrArg (fun m ↦ m.hom cK) hnat_π
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_π'
        have hIso := universalCoverCellularSingularHomologyIso_hom Y y₀ ℤ 2
        have hIso' := congrArg (fun m ↦ m.hom ((K.homologyπ 2).hom cK)) hIso
        refine hIso'.trans ?_
        erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
        exact congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.hom).hom
          (congrArg (cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom hnat_π')
      rw [h1]
      have hcancel_homeo :
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.inv).hom
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.hom).hom
              ((cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
                (((cellularChainComplex CY R).homologyπ 2).hom cY))) =
            (cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
              (((cellularChainComplex CY R).homologyπ 2).hom cY) := by
        let w₀ := (cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
          (((cellularChainComplex CY R).homologyπ 2).hom cY)
        have hmap := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_comp
          isoCY.hom isoCY.inv).symm.trans
          ((congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map)
            isoCY.hom_inv_id).trans
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_id _))
        have hmap' := congrArg (fun m ↦ m.hom w₀) hmap
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] using hmap'
      rw [hcancel_homeo]
      have hπ := congrArg (fun m ↦ m.hom (((cellularChainComplex CY R).homologyπ 2).hom cY))
        (cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ CY R 2)
      have hπ2 := congrArg (fun m ↦ m.hom cY)
        (homologyπ_comp_cellularSingularHomologyIso_hom CY R 2)
      exact hπ.trans hπ2
    have hsk2_pi : ((skeletonBasePair CY 2).singularHomologyπ R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2) =
        (cellularCyclesIso CY R 2).hom.hom cY := by
      have _ : IsIso (skeletonBasePairToComplex CY 2) :=
        isIso_skeletonBasePairToComplex_of_eq CY 2 hCY_sk3
      have _ : IsIso ((skeletonBasePair CY 2).singularHomologyMap
          (skeletonBasePairToComplex CY 2) R 2) := by
        refine ⟨⟨TopPair.singularHomologyMap (inv (skeletonBasePairToComplex CY 2)) R 2, ?_, ?_⟩⟩
        · rw [← TopPair.singularHomologyMap_comp, IsIso.hom_inv_id, TopPair.singularHomologyMap_id]
        · rw [← TopPair.singularHomologyMap_comp, IsIso.inv_hom_id, TopPair.singularHomologyMap_id]
      apply ((ConcreteCategory.isIso_iff_bijective
        ((skeletonBasePair CY 2).singularHomologyMap (skeletonBasePairToComplex CY 2) R 2)).1
        inferInstance).1
      rw [← hsing_eq]
      have hnat := TopPair.singularHomologyπ_naturality (skeletonBasePairToComplex CY 2) (R := R) 2
      have hnat' := congrArg (fun m ↦ m.hom
        ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) hnat
      erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat'
      refine hnat'.symm.trans ?_
      congr 1
      rw [hφY_eq]
      have hmap_eq : TopPair.Hom.fst (skeletonBasePairToComplex CY 2) =
          isoYSk.inv ≫ isoCY.inv := by
        refine TopCat.ext fun x ↦ Subtype.ext ?_
        rw [skeletonBasePairToComplex_fst]
        rfl
      rw [hmap_eq]
      have hcomp := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_comp
        isoYSk.hom (isoYSk.inv ≫ isoCY.inv)).symm.trans
        (congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map)
          (Iso.hom_inv_id_assoc _ _))
      exact congrArg (fun m ↦ m.hom (dyerSingularClass y₀ e₂' hcycle)) hcomp
    have hfactor_π : skeletonPairπ CY R 2 =
        (skeletonBasePair CY 2).singularHomologyπ R 2 ≫
          (skeletonBasePair CY 2).singularHomologyMap
            (skeletonBasePairToSkeletonPair CY 2) R 2 := by
      have h := SSetPair.homologyπ_naturality
        (TopPair.toSSetPair.map (skeletonBasePairToSkeletonPair CY 2)) R 2
      have hid : (TopPair.toSSetPair.map (skeletonBasePairToSkeletonPair CY 2)).right = 𝟙 _ := by
        change TopCat.toSSet.map (TopPair.Hom.fst (skeletonBasePairToSkeletonPair CY 2)) = 𝟙 _
        rw [skeletonBasePairToSkeletonPair_fst]
        exact TopCat.toSSet.map_id (skeletonObj CY (2 + 1))
      rw [hid] at h
      erw [SSet.homologyMap_id, Category.id_comp] at h
      exact h
    have hstepD : (skeletonPairπ CY R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2) =
        ((skeletonBasePair CY 2).singularHomologyMap
          (skeletonBasePairToSkeletonPair CY 2) R 2).hom
          (((skeletonBasePair CY 2).singularHomologyπ R 2).hom
            ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) := by
      have h := congrArg
        (fun m ↦ m.hom ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) hfactor_π
      erw [ModuleCat.comp_apply] at h
      exact h
    rw [hstepD, hsk2_pi]
    have h2 : ((cellularChainComplex CY R).iCycles 2).hom cY =
        (eqToHom (cellularChainComplex_X CY R 2).symm).hom
          (((skeletonBasePair CY 2).singularHomologyMap
            (skeletonBasePairToSkeletonPair CY 2) R 2).hom
            ((cellularCyclesIso CY R 2).hom.hom cY)) := by
      have hcomp := (Iso.hom_inv_id_assoc (cellularCyclesIso CY R 2)
        ((cellularChainComplex CY R).iCycles 2)).symm.trans
        (congrArg ((cellularCyclesIso CY R 2).hom ≫ ·)
          (cellularCyclesIso_inv_comp_iCycles CY R 2))
      have hc := congrArg (fun m ↦ m.hom cY) hcomp
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hc
    have h3 := congrArg (eqToHom (cellularChainComplex_X CY R 2)).hom (h2.symm.trans hiCycles_cY)
    have hcancel : ∀ v : (cellularChainGroup CY R 2 : ModuleCat.{0} ℤ),
        (eqToHom (cellularChainComplex_X CY R 2)).hom
          ((eqToHom (cellularChainComplex_X CY R 2).symm).hom v) = v := fun v ↦ by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans, eqToHom_refl,
        ModuleCat.hom_id, LinearMap.id_apply]
    rw [hcancel, hcancel] at h3
    exact h3
  -- Package `cTilde3` into `iso₃ : Rep.free ℤ (π₁ Y) PUnit ≅ Res(ψ)(C₃(X̃))`.
  let s₃ : cell (univ : Set X) 3 → cell CX 3 := fun _ ↦ cTilde3
  have hs₃ : ∀ i : cell (univ : Set X) 3,
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 3 (s₃ i)).1 = i := fun i ↦ by
    rw [unique_cell_dyerThreeComplex_three y₀ hdimY e₂' hcycle i]
    dsimp only [s₃, cTilde3]
    rw [Equiv.apply_symm_apply]
  let isoFreeX3 : Rep.of (cellularChainRepresentation (univ : Set X) hGX ℤ 3) ≅
      Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3) :=
    cellularChainRepIsoFree (univ : Set X) hGX ℤ s₃ hs₃
  -- Construct `Rep.free ℤ (π₁ Y) PUnit ≅ Res(ψ)(Rep.free ℤ (π₁ X) (cell X 3))`.
  let mapFree : Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1} ⟶
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)) :=
    Rep.freeLift (k := ℤ) (G := FundamentalGroup Y y₀)
      (A := (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)))
      (fun _ : PUnit.{1} ↦
        Finsupp.single c₃ (MonoidAlgebra.single (1 : FundamentalGroup X x₀) (1 : ℤ)))
  let invFree :
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)) ⟶
      Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1} :=
    Rep.ofHom
      { toLinearMap :=
          Finsupp.lsum ℤ fun _ : cell (univ : Set X) 3 ↦
            (Finsupp.lsingle PUnit.unit).comp
              (MonoidAlgebra.mapDomainAlgHom ℤ ℤ ψ.symm).toLinearMap
        isIntertwining' g := by
          apply Finsupp.lhom_ext'
          intro j
          apply MonoidAlgebra.lhom_ext'
          intro h
          apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Finsupp.lsingle_apply,
            MonoidHom.comp_apply, Finsupp.lsum_single, AlgHom.toLinearMap_apply,
            MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
          change ((Finsupp.lsum ℤ fun _ : cell (univ : Set X) 3 ↦
              (Finsupp.lsingle PUnit.unit).comp
                (MonoidAlgebra.mapDomainAlgHom ℤ ℤ ψ.symm).toLinearMap)
            (Representation.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3) (ψ g)
              (Finsupp.single j (MonoidAlgebra.single h 1)))) =
            Representation.free ℤ (FundamentalGroup Y y₀) PUnit.{1} g
              (Finsupp.single PUnit.unit (MonoidAlgebra.single (ψ.symm h) 1))
          rw [Representation.free_single_single, Representation.free_single_single]
          simp [map_mul, MulEquiv.symm_apply_apply] }
  have hmap_inv_free : mapFree ≫ invFree = 𝟙 _ := by
    apply Rep.free_ext
    intro u
    cases u
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id]
    have hunit : mapFree.hom (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) =
        Finsupp.single c₃ (MonoidAlgebra.single 1 1) := by
      simp [mapFree, Rep.freeLift, Representation.freeLift_single_single]
    rw [hunit]
    simp [invFree]
  have hinv_map_free : invFree ≫ mapFree = 𝟙 _ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    apply Finsupp.lhom_ext'
    intro j
    apply MonoidAlgebra.lhom_ext'
    intro h
    apply LinearMap.ext_ring
    rw [unique_cell_dyerThreeComplex_three y₀ hdimY e₂' hcycle j]
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Finsupp.lsingle_apply,
      Rep.hom_comp, Rep.hom_id]
    change mapFree.hom (invFree.hom (Finsupp.single c₃ (MonoidAlgebra.single h 1))) =
      Finsupp.single c₃ (MonoidAlgebra.single h 1)
    have hinv_eval : invFree.hom (Finsupp.single c₃ (MonoidAlgebra.single h 1)) =
        Finsupp.single PUnit.unit (MonoidAlgebra.single (ψ.symm h) 1) := by
      simp [invFree]
    rw [hinv_eval]
    have hsmul : (Finsupp.single PUnit.unit (MonoidAlgebra.single (ψ.symm h) (1 : ℤ)) :
        Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1}) =
        (Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1}).ρ (ψ.symm h)
          (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) := by
      change Finsupp.single PUnit.unit (MonoidAlgebra.single (ψ.symm h) 1) =
        Representation.free ℤ (FundamentalGroup Y y₀) PUnit.{1} (ψ.symm h)
          (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1))
      rw [Representation.free_single_single, mul_one]
    rw [hsmul, Rep.hom_comm_apply]
    have hunit : mapFree.hom (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) =
        Finsupp.single c₃ (MonoidAlgebra.single 1 1) := by
      simp [mapFree, Rep.freeLift, Representation.freeLift_single_single]
    rw [hunit]
    change Representation.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)
        (ψ (ψ.symm h)) (Finsupp.single c₃ (MonoidAlgebra.single 1 1)) =
      Finsupp.single c₃ (MonoidAlgebra.single h 1)
    rw [MulEquiv.apply_symm_apply, Representation.free_single_single, mul_one]
  let iso₃ : Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1} ≅
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        ((universalCoverCellularChainComplexRep X x₀ ℤ).X 3) :=
    ⟨mapFree, invFree, hmap_inv_free, hinv_map_free⟩ ≪≫
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).mapIso
        (isoFreeX3.symm ≪≫ eqToIso (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm)
  -- Verify `iso₃.hom ≫ Res(ψ)(∂₃^X) = e₂' ≫ f₂` on `PUnit.unit`.
  have hcomm_d₃ :
      iso₃.hom ≫
        (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
          ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) =
        e₂' ≫ f₂ := by
    apply Rep.free_ext
    intro u
    cases u
    simp only [iso₃, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      eqToIso.hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.resMap_hom_apply]
    have hunit : mapFree.hom (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) =
        Finsupp.single c₃ (MonoidAlgebra.single 1 1) := by
      simp [mapFree, Rep.freeLift, Representation.freeLift_single_single]
    rw [hunit]
    have hres_eval : (Rep.resMap (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)
          (isoFreeX3.inv ≫ eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm)).hom
          (Finsupp.single c₃ (MonoidAlgebra.single 1 1)) =
        (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm).hom
          (cellularChainBasis CX ℤ 3 cTilde3) := by
      let _ := cellPreimageMulAction (univ : Set X) hGX 3
      rw [Rep.resMap_hom_apply, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        cellularChainRepIsoFree_inv_hom_single (univ : Set X) hGX ℤ s₃ hs₃ c₃ 1, one_smul]
    rw [hres_eval, universalCoverCellularChainComplexRep_d]
    simp only [f₂, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    have hcancelX : (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3)).hom
        ((eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm).hom
          (cellularChainBasis CX ℤ 3 cTilde3)) = cellularChainBasis CX ℤ 3 cTilde3 := by
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, eqToHom_trans,
        eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]
    rw [hcancelX]
    refine congrArg (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2).symm).hom ?_
    change (cellularDifferentialRep (univ : Set X) hGX ℤ 2).hom.toLinearMap
        (cellularChainBasis CX ℤ 3 cTilde3) =
      (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom
        ((eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)).hom
          (dyerCycleElement y₀ e₂'))
    rw [cellularDifferentialRep_hom_toLinearMap]
    exact hd₃_cTilde3
  -- Finally, transfer `IsSplitMono e₂'` along `iso₃`, `f₂`, and the isomorphism `ψ`!
  have hsplit_res : IsSplitMono
      ((Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
        ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2)) := by
    have heq : (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
          ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) =
        iso₃.inv ≫ e₂' ≫ f₂ := by
      rw [← hcomm_d₃, Iso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  obtain ⟨⟨rRes, hrRes⟩⟩ := hsplit_res
  let r : (universalCoverCellularChainComplexRep X x₀ ℤ).X 2 ⟶
      (universalCoverCellularChainComplexRep X x₀ ℤ).X 3 :=
    Rep.liftHomOfSurj (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀) ψ.surjective rRes
  refine ⟨⟨⟨r, ?_⟩⟩⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
  exact congrArg (fun m ↦ m.hom v) hrRes

end DyerConstruction

section SplitTwoCycle

/-- Canonical isomorphism `Rep.free R G PUnit ≅ Rep.leftRegular R G` identifying the rank-one free
representation on `PUnit` with the left regular representation `R[G]`. -/
def freePUnitIsoLeftRegular (R : Type) [CommRing R] (G : Type) [Group G] :
    Rep.free R G PUnit.{1} ≅ Rep.leftRegular R G where
  hom := Rep.freeLift (k := R) (G := G) (A := Rep.leftRegular R G)
    (fun _ : PUnit.{1} ↦ MonoidAlgebra.single (1 : G) (1 : R))
  inv := (Rep.leftRegularHomEquiv _).symm
    (Finsupp.single PUnit.unit (MonoidAlgebra.single (1 : G) (1 : R)))
  hom_inv_id := by
    apply Rep.free_ext
    intro u
    cases u
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply]
    have h1 : (Rep.freeLift (k := R) (G := G) (A := Rep.leftRegular R G)
        (fun _ : PUnit.{1} ↦ MonoidAlgebra.single (1 : G) (1 : R))).hom
        (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single 1 1 := by
      simp [Rep.freeLift, Representation.freeLift_single_single]
    rw [h1]
    simpa using Rep.leftRegularHomEquiv_symm_single
      (A := Rep.free R G PUnit.{1})
      (Finsupp.single PUnit.unit (MonoidAlgebra.single (1 : G) (1 : R))) (1 : G)
  inv_hom_id := by
    apply (Rep.leftRegularHomEquiv _).injective
    let f := Rep.freeLift (k := R) (G := G) (A := Rep.leftRegular R G)
      (fun _ : PUnit.{1} ↦ MonoidAlgebra.single (1 : G) (1 : R))
    let g := (Rep.leftRegularHomEquiv (Rep.free R G PUnit.{1})).symm
      (Finsupp.single PUnit.unit (MonoidAlgebra.single (1 : G) (1 : R)))
    change (g ≫ f).hom (MonoidAlgebra.single 1 1) =
      (𝟙 _ : Rep.leftRegular R G ⟶ _).hom (MonoidAlgebra.single 1 1)
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply]
    have hg : g.hom (MonoidAlgebra.single 1 1) =
        Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1) := by
      simpa [g] using Rep.leftRegularHomEquiv_symm_single
        (A := Rep.free R G PUnit.{1})
        (Finsupp.single PUnit.unit (MonoidAlgebra.single (1 : G) (1 : R))) (1 : G)
    rw [hg]
    simp [f, Rep.freeLift, Representation.freeLift_single_single]

@[simp]
theorem freePUnitIsoLeftRegular_hom_single (R : Type) [CommRing R] (G : Type) [Group G] :
    (freePUnitIsoLeftRegular R G).hom.hom
        (Finsupp.single PUnit.unit (MonoidAlgebra.single (1 : G) (1 : R))) =
      MonoidAlgebra.single 1 1 := by
  simp [freePUnitIsoLeftRegular, Rep.freeLift, Representation.freeLift_single_single]

@[simp]
theorem freePUnitIsoLeftRegular_inv_single (R : Type) [CommRing R] (G : Type) [Group G] :
    (freePUnitIsoLeftRegular R G).inv.hom (MonoidAlgebra.single (1 : G) (1 : R)) =
      Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1) := by
  simpa [freePUnitIsoLeftRegular] using Rep.leftRegularHomEquiv_symm_single
    (A := Rep.free R G PUnit.{1})
    (Finsupp.single PUnit.unit (MonoidAlgebra.single (1 : G) (1 : R))) (1 : G)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CWComplex (@univ Y)]
  [RelCWComplex.Finite (@univ Y)] [PathConnectedSpace Y] (y₀ : Y)

/-- The $\mathbb{Z}[\pi_1(Y, y_0)]$-equivariant morphism
`Rep.free ℤ (FundamentalGroup Y y₀) PUnit ⟶ C₂(Ỹ; ℤ)` sending the canonical basis element
`1` to a cellular $2$-chain `z`. -/
def dyerFreePUnitHom (z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) :
    Rep.free ℤ (FundamentalGroup Y y₀) PUnit.{1} ⟶
      (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 :=
  Rep.freeLift (k := ℤ) (G := FundamentalGroup Y y₀)
    (A := (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) (fun _ : PUnit.{1} ↦ z)

/-- Defining equation of `TauCeti.dyerFreePUnitHom`. -/
theorem dyerFreePUnitHom_def (z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) :
    dyerFreePUnitHom y₀ z =
      Rep.freeLift (k := ℤ) (G := FundamentalGroup Y y₀)
        (A := (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) (fun _ : PUnit.{1} ↦ z) := by
  unfold dyerFreePUnitHom
  rfl

@[simp]
theorem dyerFreePUnitHom_apply_single (z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) :
    (dyerFreePUnitHom y₀ z).hom (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) = z := by
  change ((universalCoverCellularChainComplexRep Y y₀ ℤ).X 2).ρ.freeLift (fun _ : PUnit.{1} ↦ z)
      (Finsupp.single PUnit.unit (MonoidAlgebra.single 1 1)) = z
  rw [Representation.freeLift_single_single, map_one, one_apply_eq_self]
  exact @one_smul ℤ _ _ DistribMulAction.toMulAction z

/-- If `z` is a cellular $2$-cycle ($\partial_2(z) = 0$), then `dyerFreePUnitHom y₀ z` composes
with $\partial_2$ to zero. -/
theorem dyerFreePUnitHom_comp_d_eq_zero
    {z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2}
    (hz : ((universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1).hom z = 0) :
    dyerFreePUnitHom y₀ z ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0 := by
  apply Rep.free_ext
  intro u
  cases u
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    dyerFreePUnitHom_apply_single, hz]
  simp

/-- If `z` admits a $\mathbb{Z}[\pi_1(Y, y_0)]$-linear functional
$s : C_2(\widetilde Y; \mathbb{Z}) \to \mathbb{Z}[\pi_1(Y, y_0)]$ with $s(z) = 1$, then
`dyerFreePUnitHom y₀ z` is a split monomorphism. -/
theorem isSplitMono_dyerFreePUnitHom
    {z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2}
    {s : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      Rep.leftRegular ℤ (FundamentalGroup Y y₀)}
    (hs : s.hom z = MonoidAlgebra.single 1 1) :
    IsSplitMono (dyerFreePUnitHom y₀ z) := by
  refine ⟨⟨⟨s ≫ (freePUnitIsoLeftRegular ℤ (FundamentalGroup Y y₀)).inv, ?_⟩⟩⟩
  apply Rep.free_ext
  intro u
  cases u
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, dyerFreePUnitHom_apply_single, hs,
    freePUnitIsoLeftRegular_inv_single]
  rfl

/-- **Dyer's single-$3$-cell attachment from a split cellular $2$-cycle**: given a finite
path-connected Hausdorff $2$-complex `Y` with basepoint `y₀`, a cellular $2$-cycle
$z \in C_2(\widetilde Y; \mathbb{Z})$ with $\partial_2(z) = 0$, and a
$\mathbb{Z}[\pi_1(Y, y_0)]$-linear splitting functional $s$ with $s(z) = 1$, there exists a finite
path-connected Hausdorff D2 $3$-complex `X` with basepoint `x₀` such that
$\pi_1(X, x_0) \simeq^* \pi_1(Y, y_0)$, $\chi(X) = \chi(Y) - 1$, `X` has the same number of
$m$-cells as `Y` for $m < 3$, and `X` has exactly one $3$-cell. -/
theorem exists_dyerThreeComplex_of_splitTwoCycle
    (hdimY : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Y) n))
    (z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2)
    (hz : ((universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1).hom z = 0)
    (s : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      Rep.leftRegular ℤ (FundamentalGroup Y y₀))
    (hs : s.hom z = MonoidAlgebra.single 1 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (@univ X))
      (_ : RelCWComplex.Finite (@univ X)) (_ : PathConnectedSpace X) (x₀ : X),
      (∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) ∧
      (∀ ⦃m : ℕ⦄, m < 3 → Nat.card (cell (univ : Set X) m) = Nat.card (cell (univ : Set Y) m)) ∧
      Nat.card (cell (univ : Set X) 3) = 1 ∧
      IsD2Complex X ∧
      Nonempty (FundamentalGroup X x₀ ≃* FundamentalGroup Y y₀) ∧
      cwEulerChar (univ : Set X) = cwEulerChar (univ : Set Y) - 1 := by
  let e₂' := dyerFreePUnitHom y₀ z
  have hcycle : e₂' ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0 :=
    dyerFreePUnitHom_comp_d_eq_zero y₀ hz
  have hsplit : IsSplitMono e₂' := isSplitMono_dyerFreePUnitHom y₀ hs
  let _ := cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle
  exact ⟨dyerThreeComplex y₀ e₂' hcycle, inferInstance, inferInstance,
    cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle,
    finite_cwComplexDyerThreeComplex y₀ hdimY e₂' hcycle,
    pathConnectedSpace_dyerThreeComplex y₀ e₂' hcycle,
    dyerIncl y₀ e₂' hcycle y₀,
    isEmpty_cell_dyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle,
    fun _ hm ↦ card_cell_dyerThreeComplex_of_lt_three y₀ hdimY e₂' hcycle hm,
    card_cell_dyerThreeComplex_three y₀ hdimY e₂' hcycle,
    isD2Complex_dyerThreeComplex y₀ hdimY e₂' hcycle hsplit,
    ⟨dyerFundamentalGroupMulEquiv y₀ e₂' hcycle⟩,
    cwEulerChar_dyerThreeComplex y₀ hdimY e₂' hcycle⟩

/-- **Dyer's single-$3$-cell attachment from a split monomorphism out of `Rep.leftRegular`**:
given a finite path-connected Hausdorff $2$-complex `Y` with basepoint `y₀` and a split
monomorphism `e : Rep.leftRegular ℤ (FundamentalGroup Y y₀) ⟶ C₂(Ỹ; ℤ)` with `e ≫ ∂₂ = 0`,
there exists a finite path-connected Hausdorff D2 $3$-complex `X` with basepoint `x₀` such that
$\pi_1(X, x_0) \simeq^* \pi_1(Y, y_0)$, $\chi(X) = \chi(Y) - 1$, `X` has the same number of
$m$-cells as `Y` for $m < 3$, and `X` has exactly one $3$-cell. -/
theorem exists_dyerThreeComplex_of_leftRegular
    (hdimY : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Y) n))
    (e : Rep.leftRegular ℤ (FundamentalGroup Y y₀) ⟶
      (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2)
    [IsSplitMono e]
    (he : e ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (@univ X))
      (_ : RelCWComplex.Finite (@univ X)) (_ : PathConnectedSpace X) (x₀ : X),
      (∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) ∧
      (∀ ⦃m : ℕ⦄, m < 3 → Nat.card (cell (univ : Set X) m) = Nat.card (cell (univ : Set Y) m)) ∧
      Nat.card (cell (univ : Set X) 3) = 1 ∧
      IsD2Complex X ∧
      Nonempty (FundamentalGroup X x₀ ≃* FundamentalGroup Y y₀) ∧
      cwEulerChar (univ : Set X) = cwEulerChar (univ : Set Y) - 1 := by
  let z : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 := e.hom (MonoidAlgebra.single 1 1)
  have hz : ((universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1).hom z = 0 := by
    have h := congrArg (fun f ↦ f.hom (MonoidAlgebra.single 1 1)) he
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
    simpa [z] using h
  have hs : (retraction e).hom z = MonoidAlgebra.single 1 1 := by
    have h := congrArg (fun f ↦ f.hom (MonoidAlgebra.single 1 1)) (IsSplitMono.id e)
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply] at h
    exact h
  exact exists_dyerThreeComplex_of_splitTwoCycle y₀ hdimY z hz (retraction e) hs

end SplitTwoCycle

section Obstruction

/-- **Euler-characteristic obstruction to homotopy equivalence of finite CW complexes**:
if $X$ is a finite path-connected Hausdorff CW complex and $Z$ is a finite Hausdorff CW complex
such that whenever $Z$ is path-connected with $\pi_1(Z, z_0) \simeq^* \pi_1(X, x_0)$ one has
$\chi(X) < \chi(Z)$, then $X$ is not homotopy equivalent to $Z$. -/
theorem isEmpty_homotopyEquiv_twoComplex_of_cwEulerChar_lt
    {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
    [RelCWComplex.Finite (@univ X)] [PathConnectedSpace X] (x₀ : X)
    {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (@univ Z)]
    [RelCWComplex.Finite (@univ Z)]
    (hmin : ∀ [PathConnectedSpace Z] (z₀ : Z),
        Nonempty (FundamentalGroup Z z₀ ≃* FundamentalGroup X x₀) →
        cwEulerChar (univ : Set X) < cwEulerChar (univ : Set Z)) :
    IsEmpty (X ≃ₕ Z) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : PathConnectedSpace Z := e.pathConnectedSpace
  have hpi1 : Nonempty (FundamentalGroup Z (e.toFun x₀) ≃* FundamentalGroup X x₀) :=
    ⟨(e.fundamentalGroupMulEquiv x₀).symm⟩
  have hlt := hmin (e.toFun x₀) hpi1
  have _ : FiniteCWType X :=
    (Homeomorph.Set.univ X).symm.finiteCWType
  have _ : FiniteCWType Z :=
    (Homeomorph.Set.univ Z).symm.finiteCWType
  have heq : cwEulerChar (univ : Set X) = cwEulerChar (univ : Set Z) := by
    rw [← eulerChar_eq_cwEulerChar (Homeomorph.Set.univ X).symm.toHomotopyEquiv,
      ← eulerChar_eq_cwEulerChar (Homeomorph.Set.univ Z).symm.toHomotopyEquiv]
    exact e.eulerChar_eq
  exact ne_of_lt hlt heq

end Obstruction

end TauCeti
