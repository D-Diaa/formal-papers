/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.CWComplex.RegularCW
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective

import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Signed Incidence Calculus and Codimension-Two Pairing on Regular CW Complexes

For a regular relative CW complex `(C, D)` in a Hausdorff space `X` (`RelCWComplex.IsRegular C`),
attaching maps are closed embeddings, open cells are either disjoint from or wholly contained in
adjacent-dimension cell frontiers, and cellular incidence numbers reduce to signed combinatorial
invariants of the face poset `FacePoset C`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.Cellular.cellFrontierSubcomplex`: the frontier of a cell
  `e : FacePoset C` as a subcomplex of `C` under `HasCellClosureProperty C`.
* `PaperLib.AlgebraicTopology.Cellular.integralCellularIncidence`: the integral cellular incidence
  number `[j : i]_ℤ ∈ ℤ` defined via universe-lifted integer coefficients `ULift.{w} ℤ`.
* `PaperLib.AlgebraicTopology.Cellular.codimTwoCells`: the `Finset` of intermediate `(n + 1)`-cells
  strictly between an `n`-cell `k` and an `(n + 2)`-cell `j` in `FacePoset C`.
* `PaperLib.AlgebraicTopology.Cellular.codimTwoCellsEquivIoo`: canonical bijection between
  `codimTwoCells C n k j` and the open face-poset interval `Set.Ioo ⟨n, k⟩ ⟨n + 2, j⟩`.

## Main results

* `PaperLib.AbstractSimplicialComplex.isRegular_realizationCWComplex`: every simplicial realization
  `realizationCWComplex K` of an abstract simplicial complex with linearly ordered vertices is a
  regular CW complex.
* `PaperLib.AlgebraicTopology.Cellular.openCell_subset_cellFrontier_iff_nonempty_inter`,
  `PaperLib.AlgebraicTopology.Cellular.facePoset_lt_succ_iff_nonempty_inter`,
  `PaperLib.AlgebraicTopology.Cellular.cellAttachingMap_injective`: adjacent-dimension open-cell
  frontier dichotomy and injectivity of attaching maps in Hausdorff regular relative CW complexes.
* `PaperLib.AlgebraicTopology.Cellular.cellularIncidence_eq_zero_of_disjoint`,
  `PaperLib.AlgebraicTopology.Cellular.cellularIncidence_eq_zero_of_not_lt`,
  `PaperLib.AlgebraicTopology.Cellular.isUnit_cellularIncidence_of_lt`,
  `PaperLib.AlgebraicTopology.Cellular.integralCellularIncidence_eq_one_or_neg_one_of_lt`,
  `PaperLib.AlgebraicTopology.Cellular.integralCellularIncidence_mem_sign_set`: signed
  `{-1, 0, +1}` incidence trichotomy over `ℤ` and unit/zero dichotomy over arbitrary unital rings.
* `PaperLib.AlgebraicTopology.Cellular.mem_support_cellularBoundaryColumn_iff`,
  `PaperLib.AlgebraicTopology.Cellular.support_cellularBoundaryColumn_eq`: ring-independence of the
  support of regular cellular boundary columns over nontrivial rings.
* `PaperLib.AlgebraicTopology.Cellular.exists_endpoints_integralCellularIncidence_zero`,
  `PaperLib.AlgebraicTopology.Cellular.finsum_integralCellularIncidence_zero`: endpoint sign pair
  and augmentation vanishing for `1`-cells of a regular CW complex.
* `PaperLib.AlgebraicTopology.Cellular.sum_codimTwoCells_integralCellularIncidence_mul`,
  `PaperLib.AlgebraicTopology.Cellular.sum_codimTwoCells_cellularIncidence_mul`,
  `PaperLib.AlgebraicTopology.Cellular.card_filter_pos_eq_card_filter_neg_codimTwoCells`,
  `PaperLib.AlgebraicTopology.Cellular.even_card_codimTwoCells`,
  `PaperLib.AlgebraicTopology.Cellular.even_natCard_Ioo_codimTwo`,
  `PaperLib.AlgebraicTopology.Cellular.integralCellularIncidence_mul_eq_neg_of_codimTwoCells_pair`,
  `PaperLib.AlgebraicTopology.Cellular.cellularIncidence_mul_add_eq_zero_of_codimTwoCells_pair`:
  codimension-two incidence cancellation, evenness parity of codimension-two intervals, and the
  diamond sign-cancellation law.
* `PaperLib.AlgebraicTopology.Cellular.hasCellClosureProperty_sphere_not_isUnit_incidence`,
  `PaperLib.AlgebraicTopology.Cellular.not_mem_sign_set_realProjectiveSpace_two`: sharpness of
  regularity on the minimal CW structures of `S¹` and `ℝP²`.

## References

* William S. Massey, *Singular Homology Theory*, Springer-Verlag, New York (1980),
  doi:10.1007/978-1-4684-9231-6.
* Albert T. Lundell and Stephen Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold /
  Springer (1969), doi:10.1007/978-1-4684-6254-8.
* Rudolf Fritsch and Renzo A. Piccinini, *Cellular Structures in Topology*, Cambridge University
  Press (1990), doi:10.1017/cbo9780511983948.
* Anders Björner, *Posets, Regular CW Complexes and Bruhat Order*, European Journal of
  Combinatorics 5(1) (1984), 7–16, doi:10.1016/s0195-6698(84)80012-8.

## Tags

CW complex, regular CW complex, face poset, cellular incidence, cellular homology, diamond property
-/

public section

noncomputable section

open CategoryTheory Function Metric Set Topology Topology.RelCWComplex

universe w

/-! ### 1. Simplicial Regularity, Adjacent-Dimension Dichotomy, and Cell-Frontier Subcomplexes -/

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

/-- Every simplicial realization `realizationCWComplex K` of an abstract simplicial complex with
linearly ordered vertices is a regular CW complex. -/
theorem isRegular_realizationCWComplex {ι : Type*} [LinearOrder ι]
    (K : _root_.AbstractSimplicialComplex ι) :
    let _ : CWComplex (univ : Set (Realization K)) := realizationCWComplex K
    CWComplex.IsRegular (univ : Set (Realization K)) := by
  let _ : CWComplex (univ : Set (Realization K)) := realizationCWComplex K
  rw [CWComplex.isRegular_iff_injOn]
  intro n i
  obtain ⟨c, rfl⟩ := (realizationCellEquiv K n).symm.surjective i
  rw [map_realizationCellEquiv_symm]
  exact c.injOn_characteristicMap_closedBall

end PaperLib.AbstractSimplicialComplex

namespace PaperLib.AlgebraicTopology.Cellular

open TauCeti

section RegularDichotomy

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D]

/-- In a Hausdorff regular relative CW complex, if an open `n`-cell meets the frontier of an
`(n + 1)`-cell, then that entire open `n`-cell lies inside the frontier. -/
theorem openCell_subset_cellFrontier_of_nonempty_inter [RelCWComplex.IsRegular C]
    {n : ℕ} {i : cell C n} {j : cell C (n + 1)}
    (hne : (openCell (C := C) n i ∩ cellFrontier (C := C) (n + 1) j).Nonempty) :
    openCell (C := C) n i ⊆ cellFrontier (C := C) (n + 1) j := by
  classical
  set F : Set X := cellFrontier (C := C) (n + 1) j
  let T : Set (openCell (C := C) n i) := Subtype.val ⁻¹' F
  have hT_ne : T.Nonempty := let ⟨x, hxo, hxF⟩ := hne; ⟨⟨x, hxo⟩, hxF⟩
  have hT_closed : IsClosed T := isClosed_cellFrontier.preimage continuous_subtype_val
  have hT_open : IsOpen T := by
    let φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ F :=
      cellFrontierHomeomorphEuclidean (C := C) (n + 1) j
    let ψ : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ openCell (C := C) n i :=
      openCellHomeomorphEuclidean (C := C) n i
    let V : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (fun u ↦ (φ u : X)) ⁻¹' openCell (C := C) n i
    have hV_open : IsOpen V :=
      (isOpen_preimage_val_openCell n (cellFrontier_subset_skeletonLT (n + 1) j) i).preimage
        φ.continuous
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    let f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n) := fun u ↦
      if hu : (φ u : X) ∈ openCell (C := C) n i then
        (ψ.symm ⟨(φ u : X), hu⟩ : EuclideanSpace ℝ (Fin n))
      else 0
    have hf_cont : ContinuousOn f V := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp <| ψ.symm.continuous.comp <|
        (continuous_subtype_val.comp (φ.continuous.comp continuous_subtype_val)).subtype_mk
          fun v : ↥V ↦ v.2).congr fun v ↦ by
        have hv : (φ v.1 : X) ∈ openCell (C := C) n i := v.2
        simp [f, dite_eq_left hv]
    have hf_inj : InjOn f V := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have h₁ : (φ u₁ : X) ∈ openCell (C := C) n i := hu₁
      have h₂ : (φ u₂ : X) ∈ openCell (C := C) n i := hu₂
      simp only [f, dite_eq_left h₁, dite_eq_left h₂] at heq
      have hval : (φ u₁ : X) = (φ u₂ : X) :=
        congrArg (Subtype.val : openCell (C := C) n i → X) (ψ.symm.injective (Subtype.ext heq))
      exact φ.injective (Subtype.ext hval)
    have himg_open : IsOpen (f '' V) :=
      hV_open.image_of_continuousOn_of_injOn
        (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) hf_cont hf_inj rfl
    have hT_eq : T = (fun z : openCell (C := C) n i ↦
        (ψ.symm z : EuclideanSpace ℝ (Fin n))) ⁻¹' (f '' V) := by
      ext z; simp only [T, mem_preimage, mem_image]
      refine ⟨fun hzF ↦ ?_, fun ⟨u, huV, huEq⟩ ↦ ?_⟩
      · have hval : (φ (φ.symm ⟨z.1, hzF⟩) : X) = z.1 :=
          congrArg Subtype.val (φ.apply_symm_apply ⟨z.1, hzF⟩)
        have hmem : (φ (φ.symm ⟨z.1, hzF⟩) : X) ∈ openCell (C := C) n i := hval.symm ▸ z.2
        refine ⟨φ.symm ⟨z.1, hzF⟩, hmem, ?_⟩
        simp only [f, dite_eq_left hmem]
        exact congrArg (fun p : openCell (C := C) n i ↦ (ψ.symm p : EuclideanSpace ℝ (Fin n)))
          (Subtype.ext hval)
      · have hu : (φ u : X) ∈ openCell (C := C) n i := huV
        simp only [f, dite_eq_left hu] at huEq
        exact congrArg (Subtype.val : openCell (C := C) n i → X)
          (ψ.symm.injective (Subtype.ext huEq)) ▸ (φ u).2
    rw [hT_eq]; exact himg_open.preimage (continuous_subtype_val.comp ψ.symm.continuous)
  have : ConnectedSpace (openCell (C := C) n i) :=
    have : ConnectedSpace (ball (0 : Fin n → ℝ) 1) := isConnected_iff_connectedSpace.mp
      ((convex_ball (0 : Fin n → ℝ) 1).isConnected (nonempty_ball.mpr zero_lt_one))
    (openCellHomeomorph (C := C) n i).surjective.connectedSpace
      (openCellHomeomorph (C := C) n i).continuous
  have hTuniv : T = univ := IsClopen.eq_univ ⟨hT_closed, hT_open⟩ hT_ne
  exact fun x hx ↦ show (⟨x, hx⟩ : openCell (C := C) n i) ∈ T from hTuniv ▸ trivial

/-- In a Hausdorff regular relative CW complex, an open `n`-cell is contained in the frontier of
an `(n + 1)`-cell if and only if their intersection is nonempty. -/
theorem openCell_subset_cellFrontier_iff_nonempty_inter [RelCWComplex.IsRegular C]
    {n : ℕ} {i : cell C n} {j : cell C (n + 1)} :
    openCell (C := C) n i ⊆ cellFrontier (C := C) (n + 1) j ↔
      (openCell (C := C) n i ∩ cellFrontier (C := C) (n + 1) j).Nonempty :=
  ⟨fun h ↦ let ⟨x, hx⟩ := openCell_nonempty (C := C) n i; ⟨x, hx, h hx⟩,
    openCell_subset_cellFrontier_of_nonempty_inter C⟩

/-- In a Hausdorff regular relative CW complex, `(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩` if and only
if `openCell n i` meets `cellFrontier (n + 1) j`. -/
theorem facePoset_lt_succ_iff_nonempty_inter [RelCWComplex.IsRegular C]
    {n : ℕ} {i : cell C n} {j : cell C (n + 1)} :
    (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ ↔
      (openCell (C := C) n i ∩ cellFrontier (C := C) (n + 1) j).Nonempty := by
  rw [FacePoset.lt_iff_openCell_subset_cellFrontier, FacePoset.openCell_def,
    FacePoset.cellFrontier_def, openCell_subset_cellFrontier_iff_nonempty_inter C]

/-- Every attaching map `cellAttachingMap j` in a Hausdorff regular relative CW complex is
injective. -/
theorem cellAttachingMap_injective [RelCWComplex.IsRegular C] {n : ℕ} (j : cell C n) :
    Injective (cellAttachingMap (C := C) j) := by
  intro z₁ z₂ h
  have hval : (cellAttachingMap (C := C) j z₁ : X) = (cellAttachingMap (C := C) j z₂ : X) :=
    congrArg Subtype.val h
  rw [coe_cellAttachingMap_apply, coe_cellAttachingMap_apply] at hval
  have heq : diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n z₁) =
      diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n z₂) :=
    Subtype.ext <| injOn_map_closedBall (C := C) n j
      (diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n z₁)).2
      (diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n z₂)).2 hval
  exact ((TopCat.mono_iff_injective (TopCat.diskBoundaryInclusion n)).mp inferInstance)
    ((diskHomeomorphClosedBall n).injective heq)

end RegularDichotomy

section CellFrontierSubcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [CWComplex.HasCellClosureProperty C]

/-- Under `HasCellClosureProperty` (in particular for any Hausdorff regular CW complex), the
frontier of any cell `e : FacePoset C` is a subcomplex of `C` consisting of all strict faces
`e' < e`. -/
def cellFrontierSubcomplex (e : FacePoset C) : Subcomplex C where
  carrier := e.cellFrontier
  I m := {i : cell C m | (⟨m, i⟩ : FacePoset C) < e}
  closed' := by rw [FacePoset.cellFrontier_def]; exact isClosed_cellFrontier
  union' := by
    rw [empty_union]
    refine subset_antisymm (iUnion₂_subset fun m i ↦ ?_) ?_
    · have h := FacePoset.lt_iff_openCell_subset_cellFrontier.mp i.2
      rwa [FacePoset.openCell_def] at h
    · rw [CWComplex.cellFrontier_eq_iUnion_openCell]
      refine iUnion₂_subset fun e' hlt ↦ subset_iUnion_of_subset e'.dim
        (subset_iUnion_of_subset ⟨e'.index, hlt⟩ ?_)
      rw [FacePoset.openCell_def]

/-- The underlying carrier of `cellFrontierSubcomplex C e` is `e.cellFrontier`. -/
@[simp, grind =]
theorem coe_cellFrontierSubcomplex (e : FacePoset C) :
    (cellFrontierSubcomplex C e : Set X) = e.cellFrontier := (rfl)

/-- The `m`-cells of `cellFrontierSubcomplex C e` are the `m`-cells strictly below `e`. -/
@[simp, grind =]
theorem cellFrontierSubcomplex_I (e : FacePoset C) (m : ℕ) :
    (cellFrontierSubcomplex C e).I m = {i : cell C m | (⟨m, i⟩ : FacePoset C) < e} := (rfl)

/-- The frontier subcomplex of `e` has no cells in dimensions `m ≥ e.dim`. -/
theorem isEmpty_cell_cellFrontierSubcomplex_of_le (e : FacePoset C) {m : ℕ} (hm : e.dim ≤ m) :
    IsEmpty (cell (cellFrontierSubcomplex C e : Set X) m) :=
  ⟨fun i ↦ not_lt_of_ge hm (FacePoset.dim_lt_of_lt i.2)⟩

end CellFrontierSubcomplex

/-! ### 2. Signed `{-1, 0, +1}` Incidence Trichotomy and Boundary Support Independence -/

section IncidenceTrichotomy

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D]

/-- The **integral cellular incidence number** `[j : i]_ℤ ∈ ℤ` of an `n`-cell `i` and an
`(n + 1)`-cell `j`, defined via universe-lifted integer coefficients `ULift.{w} ℤ`. -/
def integralCellularIncidence (n : ℕ) (i : cell C n) (j : cell C (n + 1)) : ℤ :=
  (cellularIncidence C (ULift.{w} ℤ) n i j).down

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.Cellular.integralCellularIncidence`. -/
theorem integralCellularIncidence_def (n : ℕ) (i : cell C n) (j : cell C (n + 1)) :
    integralCellularIncidence C n i j = (cellularIncidence C (ULift.{w} ℤ) n i j).down := (rfl)

/-- In any Hausdorff relative CW complex, if `openCell n i` is disjoint from
`cellFrontier (n + 1) j`, then the cellular incidence coefficient `[j : i]_R` vanishes. -/
theorem cellularIncidence_eq_zero_of_disjoint (R : Type w) [Ring R] {n : ℕ} {i : cell C n}
    {j : cell C (n + 1)}
    (h : Disjoint (openCell (C := C) n i) (cellFrontier (C := C) (n + 1) j)) :
    cellularIncidence C R n i j = 0 := by
  obtain ⟨x₀, hx₀⟩ := openCell_nonempty (C := C) n i
  let x : skeletonObj C (n + 1) := ⟨x₀, openCell_subset_skeletonLT n i hx₀⟩
  exact cellularIncidence_eq_zero_of_not_mem_cellFrontier C R x hx₀ j
    (h.notMem_of_mem_left hx₀)

variable [RelCWComplex.IsRegular C]

/-- In a Hausdorff regular relative CW complex, `[j : i]_R = 0` whenever
`¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩)`. -/
theorem cellularIncidence_eq_zero_of_not_lt (R : Type w) [Ring R] {n : ℕ} {i : cell C n}
    {j : cell C (n + 1)} (h : ¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩)) :
    cellularIncidence C R n i j = 0 := by
  refine cellularIncidence_eq_zero_of_disjoint C R (Set.disjoint_iff_inter_eq_empty.mpr ?_)
  exact Set.not_nonempty_iff_eq_empty.mp fun hne ↦
    h ((facePoset_lt_succ_iff_nonempty_inter C).mpr hne)

/-- In a Hausdorff regular relative CW complex, the integral cellular incidence number vanishes
whenever `¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩)`. -/
theorem integralCellularIncidence_eq_zero_of_not_lt {n : ℕ} {i : cell C n} {j : cell C (n + 1)}
    (h : ¬ ((⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩)) :
    integralCellularIncidence C n i j = 0 := by
  rw [integralCellularIncidence_def, cellularIncidence_eq_zero_of_not_lt C (ULift.{w} ℤ) h]
  rfl

/-- In a Hausdorff regular relative CW complex, `[j : i]_R` is a unit of `R` whenever
`(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem isUnit_cellularIncidence_of_lt (R : Type w) [Ring R] {n : ℕ} {i : cell C n}
    {j : cell C (n + 1)} (h : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) :
    IsUnit (cellularIncidence C R n i j) := by
  have hi : openCell (C := C) n i ⊆ cellFrontier (C := C) (n + 1) j := by
    have hsub := FacePoset.lt_iff_openCell_subset_cellFrontier.mp h
    rwa [FacePoset.openCell_def, FacePoset.cellFrontier_def] at hsub
  cases n with
  | zero => exact isUnit_cellularIncidence_zero_of_injective C R (cellAttachingMap_injective C j) hi
  | succ m => exact isUnit_cellularIncidence_of_injective C R (cellAttachingMap_injective C j) hi

/-- In a Hausdorff regular relative CW complex, `integralCellularIncidence C n i j` is a unit of
`ℤ` whenever `(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem isUnit_integralCellularIncidence_of_lt {n : ℕ} {i : cell C n} {j : cell C (n + 1)}
    (h : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) :
    IsUnit (integralCellularIncidence C n i j) := by
  rw [integralCellularIncidence_def]
  let eUL : ULift.{w} ℤ ≃+* ℤ := ULift.ringEquiv
  exact (isUnit_cellularIncidence_of_lt C (ULift.{w} ℤ) h).map eUL.toRingHom

/-- In a Hausdorff regular relative CW complex, `integralCellularIncidence C n i j` is `1` or
`-1` whenever `(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem integralCellularIncidence_eq_one_or_neg_one_of_lt {n : ℕ} {i : cell C n}
    {j : cell C (n + 1)} (h : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) :
    integralCellularIncidence C n i j = 1 ∨ integralCellularIncidence C n i j = -1 :=
  Int.isUnit_iff.mp (isUnit_integralCellularIncidence_of_lt C h)

/-- When `(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`, `(integralCellularIncidence C n i j) ^ 2 = 1`. -/
theorem sq_integralCellularIncidence_of_lt {n : ℕ} {i : cell C n} {j : cell C (n + 1)}
    (h : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩) :
    integralCellularIncidence C n i j ^ 2 = 1 := by
  rcases integralCellularIncidence_eq_one_or_neg_one_of_lt C h with h1 | h1 <;> simp [h1]

/-- Every integral cellular incidence number of a Hausdorff regular relative CW complex lies in
`{-1, 0, 1}`. -/
theorem integralCellularIncidence_mem_sign_set (n : ℕ) (i : cell C n) (j : cell C (n + 1)) :
    integralCellularIncidence C n i j ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases h : (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩
  · rcases integralCellularIncidence_eq_one_or_neg_one_of_lt C h with h1 | h1 <;> simp [h1]
  · simp [integralCellularIncidence_eq_zero_of_not_lt C h]

/-- Over a nontrivial unital ring `R`, `[j : i]_R ≠ 0` if and only if
`(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem cellularIncidence_ne_zero_iff_lt (R : Type w) [Ring R] [Nontrivial R] {n : ℕ}
    {i : cell C n} {j : cell C (n + 1)} :
    cellularIncidence C R n i j ≠ 0 ↔ (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ :=
  ⟨fun hne ↦ by_contra fun h ↦ hne (cellularIncidence_eq_zero_of_not_lt C R h),
    fun h ↦ (isUnit_cellularIncidence_of_lt C R h).ne_zero⟩

/-- Over a nontrivial unital ring `R`, `IsUnit ([j : i]_R)` if and only if
`(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem isUnit_cellularIncidence_iff_lt (R : Type w) [Ring R] [Nontrivial R] {n : ℕ}
    {i : cell C n} {j : cell C (n + 1)} :
    IsUnit (cellularIncidence C R n i j) ↔ (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ :=
  ⟨fun hu ↦ (cellularIncidence_ne_zero_iff_lt C R).mp hu.ne_zero,
    isUnit_cellularIncidence_of_lt C R⟩

/-- `integralCellularIncidence C n i j ≠ 0` if and only if
`(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem integralCellularIncidence_ne_zero_iff_lt {n : ℕ} {i : cell C n} {j : cell C (n + 1)} :
    integralCellularIncidence C n i j ≠ 0 ↔ (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ := by
  have hiff : cellularIncidence C (ULift.{w} ℤ) n i j ≠ 0 ↔
      integralCellularIncidence C n i j ≠ 0 := by
    rw [integralCellularIncidence_def]
    exact ⟨fun h h0 ↦ h (ULift.ext h0), fun h h0 ↦ h (congrArg ULift.down h0)⟩
  exact hiff.symm.trans (cellularIncidence_ne_zero_iff_lt C (ULift.{w} ℤ))

/-- Over any nontrivial ring `R`, the support of `cellularBoundaryColumn C R n j` consists
precisely of the `n`-cells `i` with `(⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩`. -/
theorem mem_support_cellularBoundaryColumn_iff (R : Type w) [Ring R] [Nontrivial R] {n : ℕ}
    {i : cell C n} {j : cell C (n + 1)} :
    i ∈ (cellularBoundaryColumn C R n j).support ↔ (⟨n, i⟩ : FacePoset C) < ⟨n + 1, j⟩ := by
  rw [Finsupp.mem_support_iff, cellularBoundaryColumn_apply, cellularIncidence_ne_zero_iff_lt C R]

/-- **Ring-independence of regular boundary support**: for any two nontrivial rings `R` and `S`,
`cellularBoundaryColumn C R n j` and `cellularBoundaryColumn C S n j` have identical support. -/
theorem support_cellularBoundaryColumn_eq (R S : Type w) [Ring R] [Nontrivial R] [Ring S]
    [Nontrivial S] (n : ℕ) (j : cell C (n + 1)) :
    (cellularBoundaryColumn C R n j).support = (cellularBoundaryColumn C S n j).support := by
  ext i
  rw [mem_support_cellularBoundaryColumn_iff C R, mem_support_cellularBoundaryColumn_iff C S]

end IncidenceTrichotomy

section EndpointIncidence

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [CWComplex.IsRegular C]

/-- On a Hausdorff regular CW complex, every `1`-cell `j` has two distinct incident `0`-cells
`i_-` and `i_+` carrying integral incidence signs `+1` and `-1`, while all other `0`-cells have
incidence `0`. -/
theorem exists_endpoints_integralCellularIncidence_zero (j : cell C 1) :
    ∃ i_minus i_plus : cell C 0, i_minus ≠ i_plus ∧
      (⟨0, i_minus⟩ : FacePoset C) < ⟨1, j⟩ ∧
      (⟨0, i_plus⟩ : FacePoset C) < ⟨1, j⟩ ∧
      integralCellularIncidence C 0 i_minus j = 1 ∧
      integralCellularIncidence C 0 i_plus j = -1 ∧
      ∀ i : cell C 0, i ≠ i_minus → i ≠ i_plus → integralCellularIncidence C 0 i j = 0 := by
  classical
  have hcell (p : TopCat.diskBoundary.{w} 1) :
      ∃ i₀ : cell C 0, ((cellAttachingMap (C := C) j p : skeletonObj C 1) : X) ∈
        openCell (C := C) 0 i₀ := by
    obtain ⟨m, hm, i₀, hx₀⟩ := CWComplex.mem_skeletonLT_iff.mp (cellAttachingMap (C := C) j p).2
    obtain rfl : m = 0 := by
      have hm' : m < 1 := by exact_mod_cast hm
      omega
    exact ⟨i₀, hx₀⟩
  obtain ⟨i_minus, hminus⟩ := hcell sphereMinus
  obtain ⟨i_plus, hplus⟩ := hcell spherePlus
  have hne : i_minus ≠ i_plus := fun heq ↦ by
    subst heq
    rw [openCell_zero_eq_singleton, mem_singleton_iff] at hminus hplus
    exact sphereMinus_ne_spherePlus
      (cellAttachingMap_injective C j (Subtype.ext (hminus.trans hplus.symm)))
  have hmem_iff (p : TopCat.diskBoundary.{w} 1) (i₀ i : cell C 0)
      (hp : ((cellAttachingMap (C := C) j p : skeletonObj C 1) : X) ∈ openCell (C := C) 0 i₀) :
      ((cellAttachingMap (C := C) j p : skeletonObj C 1) : X) ∈ openCell (C := C) 0 i ↔ i = i₀ :=
    ⟨fun hi ↦ by_contra fun hne' ↦
      (disjoint_openCell_of_ne (C := C) (show (⟨0, i⟩ : Σ n, cell C n) ≠ ⟨0, i₀⟩ from
        fun h ↦ hne' (eq_of_heq (Sigma.mk.inj_iff.mp h).2))).notMem_of_mem_left hi hp,
      fun h ↦ h ▸ hp⟩
  have hform (i : cell C 0) :
      integralCellularIncidence C 0 i j =
        (if i = i_minus then 1 else 0) - (if i = i_plus then 1 else 0) := by
    rw [integralCellularIncidence_def, cellularIncidence_zero C (ULift.{w} ℤ) i j,
      hmem_iff sphereMinus i_minus i hminus, hmem_iff spherePlus i_plus i hplus]
    split_ifs <;> rfl
  have hm_val : integralCellularIncidence C 0 i_minus j = 1 := by
    rw [hform i_minus]; simp [hne]
  have hp_val : integralCellularIncidence C 0 i_plus j = -1 := by
    rw [hform i_plus]; simp [hne.symm]
  refine ⟨i_minus, i_plus, hne,
    (integralCellularIncidence_ne_zero_iff_lt C).mp (by rw [hm_val]; decide),
    (integralCellularIncidence_ne_zero_iff_lt C).mp (by rw [hp_val]; decide),
    hm_val, hp_val, fun i h1 h2 ↦ ?_⟩
  rw [hform i]; simp [h1, h2]

/-- **Endpoint augmentation identity**: on a Hausdorff regular CW complex, the sum of the
integral incidence numbers over all `0`-cells in the boundary of any `1`-cell vanishes. -/
theorem finsum_integralCellularIncidence_zero (j : cell C 1) :
    ∑ᶠ i : cell C 0, integralCellularIncidence C 0 i j = 0 := by
  classical
  obtain ⟨i_minus, i_plus, hne, _, _, hm_val, hp_val, hother⟩ :=
    exists_endpoints_integralCellularIncidence_zero C j
  have hsupp : Function.support (fun i : cell C 0 ↦ integralCellularIncidence C 0 i j) ⊆
      ({i_minus, i_plus} : Finset (cell C 0)) := by
    intro i hi
    rw [Function.mem_support] at hi
    by_cases h1 : i = i_minus
    · simp [h1]
    · by_cases h2 : i = i_plus
      · simp [h2]
      · exact absurd (hother i h1 h2) hi
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hne, hm_val, hp_val, add_neg_cancel]

end EndpointIncidence

/-! ### 3. Codimension-Two Intervals, Evenness Parity, and the Diamond Sign-Cancellation Law -/

section CodimTwoDiamond

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D]

/-- The `Finset` of intermediate `(n + 1)`-cells `i` lying strictly between an `n`-cell `k` and an
`(n + 2)`-cell `j` in `FacePoset C`. -/
def codimTwoCells (n : ℕ) (k : cell C n) (j : cell C (n + 2)) : Finset (cell C (n + 1)) := by
  classical
  exact {i ∈ (cellularBoundaryColumn C (ULift.{w} ℤ) (n + 1) j).support |
    (⟨n, k⟩ : FacePoset C) < ⟨n + 1, i⟩}

/-- Definitional characterization of `PaperLib.AlgebraicTopology.Cellular.codimTwoCells` as a
`Finset.filter`. -/
lemma codimTwoCells_def (n : ℕ) (k : cell C n) (j : cell C (n + 2))
    [DecidablePred fun i : cell C (n + 1) ↦ (⟨n, k⟩ : FacePoset C) < ⟨n + 1, i⟩] :
    codimTwoCells C n k j =
      {i ∈ (cellularBoundaryColumn C (ULift.{w} ℤ) (n + 1) j).support |
        (⟨n, k⟩ : FacePoset C) < ⟨n + 1, i⟩} := by
  ext i
  simp [codimTwoCells]

variable [RelCWComplex.IsRegular C]

/-- An `(n + 1)`-cell `i` belongs to `codimTwoCells C n k j` if and only if
`⟨n, k⟩ < ⟨n + 1, i⟩` and `⟨n + 1, i⟩ < ⟨n + 2, j⟩` in `FacePoset C`. -/
@[simp, grind =]
theorem mem_codimTwoCells_iff {n : ℕ} {k : cell C n} {j : cell C (n + 2)} {i : cell C (n + 1)} :
    i ∈ codimTwoCells C n k j ↔
      (⟨n, k⟩ : FacePoset C) < ⟨n + 1, i⟩ ∧ (⟨n + 1, i⟩ : FacePoset C) < ⟨n + 2, j⟩ := by
  classical
  rw [codimTwoCells_def, Finset.mem_filter, mem_support_cellularBoundaryColumn_iff C (ULift.{w} ℤ),
    and_comm]

/-- Canonical bijection between `codimTwoCells C n k j` and the open face-poset interval
`Set.Ioo (⟨n, k⟩ : FacePoset C) ⟨n + 2, j⟩`: every cell strictly between dimensions `n` and
`n + 2` has dimension `n + 1`. -/
def codimTwoCellsEquivIoo (n : ℕ) (k : cell C n) (j : cell C (n + 2)) :
    codimTwoCells C n k j ≃ Set.Ioo (⟨n, k⟩ : FacePoset C) ⟨n + 2, j⟩ where
  toFun i := ⟨⟨n + 1, i.1⟩, (mem_codimTwoCells_iff C).mp i.2⟩
  invFun e :=
    have hdim : e.1.dim = n + 1 := by
      have h1 := FacePoset.dim_lt_of_lt e.2.1
      have h2 := FacePoset.dim_lt_of_lt e.2.2
      change n < e.1.dim at h1
      change e.1.dim < n + 2 at h2
      omega
    ⟨hdim ▸ e.1.index, (mem_codimTwoCells_iff C).mpr (by
      rcases e with ⟨⟨d, idx⟩, hlt1, hlt2⟩
      dsimp at hdim
      subst hdim
      exact ⟨hlt1, hlt2⟩)⟩
  left_inv i := Subtype.ext rfl
  right_inv e := by
    rcases e with ⟨⟨d, idx⟩, hlt1, hlt2⟩
    have h1 := FacePoset.dim_lt_of_lt hlt1
    have h2 := FacePoset.dim_lt_of_lt hlt2
    change n < d at h1
    change d < n + 2 at h2
    obtain rfl : d = n + 1 := by omega
    rfl

/-- `#(codimTwoCells C n k j)` equals `Nat.card (Set.Ioo (⟨n, k⟩ : FacePoset C) ⟨n + 2, j⟩)`. -/
theorem card_codimTwoCells_eq_natCard_Ioo (n : ℕ) (k : cell C n) (j : cell C (n + 2)) :
    (codimTwoCells C n k j).card =
      Nat.card (Set.Ioo (⟨n, k⟩ : FacePoset C) ⟨n + 2, j⟩) := by
  rw [← Fintype.card_coe (codimTwoCells C n k j), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (codimTwoCellsEquivIoo C n k j)

/-- **Integral codimension-two incidence relation**: the sum of `[j : i]_ℤ * [i : k]_ℤ` over
`codimTwoCells C n k j` vanishes. -/
@[simp]
theorem sum_codimTwoCells_integralCellularIncidence_mul (n : ℕ) (k : cell C n)
    (j : cell C (n + 2)) :
    ∑ i ∈ codimTwoCells C n k j,
      integralCellularIncidence C (n + 1) i j * integralCellularIncidence C n k i = 0 := by
  classical
  let eUL : ULift.{w} ℤ ≃+* ℤ := ULift.ringEquiv
  have hUL := congrArg eUL (sum_cellularIncidence_mul C (ULift.{w} ℤ) n k j)
  rw [map_sum, map_zero] at hUL
  have hUL' : (∑ i ∈ (cellularBoundaryColumn C (ULift.{w} ℤ) (n + 1) j).support,
      integralCellularIncidence C (n + 1) i j * integralCellularIncidence C n k i) = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hUL
    rw [map_mul]
    rfl
  rw [← hUL', codimTwoCells_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  have hnk : ¬ ((⟨n, k⟩ : FacePoset C) < ⟨n + 1, i⟩) := fun hk ↦ hnot ⟨hi, hk⟩
  rw [integralCellularIncidence_eq_zero_of_not_lt C hnk, mul_zero]

/-- **Codimension-two incidence relation over any unital ring `R`**:
`∑ i ∈ codimTwoCells C n k j, [j : i]_R * [i : k]_R = 0`. -/
@[simp]
theorem sum_codimTwoCells_cellularIncidence_mul (R : Type w) [Ring R] (n : ℕ) (k : cell C n)
    (j : cell C (n + 2)) :
    ∑ i ∈ codimTwoCells C n k j,
      cellularIncidence C R (n + 1) i j * cellularIncidence C R n k i = 0 := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Finset.sum_eq_zero fun _ _ ↦ Subsingleton.elim _ 0
  have hsum := sum_cellularIncidence_mul C R n k j
  have hsupp : (cellularBoundaryColumn C R (n + 1) j).support =
      (cellularBoundaryColumn C (ULift.{w} ℤ) (n + 1) j).support :=
    support_cellularBoundaryColumn_eq C R (ULift.{w} ℤ) (n + 1) j
  rw [← hsum, codimTwoCells_def, ← hsupp]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  have hnk : ¬ ((⟨n, k⟩ : FacePoset C) < ⟨n + 1, i⟩) := fun hk ↦ hnot ⟨hi, hk⟩
  rw [cellularIncidence_eq_zero_of_not_lt C R hnk, mul_zero]

/-- In any Hausdorff regular relative CW complex, the intermediate `(n + 1)`-cells with product
`[j : i]_ℤ * [i : k]_ℤ = +1` and those with product `-1` have equal cardinality, and each has
cardinality `(codimTwoCells C n k j).card / 2`. -/
theorem card_filter_pos_eq_card_filter_neg_codimTwoCells (n : ℕ) (k : cell C n)
    (j : cell C (n + 2)) :
    ({i ∈ codimTwoCells C n k j |
        integralCellularIncidence C (n + 1) i j * integralCellularIncidence C n k i = 1}).card =
      ({i ∈ codimTwoCells C n k j |
        integralCellularIncidence C (n + 1) i j * integralCellularIncidence C n k i = -1}).card ∧
    (codimTwoCells C n k j).card =
      2 * ({i ∈ codimTwoCells C n k j |
        integralCellularIncidence C (n + 1) i j *
          integralCellularIncidence C n k i = 1}).card := by
  classical
  let f : cell C (n + 1) → ℤ :=
    fun i ↦ integralCellularIncidence C (n + 1) i j * integralCellularIncidence C n k i
  let S := codimTwoCells C n k j
  let S_pos := {i ∈ S | f i = 1}
  let S_neg := {i ∈ S | f i = -1}
  have hpm : ∀ i ∈ S, f i = 1 ∨ f i = -1 := fun i hi ↦ by
    obtain ⟨hki, hij⟩ := (mem_codimTwoCells_iff C).mp hi
    rcases integralCellularIncidence_eq_one_or_neg_one_of_lt C hij with h1 | h1 <;>
      rcases integralCellularIncidence_eq_one_or_neg_one_of_lt C hki with h2 | h2 <;>
      simp [f, h1, h2]
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun i hpos hneg ↦ by
    rw [Finset.mem_filter] at hpos hneg
    omega
  have hunion : S_pos ∪ S_neg = S := by
    ext i
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hi ↦ (hpm i hi).elim (fun h1 ↦ Or.inl ⟨hi, h1⟩) (fun hm1 ↦ Or.inr ⟨hi, hm1⟩)⟩
  have hpos_sum : ∑ i ∈ S_pos, f i = (S_pos.card : ℤ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hneg_sum : ∑ i ∈ S_neg, f i = -(S_neg.card : ℤ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      nsmul_eq_mul, mul_neg_one]
  have hsum : (S_pos.card : ℤ) + -(S_neg.card : ℤ) = 0 := by
    rw [← hpos_sum, ← hneg_sum, ← Finset.sum_union hdisj, hunion]
    exact sum_codimTwoCells_integralCellularIncidence_mul C n k j
  have heq : S_pos.card = S_neg.card := by omega
  have hcard : S.card = 2 * S_pos.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← heq, two_mul]
  exact ⟨heq, hcard⟩

/-- **Codimension-two parity theorem**: in every Hausdorff regular relative CW complex, the number
of `(n + 1)`-cells strictly between any `n`-cell `k` and `(n + 2)`-cell `j` is even. -/
theorem even_card_codimTwoCells (n : ℕ) (k : cell C n) (j : cell C (n + 2)) :
    Even (codimTwoCells C n k j).card := by
  obtain ⟨_, h2⟩ := card_filter_pos_eq_card_filter_neg_codimTwoCells C n k j
  exact ⟨_, h2.trans (two_mul _)⟩

/-- Every open codimension-two interval `Set.Ioo ⟨n, k⟩ ⟨n + 2, j⟩` in `FacePoset C` of a Hausdorff
regular relative CW complex has even cardinality. -/
theorem even_natCard_Ioo_codimTwo (n : ℕ) (k : cell C n) (j : cell C (n + 2)) :
    Even (Nat.card (Set.Ioo (⟨n, k⟩ : FacePoset C) ⟨n + 2, j⟩)) := by
  rw [← card_codimTwoCells_eq_natCard_Ioo C n k j]
  exact even_card_codimTwoCells C n k j

/-- In a Hausdorff regular relative CW complex, an `n`-cell and an `(n + 2)`-cell can never have
exactly one `(n + 1)`-cell strictly between them. -/
theorem card_codimTwoCells_ne_one (n : ℕ) (k : cell C n) (j : cell C (n + 2)) :
    (codimTwoCells C n k j).card ≠ 1 := by
  obtain ⟨m, hm⟩ := even_card_codimTwoCells C n k j
  omega

/-- **Diamond sign-cancellation law over `ℤ`**: whenever `codimTwoCells C n k j` consists of two
distinct `(n + 1)`-cells `i₁ ≠ i₂`, the two two-step incidence products are negatives of one
another. -/
theorem integralCellularIncidence_mul_eq_neg_of_codimTwoCells_pair {n : ℕ} {k : cell C n}
    {j : cell C (n + 2)} {i₁ i₂ : cell C (n + 1)} (hne : i₁ ≠ i₂)
    (hpair : ∀ i, i ∈ codimTwoCells C n k j ↔ i = i₁ ∨ i = i₂) :
    integralCellularIncidence C (n + 1) i₁ j * integralCellularIncidence C n k i₁ =
      -(integralCellularIncidence C (n + 1) i₂ j * integralCellularIncidence C n k i₂) := by
  classical
  have hfeq : codimTwoCells C n k j = {i₁, i₂} := by ext i; simp [hpair]
  have hsum := sum_codimTwoCells_integralCellularIncidence_mul C n k j
  rw [hfeq, Finset.sum_pair hne] at hsum
  omega

/-- **Diamond sign-cancellation law over any unital ring `R`**: whenever `codimTwoCells C n k j`
consists of two distinct `(n + 1)`-cells `i₁ ≠ i₂`,
`[j : i₁]_R * [i₁ : k]_R + [j : i₂]_R * [i₂ : k]_R = 0`. -/
theorem cellularIncidence_mul_add_eq_zero_of_codimTwoCells_pair (R : Type w) [Ring R] {n : ℕ}
    {k : cell C n} {j : cell C (n + 2)} {i₁ i₂ : cell C (n + 1)} (hne : i₁ ≠ i₂)
    (hpair : ∀ i, i ∈ codimTwoCells C n k j ↔ i = i₁ ∨ i = i₂) :
    cellularIncidence C R (n + 1) i₁ j * cellularIncidence C R n k i₁ +
      cellularIncidence C R (n + 1) i₂ j * cellularIncidence C R n k i₂ = 0 := by
  classical
  have hfeq : codimTwoCells C n k j = {i₁, i₂} := by ext i; simp [hpair]
  have hsum := sum_codimTwoCells_cellularIncidence_mul C R n k j
  rwa [hfeq, Finset.sum_pair hne] at hsum

end CodimTwoDiamond

/-! ### 4. Domain-Authentic `[Nontrivial]` Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Sharpness of `IsRegular` vs `HasCellClosureProperty` on `S¹`**: `S¹` equipped with its
one-vertex, one-edge CW structure (`TauCeti.sphereCWComplex`) is `[Nontrivial]` and satisfies
`HasCellClosureProperty`, and its unique `0`-cell `c₀` lies strictly below its `1`-cell `c₁` in
`FacePoset`, yet `integralCellularIncidence S 0 c₀ c₁ = 0` (`¬ IsUnit`). -/
theorem hasCellClosureProperty_sphere_not_isUnit_incidence :
    let hcard : Fintype.card (Fin 2) = 0 + 1 + 1 := by decide
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := sphereCWComplex hcard
    let S : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
    Nontrivial S ∧ CWComplex.HasCellClosureProperty S ∧
      ∃ (c₀ : cell S 0) (c₁ : cell S 1),
        (⟨0, c₀⟩ : FacePoset S) < ⟨1, c₁⟩ ∧
        integralCellularIncidence S 0 c₀ c₁ = 0 := by
  intro hcard
  let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := sphereCWComplex hcard
  let S : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
  obtain ⟨hnt, hccp, _⟩ := Topology.CWComplex.hasCellClosureProperty_sphereCWComplex_not_isRegular 0
  have _ : CWComplex.HasCellClosureProperty S := hccp
  have hc0_card : Nat.card (cell S 0) = 1 := by simpa using nat_card_cell_sphereCWComplex hcard 0
  have hc1_card : Nat.card (cell S 1) = 1 := by simpa using nat_card_cell_sphereCWComplex hcard 1
  have _ : _root_.Finite (cell S 0) := Nat.finite_of_card_ne_zero (by omega)
  have _ : _root_.Finite (cell S 1) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨c₀⟩ : Nonempty (cell S 0) := (Finite.card_pos_iff (α := cell S 0)).mp (by omega)
  obtain ⟨c₁⟩ : Nonempty (cell S 1) := (Finite.card_pos_iff (α := cell S 1)).mp (by omega)
  have hc0_sub : Subsingleton (cell S 0) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hmem_c0 (p : TopCat.diskBoundary.{0} 1) :
      ((cellAttachingMap (C := S) c₁ p : skeletonObj S 1) : EuclideanSpace ℝ (Fin 2)) ∈
        openCell (C := S) 0 c₀ := by
    obtain ⟨m, hm, i₀, hx₀⟩ := CWComplex.mem_skeletonLT_iff.mp (cellAttachingMap (C := S) c₁ p).2
    obtain rfl : m = 0 := by
      have hm' : m < 1 := by exact_mod_cast hm
      omega
    exact hc0_sub.elim i₀ c₀ ▸ hx₀
  have hlt : (⟨0, c₀⟩ : FacePoset S) < ⟨1, c₁⟩ := by
    rw [FacePoset.lt_iff_openCell_subset_cellFrontier, FacePoset.openCell_def,
      FacePoset.cellFrontier_def, openCell_zero_eq_singleton, singleton_subset_iff]
    have hx := hmem_c0 sphereMinus
    rw [openCell_zero_eq_singleton, mem_singleton_iff] at hx
    exact hx ▸ (range_cellAttachingMap (C := S) c₁).subset ⟨sphereMinus, rfl⟩
  have hinc0 : integralCellularIncidence S 0 c₀ c₁ = 0 := by
    rw [integralCellularIncidence_def, cellularIncidence_zero S (ULift.{0} ℤ) c₀ c₁]
    simp [hmem_c0 sphereMinus, hmem_c0 spherePlus]
  exact ⟨hnt, hccp, c₀, c₁, hlt, hinc0⟩

/-- **Sharpness of `IsRegular` for `{-1, 0, 1}` incidence bounds on `ℝP²`**: on the `[Nontrivial]`
non-regular CW structure of `RealProjectiveSpace 2`, there exist a `1`-cell `c₁` and a `2`-cell
`c₂` whose integral cellular incidence number has absolute value `2`, hence lies outside
`{-1, 0, 1}`. -/
theorem not_mem_sign_set_realProjectiveSpace_two :
    let _ : CWComplex (univ : Set (RealProjectiveSpace 2)) := RealProjectiveSpace.cwComplex 2
    Nontrivial (RealProjectiveSpace 2) ∧
      ∃ (c₁ : cell (univ : Set (RealProjectiveSpace 2)) 1)
        (c₂ : cell (univ : Set (RealProjectiveSpace 2)) 2),
        integralCellularIncidence (univ : Set (RealProjectiveSpace 2)) 1 c₁ c₂ ∉
          ({-1, 0, 1} : Set ℤ) := by
  let _ : CWComplex (univ : Set (RealProjectiveSpace 2)) := RealProjectiveSpace.cwComplex 2
  obtain ⟨c₁⟩ : Nonempty (cell (univ : Set (RealProjectiveSpace 2)) 1) :=
    RealProjectiveSpace.nonempty_cell_cwComplex (n := 2) (m := 1) (by decide)
  obtain ⟨c₂⟩ : Nonempty (cell (univ : Set (RealProjectiveSpace 2)) 2) :=
    RealProjectiveSpace.nonempty_cell_cwComplex (n := 2) (m := 2) (by decide)
  have hnt : Nontrivial (RealProjectiveSpace 2) := by
    obtain ⟨x₁, hx₁⟩ := openCell_nonempty (C := (univ : Set (RealProjectiveSpace 2))) 1 c₁
    obtain ⟨x₂, hx₂⟩ := openCell_nonempty (C := (univ : Set (RealProjectiveSpace 2))) 2 c₂
    refine ⟨x₁, x₂, fun h ↦ ?_⟩
    subst h
    exact (disjoint_openCell_of_ne (C := (univ : Set (RealProjectiveSpace 2)))
      (show (⟨1, c₁⟩ : Σ n, cell (univ : Set (RealProjectiveSpace 2)) n) ≠ ⟨2, c₂⟩ from
        fun h ↦ by cases h)).notMem_of_mem_left hx₁ hx₂
  refine ⟨hnt, c₁, c₂, ?_⟩
  rw [integralCellularIncidence_def]
  obtain ⟨u, hu⟩ :=
    RealProjectiveSpace.exists_cellularIncidence_cwComplex_eq_one_add_neg_one_pow_mul
      (ULift.{0} ℤ) c₁ c₂
  have hdown : (cellularIncidence (univ : Set (RealProjectiveSpace 2)) (ULift.{0} ℤ) 1 c₁ c₂).down =
      (1 + (-1 : ℤ) ^ (1 + 1)) * (u : ULift.{0} ℤ).down := by
    simpa [ULift.ringEquiv] using congrArg (ULift.ringEquiv : ULift.{0} ℤ ≃+* ℤ) hu
  have hu_cases : (u : ULift.{0} ℤ).down = 1 ∨ (u : ULift.{0} ℤ).down = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map (ULift.ringEquiv : ULift.{0} ℤ ≃+* ℤ).toRingHom)
  rcases hu_cases with h1 | h1 <;> simp [hdown, h1]

end SharpnessWitnesses

end PaperLib.AlgebraicTopology.Cellular
