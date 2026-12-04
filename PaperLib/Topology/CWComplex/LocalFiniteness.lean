/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.CWComplex.Connectedness

import PaperLib.Topology.CWComplex.Separation
import PaperLib.Topology.CWComplex.SubcomplexLattice
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Topology.Compactness.Paracompact
import TauCeti.Topology.LocallyFinite.Basic
import TauCeti.Topology.Maps.Proper.SecondCountable

/-!
# Local Finiteness, Countability, Paracompactness, and Metrizability of CW Complexes

This module establishes the theory of locally finite and countable CW complexes, the
Poincaré–Volterra countability theorem, paracompactness, and the full equivalence classes of
metrizability and second-countability on Hausdorff CW complexes. All results are proved
unconditionally under standard Lean axioms.

1. **Locally finite and countable CW complexes**: the typeclasses
   `PaperLib.Topology.RelCWComplex.IsLocallyFinite` (local finiteness of closed-cell traces in
   the subspace topology of `C`) and `PaperLib.Topology.RelCWComplex.IsCountable` (countability of
   the total relative cell index type `Σ n, cell C n`), with inheritance from cellular finiteness
   and down to arbitrary subcomplexes.
2. **Equivalent local-finiteness criteria and closed cell-unions**: equivalence of closed-cell
   local finiteness, open-cell local finiteness, and star-finiteness (every closed cell intersects
   only finitely many closed cells), together with closedness of *arbitrary* unions of closed cells
   (not necessarily cellularly closed) in any locally finite Hausdorff CW complex.
3. **Countability, Lindelöfness, paracompactness, and Poincaré–Volterra theorem**: every countable
   Hausdorff CW complex is $\sigma$-compact, Lindelöf, separable, and paracompact; every
   preconnected (in particular, connected) locally finite Hausdorff CW complex is countable; and
   consequently *every* locally finite Hausdorff CW complex is paracompact.
4. **Six-way metrizability TFAE and four-way second-countability TFAE**: on any Hausdorff CW
   complex, closed-cell local finiteness, open-cell local finiteness, star-finiteness, local
   compactness, metrizability, and first-countability are mutually equivalent
   (`PaperLib.Topology.CWComplex.isLocallyFinite_metrizableSpace_tfae`); moreover,
   second-countability is equivalent to being locally finite and countable, metrizable and
   separable, or locally compact and Lindelöf
   (`PaperLib.Topology.CWComplex.secondCountableTopology_tfae`).
5. **Sharpness witnesses and separating counterexamples**:
   - the countable bouquet of circles `TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is a
     nontrivial, connected, $1$-dimensional, countable, $\sigma$-compact, Lindelöf, separable,
     paracompact, $T_6$ CW complex that fails local finiteness, first-countability, local
     compactness, metrizability, and second-countability;
   - discrete `ℤ` is a nontrivial, $0$-dimensional, countable, locally finite, second-countable,
     locally compact, metrizable CW complex that is not compact;
   - discrete `ℝ` is a nontrivial, $0$-dimensional, locally finite, locally compact, metrizable,
     paracompact CW complex that fails countability, separability, Lindelöfness, and
     second-countability.

## Main definitions

- `PaperLib.Topology.RelCWComplex.IsLocallyFinite`, `PaperLib.Topology.CWComplex.IsLocallyFinite`,
  `PaperLib.Topology.RelCWComplex.IsCountable`, `PaperLib.Topology.CWComplex.IsCountable`: locally
  finite and countable CW complex typeclasses with `iff` characterizations and subcomplex/finite
  instances.

## Main results

- `PaperLib.Topology.CWComplex.isLocallyFinite_iff_locallyFinite_openCell`,
  `PaperLib.Topology.CWComplex.isLocallyFinite_iff_finite_inter_closedCell`,
  `PaperLib.Topology.CWComplex.isLocallyFinite_criteria_tfae`,
  `PaperLib.Topology.CWComplex.isClosed_biUnion_closedCell_of_isLocallyFinite`,
  `PaperLib.Topology.CWComplex.isClosed_iUnion_closedCell_of_isLocallyFinite`: equivalent
  formulations of local finiteness and closedness of arbitrary unions of closed cells.
- `PaperLib.Topology.CWComplex.sigmaCompactSpace_of_isCountable`,
  `PaperLib.Topology.CWComplex.lindelofSpace_of_isCountable`,
  `PaperLib.Topology.CWComplex.separableSpace_of_isCountable`,
  `PaperLib.Topology.CWComplex.paracompactSpace_of_isCountable`: topological consequences of
  cellular countability.
- `PaperLib.Topology.CWComplex.isCountable_of_isLocallyFinite_of_isPreconnected`,
  `PaperLib.Topology.CWComplex.isCountable_of_isLocallyFinite_of_isConnected`: Poincaré–Volterra
  countability theorem for locally finite preconnected/connected CW complexes.
- `PaperLib.Topology.CWComplex.paracompactSpace_of_isLocallyFinite`,
  `PaperLib.Topology.CWComplex.paracompactSpace_univ_of_isLocallyFinite`: paracompactness of
  arbitrary locally finite Hausdorff CW complexes.
- `PaperLib.Topology.CWComplex.isLocallyFinite_metrizableSpace_tfae`,
  `PaperLib.Topology.CWComplex.isLocallyFinite_iff_locallyCompactSpace`,
  `PaperLib.Topology.CWComplex.isLocallyFinite_iff_metrizableSpace`,
  `PaperLib.Topology.CWComplex.isLocallyFinite_iff_firstCountableTopology`: six-way equivalence of
  local finiteness, local compactness, metrizability, and first-countability.
- `PaperLib.Topology.CWComplex.isCountable_of_lindelofSpace`,
  `PaperLib.Topology.CWComplex.secondCountableTopology_tfae`,
  `PaperLib.Topology.CWComplex.secondCountableTopology_iff_isLocallyFinite_and_isCountable`:
  countability of Lindelöf CW complexes and four-way characterization of second-countability.
- `PaperLib.Topology.CWComplex.wedgeSum_circle_nat_countable_not_isLocallyFinite`,
  `PaperLib.Topology.CWComplex.int_univ_isLocallyFinite_secondCountable_not_compact`,
  `PaperLib.Topology.CWComplex.real_discrete_isLocallyFinite_not_isCountable`: sharp `[Nontrivial]`
  separating counterexamples.

## References

* [R. Fritsch and R. Piccinini, *Cellular Structures in Topology*][fritsch-piccinini1990] (1990),
  Cambridge University Press, Chapters 1–2, doi:10.1017/cbo9780511983948.
* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, §§3.8, 4.4,
  5.1, ISBN 3-88538-006-4, MR1039321.
* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Appendix, Props.
  A.5–A.8, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

CW complex, local finiteness, countability, Poincare-Volterra, paracompactness, metrizability,
second-countability
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open _root_.Topology.RelCWComplex (cell closedCell openCell map continuousOn
  finite_cells_of_finite)
open scoped Topology

namespace PaperLib.Topology

/-! ### 1. Locally Finite and Countable CW Complexes -/

namespace RelCWComplex

/-- A relative CW complex `(C, D)` in `X` is *locally finite* if the family of closed-cell traces
`((↑) ⁻¹' closedCell a.1 a.2)` is locally finite in the subspace topology of `C`. -/
class IsLocallyFinite {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [_root_.Topology.RelCWComplex C D] : Prop where
  /-- The traces of the relative closed cells on `C` form a locally finite family in `C`. -/
  locallyFinite_preimage_closedCell :
    LocallyFinite fun a : Σ n, cell C n ↦ ((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2

/-- A relative CW complex `(C, D)` in `X` is *countable* if its total relative cell index type
`Σ n, cell C n` is countable. -/
class IsCountable {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [_root_.Topology.RelCWComplex C D] : Prop where
  /-- The sigma type of all relative cells across all dimensions is countable. -/
  countable_cells : Countable (Σ n, cell C n)

section DefsAndBasic

variable {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
  [_root_.Topology.RelCWComplex C D]

/-- Definitional characterization of `PaperLib.Topology.RelCWComplex.IsLocallyFinite` via local
finiteness of closed-cell preimages in `C`. -/
theorem isLocallyFinite_def :
    IsLocallyFinite C ↔
      LocallyFinite fun a : Σ n, cell C n ↦ ((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2 :=
  ⟨fun h ↦ h.locallyFinite_preimage_closedCell, fun h ↦ ⟨h⟩⟩

/-- Neighborhood characterization of `PaperLib.Topology.RelCWComplex.IsLocallyFinite`. -/
@[grind =]
theorem isLocallyFinite_iff :
    IsLocallyFinite C ↔
      ∀ x : C, ∃ U ∈ 𝓝 x,
        {a : Σ n, cell C n |
          ((((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2) ∩ U).Nonempty}.Finite :=
  isLocallyFinite_def C

/-- A relative CW complex is countable if and only if its total cell index type `Σ n, cell C n` is
countable. -/
@[grind =]
theorem isCountable_iff : IsCountable C ↔ Countable (Σ n, cell C n) :=
  ⟨fun h ↦ h.countable_cells, fun h ↦ ⟨h⟩⟩

/-- A relative CW complex is countable if and only if `cell C n` is countable in every dimension
`n`. -/
theorem isCountable_iff_forall_countable_cell :
    IsCountable C ↔ ∀ n : ℕ, Countable (cell C n) := by
  rw [isCountable_iff]
  exact ⟨fun _ n ↦ sigma_mk_injective.countable, fun _ ↦ inferInstance⟩

/-- In a countable relative CW complex, each `n`-cell index type is countable. -/
theorem countable_cell [IsCountable C] (n : ℕ) : Countable (cell C n) :=
  (isCountable_iff_forall_countable_cell C).mp inferInstance n

/-- Every relatively finite CW complex is locally finite. -/
instance instIsLocallyFiniteOfFinite [_root_.Topology.RelCWComplex.Finite C] :
    IsLocallyFinite C := by
  have : _root_.Finite (Σ n, cell C n) := finite_cells_of_finite
  exact ⟨locallyFinite_of_finite _⟩

/-- Every relatively finite CW complex is countable. -/
instance instIsCountableOfFinite [_root_.Topology.RelCWComplex.Finite C] : IsCountable C := by
  have : _root_.Finite (Σ n, cell C n) := finite_cells_of_finite
  exact ⟨inferInstance⟩

end DefsAndBasic

namespace Subcomplex

section SubcomplexInheritance

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X}
  [_root_.Topology.RelCWComplex C D]

private lemma subcomplexCell_injective (E : _root_.Topology.RelCWComplex.Subcomplex C) :
    Injective (fun a : Σ n, cell (E : Set X) n ↦ (⟨a.1, a.2.1⟩ : Σ n, cell C n)) := by
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.mp h
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hij)))

/-- Every subcomplex of a locally finite relative CW complex is locally finite. -/
instance instIsLocallyFinite [IsLocallyFinite C]
    (E : _root_.Topology.RelCWComplex.Subcomplex C) :
    IsLocallyFinite (E : Set X) := by
  let incl : E → C := Set.inclusion E.subset_complex
  have hcont : Continuous incl := continuous_inclusion E.subset_complex
  let emb : (Σ n, cell (E : Set X) n) → Σ n, cell C n := fun a ↦ ⟨a.1, a.2.1⟩
  have hlf : LocallyFinite fun a : Σ n, cell (E : Set X) n ↦
      incl ⁻¹' (((↑) : C → X) ⁻¹' closedCell (C := C) (emb a).1 (emb a).2) :=
    ((IsLocallyFinite.locallyFinite_preimage_closedCell (C := C)).preimage_continuous
      hcont).comp_injective (subcomplexCell_injective E)
  exact ⟨hlf.subset fun a x hx ↦ by simpa [incl, emb] using hx⟩

/-- Every subcomplex of a countable relative CW complex is countable. -/
instance instIsCountable [IsCountable C] (E : _root_.Topology.RelCWComplex.Subcomplex C) :
    IsCountable (E : Set X) := by
  have : Countable (Σ n, cell C n) := IsCountable.countable_cells (C := C)
  exact ⟨(subcomplexCell_injective E).countable⟩

end SubcomplexInheritance

end Subcomplex

end RelCWComplex

/-! ### 2. Equivalent Local-Finiteness Criteria and Closed Cell-Unions -/

namespace CWComplex

export RelCWComplex (IsLocallyFinite IsCountable isLocallyFinite_def isLocallyFinite_iff
  isCountable_iff isCountable_iff_forall_countable_cell countable_cell
  instIsLocallyFiniteOfFinite instIsCountableOfFinite)

private lemma isCompact_preimage_closedCell {X : Type*} [TopologicalSpace X] {C : Set X}
    [_root_.Topology.CWComplex C] (a : Σ n, cell C n) :
    IsCompact (((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2) := by
  rw [_root_.Topology.IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
    Subtype.range_coe,
    inter_eq_self_of_subset_left (_root_.Topology.RelCWComplex.closedCell_subset_complex a.1 a.2)]
  exact _root_.Topology.RelCWComplex.isCompact_closedCell

private lemma exists_mem_closedCell_of_mem {X : Type*} [TopologicalSpace X] {C : Set X}
    [_root_.Topology.CWComplex C] (x : C) :
    ∃ a : Σ n, cell C n, (x : X) ∈ closedCell (C := C) a.1 a.2 := by
  have hxC : (x : X) ∈ ⋃ (n : ℕ) (j : cell C n), closedCell (C := C) n j := by
    rw [_root_.Topology.CWComplex.union (C := C)]
    exact x.2
  obtain ⟨n, j, hxj⟩ := mem_iUnion₂.mp hxC
  exact ⟨⟨n, j⟩, hxj⟩

private lemma finite_closedCell_mem_of_starFinite {X : Type*} [TopologicalSpace X] {C : Set X}
    [_root_.Topology.CWComplex C]
    (hstar : ∀ a : Σ n, cell C n,
      {b : Σ n, cell C n |
        (closedCell (C := C) a.1 a.2 ∩ closedCell (C := C) b.1 b.2).Nonempty}.Finite)
    (x : C) :
    {a : Σ n, cell C n | (x : X) ∈ closedCell (C := C) a.1 a.2}.Finite := by
  obtain ⟨a₀, hxa₀⟩ := exists_mem_closedCell_of_mem x
  exact (hstar a₀).subset fun _ ha ↦ ⟨x.1, hxa₀, ha⟩

section Criteria

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
  [_root_.Topology.CWComplex C]

private lemma preimage_openCell_inter_open_nonempty_iff {U : Set C} (hU : IsOpen U)
    (a : Σ n, cell C n) :
    ((((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2) ∩ U).Nonempty ↔
      ((((↑) : C → X) ⁻¹' openCell (C := C) a.1 a.2) ∩ U).Nonempty := by
  refine ⟨fun ⟨x, hxcl, hxU⟩ ↦ ?_,
    fun ⟨x, hxop, hxU⟩ ↦ ⟨x, _root_.Topology.RelCWComplex.openCell_subset_closedCell a.1 a.2 hxop,
      hxU⟩⟩
  have hcl_sub :
      closure (((↑) : C → X) ⁻¹' openCell (C := C) a.1 a.2) =
        ((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2 := by
    rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_self_of_subset_left (_root_.Topology.RelCWComplex.openCell_subset_complex a.1 a.2),
      _root_.Topology.RelCWComplex.closure_openCell_eq_closedCell]
  rw [← hcl_sub] at hxcl
  obtain ⟨y, hyU, hyop⟩ := mem_closure_iff.mp hxcl U hU hxU
  exact ⟨y, hyop, hyU⟩

/-- If every closed cell of a Hausdorff CW complex `C` intersects only finitely many closed cells,
then for *every* subset `S` of cells (not necessarily cellularly closed), the union
`⋃ a ∈ S, closedCell a.1 a.2` is closed in `X`. -/
private lemma isClosed_biUnion_closedCell_of_starFinite
    (hstar : ∀ a : Σ n, cell C n,
      {b : Σ n, cell C n |
        (closedCell (C := C) a.1 a.2 ∩ closedCell b.1 b.2).Nonempty}.Finite)
    (S : Set (Σ n, cell C n)) :
    IsClosed (⋃ a ∈ S, closedCell (C := C) a.1 a.2) := by
  have hsub : (⋃ a ∈ S, closedCell (C := C) a.1 a.2) ⊆ C :=
    iUnion₂_subset fun (a : Σ n, cell C n) _ ↦
      _root_.Topology.RelCWComplex.closedCell_subset_complex a.1 a.2
  refine (_root_.Topology.CWComplex.closed C _ hsub).mpr fun n j ↦ ?_
  let a : Σ m, cell C m := ⟨n, j⟩
  let F := {b : Σ m, cell C m |
    b ∈ S ∧ (closedCell (C := C) a.1 a.2 ∩ closedCell b.1 b.2).Nonempty}
  have hF : F.Finite := (hstar a).subset fun b hb ↦ hb.2
  have heq : (⋃ b ∈ S, closedCell (C := C) b.1 b.2) ∩ closedCell (C := C) n j =
      ⋃ b ∈ F, (closedCell (C := C) b.1 b.2 ∩ closedCell (C := C) n j) := by
    ext x
    simp only [F, a, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨⟨b, hbS, hxb⟩, hxj⟩ ↦ ⟨b, ⟨hbS, ⟨x, hxj, hxb⟩⟩, hxb, hxj⟩,
      fun ⟨b, ⟨hbS, _⟩, hxb, hxj⟩ ↦ ⟨⟨b, hbS, hxb⟩, hxj⟩⟩
  rw [heq]
  exact hF.isClosed_biUnion fun b _ ↦
    _root_.Topology.RelCWComplex.isClosed_closedCell.inter
      _root_.Topology.RelCWComplex.isClosed_closedCell

/-- In a Hausdorff CW complex `C`, local finiteness of closed cells in `C` is equivalent to local
finiteness of open cells in `C`. -/
theorem isLocallyFinite_iff_locallyFinite_openCell :
    IsLocallyFinite C ↔
      LocallyFinite fun a : Σ n, cell C n ↦ ((↑) : C → X) ⁻¹' openCell (C := C) a.1 a.2 := by
  rw [isLocallyFinite_def]
  refine ⟨fun h ↦ h.subset fun a x hx ↦
      _root_.Topology.RelCWComplex.openCell_subset_closedCell a.1 a.2 hx,
    fun h x ↦ ?_⟩
  obtain ⟨U, ⟨hxU, hUopen⟩, hfin⟩ := h.exists_mem_basis (nhds_basis_opens x)
  refine ⟨U, hUopen.mem_nhds hxU, hfin.subset fun a ha ↦ ?_⟩
  exact (preimage_openCell_inter_open_nonempty_iff hUopen a).mp ha

/-- **Star-finiteness criterion**: a Hausdorff CW complex `C` is locally finite if and only if
every closed cell of `C` intersects only finitely many closed cells of `C`. -/
theorem isLocallyFinite_iff_finite_inter_closedCell :
    IsLocallyFinite C ↔
      ∀ a : Σ n, cell C n,
        {b : Σ n, cell C n |
          (closedCell (C := C) a.1 a.2 ∩ closedCell (C := C) b.1 b.2).Nonempty}.Finite := by
  refine ⟨fun hlf a ↦ ?_, fun hstar ↦ ⟨fun x ↦ ?_⟩⟩
  · obtain ⟨W, hW, hfin⟩ :=
      LocallyFinite.exists_mem_nhdsSet_finite hlf.locallyFinite_preimage_closedCell
        (isCompact_preimage_closedCell a)
    have hsub : (((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2) ⊆ W := subset_of_mem_nhdsSet hW
    refine hfin.subset fun b ⟨y, hy_a, hy_b⟩ ↦ ?_
    have hyC : y ∈ C := _root_.Topology.RelCWComplex.closedCell_subset_complex a.1 a.2 hy_a
    exact ⟨⟨y, hyC⟩, hy_b, hsub hy_a⟩
  · let Fx : Set (Σ n, cell C n) := {a | (x : X) ∈ closedCell (C := C) a.1 a.2}
    have hFx : Fx.Finite := finite_closedCell_mem_of_starFinite hstar x
    let W : Set X := ⋃ a ∈ Fxᶜ, closedCell (C := C) a.1 a.2
    have hW_closed : IsClosed W := isClosed_biUnion_closedCell_of_starFinite hstar Fxᶜ
    have hx_not_W : (x : X) ∉ W := by
      simp only [W, mem_iUnion, mem_compl_iff, Fx, mem_ofPred_eq, exists_prop]
      rintro ⟨a, hnot, hmem⟩
      exact hnot hmem
    let U : Set C := ((↑) : C → X) ⁻¹' Wᶜ
    have hU_open : IsOpen U := hW_closed.isOpen_compl.preimage continuous_subtype_val
    refine ⟨U, hU_open.mem_nhds hx_not_W, hFx.subset fun b ⟨y, hy_b, hy_U⟩ ↦ ?_⟩
    by_contra hb_not_Fx
    exact hy_U (mem_biUnion hb_not_Fx hy_b)

variable (C) in
/-- **Three-way equivalence of local-finiteness criteria** on a Hausdorff CW complex `C`:
closed-cell local finiteness, open-cell local finiteness, and star-finiteness. -/
theorem isLocallyFinite_criteria_tfae :
    List.TFAE
      [IsLocallyFinite C,
        LocallyFinite fun a : Σ n, cell C n ↦ ((↑) : C → X) ⁻¹' openCell (C := C) a.1 a.2,
        ∀ a : Σ n, cell C n,
          {b : Σ n, cell C n |
            (closedCell (C := C) a.1 a.2 ∩ closedCell (C := C) b.1 b.2).Nonempty}.Finite] := by
  tfae_have 1 ↔ 2 := isLocallyFinite_iff_locallyFinite_openCell
  tfae_have 1 ↔ 3 := isLocallyFinite_iff_finite_inter_closedCell
  tfae_finish

/-- In a locally finite Hausdorff CW complex `C`, the union of *any* family of closed cells
`⋃ a ∈ S, closedCell a.1 a.2` (even when `S` is not cellularly closed) is closed in `X`. -/
theorem isClosed_biUnion_closedCell_of_isLocallyFinite [IsLocallyFinite C]
    (S : Set (Σ n, cell C n)) :
    IsClosed (⋃ a ∈ S, closedCell (C := C) a.1 a.2) :=
  isClosed_biUnion_closedCell_of_starFinite
    (isLocallyFinite_iff_finite_inter_closedCell.mp inferInstance) S

/-- Indexed union form: in a locally finite Hausdorff CW complex `C`, any indexed union of closed
cells is closed in `X`. -/
theorem isClosed_iUnion_closedCell_of_isLocallyFinite [IsLocallyFinite C] {ι : Type*}
    (f : ι → Σ n, cell C n) :
    IsClosed (⋃ i, closedCell (C := C) (f i).1 (f i).2) := by
  have heq : (⋃ i, closedCell (C := C) (f i).1 (f i).2) =
      ⋃ a ∈ range f, closedCell (C := C) a.1 a.2 := by
    ext x
    simp only [mem_iUnion, mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [heq]
  exact isClosed_biUnion_closedCell_of_isLocallyFinite (range f)

end Criteria

/-! ### 3. Countability, Lindelöfness, Paracompactness, and Poincaré–Volterra Theorem -/

section CountableGeneral

variable {X : Type*} [TopologicalSpace X] {C : Set X} [_root_.Topology.CWComplex C]

/-- Every countable CW complex is $\sigma$-compact in its subspace topology. -/
theorem sigmaCompactSpace_of_isCountable [hcnt : IsCountable C] : SigmaCompactSpace C := by
  have : Countable (Σ n, cell C n) := hcnt.countable_cells
  have hcov : (⋃ a : Σ n, cell C n, ((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2) = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact exists_mem_closedCell_of_mem x
  rw [← isSigmaCompact_univ_iff, ← hcov]
  exact isSigmaCompact_iUnion _ fun a ↦ (isCompact_preimage_closedCell a).isSigmaCompact

/-- Every countable CW complex is a Lindelöf space in its subspace topology. -/
theorem lindelofSpace_of_isCountable [IsCountable C] : LindelofSpace C :=
  have := sigmaCompactSpace_of_isCountable (C := C)
  inferInstance

/-- Every countable CW complex is separable in its subspace topology. -/
theorem separableSpace_of_isCountable [hcnt : IsCountable C] : SeparableSpace C := by
  have : Countable (Σ n, cell C n) := hcnt.countable_cells
  let q : (Σ a : Σ n, cell C n, closedBall (0 : Fin a.1 → ℝ) 1) → C :=
    fun p ↦ ⟨map p.1.1 p.1.2 p.2.1,
      _root_.Topology.RelCWComplex.closedCell_subset_complex p.1.1 p.1.2 ⟨p.2.1, p.2.2, rfl⟩⟩
  have hq_cont : Continuous q :=
    continuous_sigma fun a ↦ (continuousOn a.1 a.2).domRestrict.subtype_mk _
  have hq_surj : Surjective q := by
    rintro ⟨x, hxC⟩
    rw [← _root_.Topology.CWComplex.union (C := C)] at hxC
    obtain ⟨n, j, y, hy, rfl⟩ := by simpa only [mem_iUnion] using hxC
    exact ⟨⟨⟨n, j⟩, ⟨y, hy⟩⟩, rfl⟩
  have hsep_dom : SeparableSpace (Σ a : Σ n, cell C n, closedBall (0 : Fin a.1 → ℝ) 1) := by
    rw [← isSeparable_univ_iff]
    have heq : (univ : Set (Σ a : Σ n, cell C n, closedBall (0 : Fin a.1 → ℝ) 1)) =
        ⋃ a : Σ n, cell C n, range (Sigma.mk a) := by
      ext ⟨a, y⟩
      simp only [mem_univ, mem_iUnion, mem_range]
      exact ⟨fun _ ↦ ⟨a, y, rfl⟩, fun _ ↦ trivial⟩
    rw [heq]
    refine isSeparable_iUnion.mpr fun a ↦ ?_
    rw [← image_univ]
    exact (IsSeparable.of_separableSpace univ).image continuous_sigmaMk
  have hsep_range : IsSeparable (range q) := isSeparable_range hq_cont
  rw [hq_surj.range_eq, isSeparable_univ_iff] at hsep_range
  exact hsep_range

end CountableGeneral

section CountableAndPoincareVolterra

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
  [_root_.Topology.CWComplex C]

/-- Every countable CW complex in a Hausdorff space is paracompact (being $T_6$, hence regular, and
Lindelöf). -/
theorem paracompactSpace_of_isCountable [IsCountable C] : ParacompactSpace C :=
  have := lindelofSpace_of_isCountable (C := C)
  TauCeti.paracompactSpace_of_regularSpace_lindelofSpace

/-- **Poincaré–Volterra countability theorem (preconnected form)**: every preconnected locally
finite Hausdorff CW complex is countable. -/
theorem isCountable_of_isLocallyFinite_of_isPreconnected [IsLocallyFinite C]
    (hC : IsPreconnected C) : IsCountable C := by
  classical
  cases isEmpty_or_nonempty (Σ n, cell C n) with
  | inl _ => exact ⟨inferInstance⟩
  | inr hne =>
    obtain ⟨a₀⟩ := hne
    -- Step 1: Exhaust connected cell stars iteratively from a root cell `a₀`.
    have hstar := isLocallyFinite_iff_finite_inter_closedCell.mp (inferInstance : IsLocallyFinite C)
    let star (a : Σ n, cell C n) : Set (Σ n, cell C n) :=
      {b | (closedCell (C := C) a.1 a.2 ∩ closedCell (C := C) b.1 b.2).Nonempty}
    let layer : ℕ → Set (Σ n, cell C n) :=
      Nat.rec {a₀} fun _ S ↦ ⋃ a ∈ S, star a
    have hlayer_fin : ∀ k, (layer k).Finite := by
      intro k
      induction k with
      | zero => exact finite_singleton a₀
      | succ k ih => exact ih.biUnion fun a _ ↦ hstar a
    let EInf : Set (Σ n, cell C n) := ⋃ k, layer k
    have hEInf_cnt : EInf.Countable := countable_iUnion fun k ↦ (hlayer_fin k).countable
    -- Step 2: Partition `C` into disjoint closed unions `W₁` (cells in `EInf`) and `W₂` (rest).
    let W₁ : Set X := ⋃ a ∈ EInf, closedCell (C := C) a.1 a.2
    let W₂ : Set X := ⋃ b ∈ EInfᶜ, closedCell (C := C) b.1 b.2
    have hW₁_cl : IsClosed W₁ := isClosed_biUnion_closedCell_of_isLocallyFinite EInf
    have hW₂_cl : IsClosed W₂ := isClosed_biUnion_closedCell_of_isLocallyFinite EInfᶜ
    have hcov : C ⊆ W₁ ∪ W₂ := by
      intro x hxC
      obtain ⟨a, hxa⟩ := exists_mem_closedCell_of_mem (⟨x, hxC⟩ : C)
      by_cases hmem : a ∈ EInf
      · exact Or.inl (mem_biUnion hmem hxa)
      · exact Or.inr (mem_biUnion hmem hxa)
    have hdisj : Disjoint W₁ W₂ := by
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨a, haE, hxa⟩ := mem_iUnion₂.mp hx₁
      obtain ⟨b, hbE, hxb⟩ := mem_iUnion₂.mp hx₂
      obtain ⟨k, hak⟩ := mem_iUnion.mp haE
      have hbk : b ∈ layer (k + 1) := mem_biUnion hak ⟨x, hxa, hxb⟩
      exact hbE (mem_iUnion.mpr ⟨k + 1, hbk⟩)
    -- Step 3: Preconnectedness forces `W₂` to be empty, so `EInf = univ`.
    have hU₁ : IsOpen (W₂ᶜ) := hW₂_cl.isOpen_compl
    have hU₂ : IsOpen (W₁ᶜ) := hW₁_cl.isOpen_compl
    have hC_sub_open : C ⊆ W₂ᶜ ∪ W₁ᶜ := fun x hx ↦
      (hcov hx).imp (fun hx₁ hx₂ ↦ hdisj.le_bot ⟨hx₁, hx₂⟩)
        (fun hx₂ hx₁ ↦ hdisj.le_bot ⟨hx₁, hx₂⟩)
    have hW₁_nonempty : (C ∩ W₂ᶜ).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := _root_.Topology.RelCWComplex.closedCell_nonempty (C := C) a₀.1 a₀.2
      have ha₀E : a₀ ∈ EInf := mem_iUnion.mpr ⟨0, rfl⟩
      exact ⟨x₀, _root_.Topology.RelCWComplex.closedCell_subset_complex a₀.1 a₀.2 hx₀,
        fun hx₂ ↦ hdisj.le_bot ⟨mem_biUnion ha₀E hx₀, hx₂⟩⟩
    have hW₂_empty : (C ∩ W₁ᶜ) = ∅ := by
      by_contra hne'
      rcases nonempty_iff_ne_empty.mpr hne' with ⟨y, hyC, hynotW₁⟩
      obtain ⟨z, hzC, hznotW₂, hznotW₁⟩ :=
        hC W₂ᶜ W₁ᶜ hU₁ hU₂ hC_sub_open hW₁_nonempty ⟨y, hyC, hynotW₁⟩
      exact (hcov hzC).elim hznotW₁ hznotW₂
    have hEInf_univ : EInf = univ := by
      ext b
      simp only [mem_univ, iff_true]
      by_contra hb
      obtain ⟨y, hy⟩ := _root_.Topology.RelCWComplex.closedCell_nonempty (C := C) b.1 b.2
      have hyW₂ : y ∈ W₂ := mem_biUnion hb hy
      have hy_not_W₁ : y ∉ W₁ := fun hy₁ ↦ hdisj.le_bot ⟨hy₁, hyW₂⟩
      have hy_mem : y ∈ C ∩ W₁ᶜ :=
        ⟨_root_.Topology.RelCWComplex.closedCell_subset_complex b.1 b.2 hy, hy_not_W₁⟩
      rw [hW₂_empty] at hy_mem
      exact hy_mem
    rw [hEInf_univ, countable_univ_iff] at hEInf_cnt
    exact ⟨hEInf_cnt⟩

/-- **Poincaré–Volterra countability theorem**: every connected locally finite Hausdorff CW complex
is countable. -/
theorem isCountable_of_isLocallyFinite_of_isConnected [IsLocallyFinite C]
    (hC : IsConnected C) : IsCountable C :=
  isCountable_of_isLocallyFinite_of_isPreconnected hC.isPreconnected

end CountableAndPoincareVolterra

/-! ### 4. Six-Way Metrizability Equivalence and Four-Way Second-Countability Equivalence -/

section MetrizabilityAndSecondCountability

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
  [_root_.Topology.CWComplex C]

omit [T2Space X] in
private lemma finite_range_inter_openCell_of_injective {ι : Type*}
    {seq : ι → Σ n, cell C n} (hseq : Injective seq) {pt : ι → X}
    (hpt : ∀ i, pt i ∈ openCell (C := C) (seq i).1 (seq i).2)
    (n : ℕ) (j : cell C n) :
    (range pt ∩ openCell (C := C) n j).Finite := by
  refine Set.Subsingleton.finite ?_
  rintro _ ⟨⟨i₁, rfl⟩, hu⟩ _ ⟨⟨i₂, rfl⟩, hv⟩
  have heq₁ : seq i₁ = ⟨n, j⟩ :=
    _root_.Topology.RelCWComplex.eq_of_not_disjoint_openCell
      (not_disjoint_iff.mpr ⟨pt i₁, hpt i₁, hu⟩)
  have heq₂ : seq i₂ = ⟨n, j⟩ :=
    _root_.Topology.RelCWComplex.eq_of_not_disjoint_openCell
      (not_disjoint_iff.mpr ⟨pt i₂, hpt i₂, hv⟩)
  exact congrArg pt (hseq (heq₁.trans heq₂.symm))

/-- Every locally finite Hausdorff CW complex is locally compact in its subspace topology. -/
theorem locallyCompactSpace_of_isLocallyFinite [IsLocallyFinite C] : LocallyCompactSpace C := by
  refine (WeaklyLocallyCompactSpace.mk fun x ↦ ?_).locallyCompactSpace
  obtain ⟨U, hxU, hfin⟩ := (isLocallyFinite_iff C).mp inferInstance x
  let F := {a : Σ n, cell C n |
    ((((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2) ∩ U).Nonempty}
  let K : Set C := ⋃ a ∈ F, ((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2
  have hK_cpt : IsCompact K := hfin.isCompact_biUnion fun a _ ↦ isCompact_preimage_closedCell a
  have hUK : U ⊆ K := by
    intro y hyU
    obtain ⟨a, hya⟩ := exists_mem_closedCell_of_mem y
    have haF : a ∈ F := ⟨y, hya, hyU⟩
    exact mem_biUnion haF hya
  exact ⟨K, hK_cpt, mem_of_superset hxU hUK⟩

/-- Every locally compact Hausdorff CW complex is locally finite. -/
theorem isLocallyFinite_of_locallyCompactSpace [LocallyCompactSpace C] : IsLocallyFinite C := by
  rw [isLocallyFinite_iff_locallyFinite_openCell]
  intro x
  obtain ⟨K, hK_cpt, hK_nhds⟩ := exists_compact_mem_nhds x
  have hK_X : IsCompact (((↑) : C → X) '' K) := hK_cpt.image continuous_subtype_val
  have hfin := TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) hK_X
  refine ⟨K, hK_nhds, hfin.subset fun a ⟨y, hy_op, hy_K⟩ ↦ ?_⟩
  exact ⟨y.1, mem_image_of_mem _ hy_K, hy_op⟩

/-- Every first-countable Hausdorff CW complex is locally finite. -/
theorem isLocallyFinite_of_firstCountableTopology [FirstCountableTopology C] :
    IsLocallyFinite C := by
  rw [isLocallyFinite_iff_locallyFinite_openCell]
  intro x
  by_contra hnot
  push Not at hnot
  -- Step 1: Take a countable antitone open neighborhood basis `(U k)` at `x` meeting infinitely
  -- many open cells at each stage.
  obtain ⟨U, hU_open, hU_anti⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  have hU_inf (k : ℕ) :
      {a : Σ n, cell C n |
        ((((↑) : C → X) ⁻¹' openCell (C := C) a.1 a.2) ∩ U k).Nonempty}.Infinite :=
    fun hfin ↦ hnot (U k) ((hU_open k).2.mem_nhds (hU_open k).1) hfin
  have hx_open : (x : X) ∈ ⋃ (n : ℕ) (j : cell C n), openCell (C := C) n j := by
    rw [_root_.Topology.CWComplex.iUnion_openCell_eq_complex (C := C)]
    exact x.2
  obtain ⟨n_star, j_star, hx_star⟩ := mem_iUnion₂.mp hx_open
  let a_star : Σ n, cell C n := ⟨n_star, j_star⟩
  -- Step 2: Recursively pick pairwise distinct cells `seq k ≠ a_star` and points `pt k ∈ U k`
  -- lying in `openCell (seq k)`.
  let step (k : ℕ) (prev : Fin k → Σ n, cell C n) :
      {p : (Σ n, cell C n) × C //
        p.1 ≠ a_star ∧ (∀ i : Fin k, p.1 ≠ prev i) ∧
          (p.2 : X) ∈ openCell (C := C) p.1.1 p.1.2 ∧ p.2 ∈ U k} := by
    classical
    let bad : Set (Σ n, cell C n) := insert a_star (range prev)
    have hbad_fin : bad.Finite := (finite_range prev).insert a_star
    have hex : ∃ a, a ∈ {b : Σ n, cell C n |
        ((((↑) : C → X) ⁻¹' openCell (C := C) b.1 b.2) ∩ U k).Nonempty} ∧ a ∉ bad :=
      (hU_inf k).exists_notMem_finite hbad_fin
    let a := Classical.choose hex
    have ha := Classical.choose_spec hex
    let y := Classical.choose ha.1
    have hy := Classical.choose_spec ha.1
    refine ⟨(a, y), fun h ↦ ha.2 (Or.inl h), fun i h ↦ ha.2 (Or.inr ⟨i, h.symm⟩), hy.1, hy.2⟩
  let pairSeq : ℕ → (Σ n, cell C n) × C :=
    Nat.strongRec fun k rec ↦ (step k fun i : Fin k ↦ (rec i.1 i.2).1).1
  let seq (k : ℕ) : Σ n, cell C n := (pairSeq k).1
  let pt (k : ℕ) : C := (pairSeq k).2
  have hpair_eq (k : ℕ) : pairSeq k = (step k fun i : Fin k ↦ seq i.1).1 := by
    dsimp only [pairSeq, seq]
    rw [Nat.strongRec_eq]
  have hseq_spec (k : ℕ) :
      seq k ≠ a_star ∧ (∀ m < k, seq k ≠ seq m) ∧
        (pt k : X) ∈ openCell (C := C) (seq k).1 (seq k).2 ∧ pt k ∈ U k := by
    have hprop := (step k fun i : Fin k ↦ seq i.1).2
    have ha : (step k fun i : Fin k ↦ seq i.1).1.1 = seq k := (congrArg Prod.fst (hpair_eq k)).symm
    have hp : (step k fun i : Fin k ↦ seq i.1).1.2 = pt k := (congrArg Prod.snd (hpair_eq k)).symm
    rw [ha, hp] at hprop
    exact ⟨hprop.1, fun m hm ↦ hprop.2.1 ⟨m, hm⟩, hprop.2.2.1, hprop.2.2.2⟩
  have hseq_inj : Injective seq := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((hseq_spec j).2.1 i hlt hij.symm).elim
    · rfl
    · exact ((hseq_spec i).2.1 j hgt hij).elim
  -- Step 3: Show `S = range pt` is closed in `C` yet misses `x`, contradicting `pt k → x`.
  let S : Set X := range fun k ↦ (pt k : X)
  have hS_sub : S ⊆ C := range_subset_iff.mpr fun k ↦ (pt k).2
  have hS_closed : IsClosed S :=
    TauCeti.isClosed_of_finite_inter_openCell (C := C) (D := ∅) hS_sub
      (by simp only [inter_empty, isClosed_empty])
      (finite_range_inter_openCell_of_injective hseq_inj fun k ↦ (hseq_spec k).2.2.1)
  have hS_closed_C : IsClosed (((↑) : C → X) ⁻¹' S) := hS_closed.preimage continuous_subtype_val
  have hx_not_S : x ∉ ((↑) : C → X) ⁻¹' S := by
    rintro ⟨k, hk⟩
    have hpt_star : (pt k : X) ∈ openCell (C := C) a_star.1 a_star.2 := by
      simpa only [hk] using hx_star
    have heq : seq k = a_star :=
      _root_.Topology.RelCWComplex.eq_of_not_disjoint_openCell
        (not_disjoint_iff.mpr ⟨pt k, (hseq_spec k).2.2.1, hpt_star⟩)
    exact (hseq_spec k).1 heq
  have htend : Tendsto pt atTop (𝓝 x) :=
    hU_anti.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      eventually_atTop.mpr ⟨k, fun m hm ↦ hU_anti.antitone hm (hseq_spec m).2.2.2⟩
  exact hx_not_S (hS_closed_C.mem_of_tendsto htend (Eventually.of_forall fun k ↦ ⟨k, rfl⟩))

/-- Every locally finite and countable Hausdorff CW complex is second-countable. -/
theorem secondCountableTopology_of_isLocallyFinite_of_isCountable [IsLocallyFinite C]
    [hcnt : IsCountable C] : SecondCountableTopology C := by
  classical
  have : Countable (Σ n, cell C n) := hcnt.countable_cells
  -- Step 1: Define the countable open cover `U_set F` (for finite cell sets `F`) inside `K_set F`.
  let K_set (F : Finset (Σ n, cell C n)) : Set C :=
    ⋃ a ∈ (F : Set (Σ n, cell C n)), ((↑) : C → X) ⁻¹' closedCell (C := C) a.1 a.2
  let U_set (F : Finset (Σ n, cell C n)) : Set C :=
    (((↑) : C → X) ⁻¹' ⋃ b ∈ (F : Set (Σ n, cell C n))ᶜ, closedCell (C := C) b.1 b.2)ᶜ
  have hU_open (F : Finset (Σ n, cell C n)) : IsOpen (U_set F) :=
    ((isClosed_biUnion_closedCell_of_isLocallyFinite (F : Set (Σ n, cell C n))ᶜ).preimage
      continuous_subtype_val).isOpen_compl
  have hU_sub_K (F : Finset (Σ n, cell C n)) : U_set F ⊆ K_set F := by
    intro x hxU
    obtain ⟨a, hxa⟩ := exists_mem_closedCell_of_mem x
    by_cases hmem : a ∈ (F : Set (Σ m, cell C m))
    · exact mem_biUnion hmem hxa
    · exact False.elim (hxU (mem_biUnion hmem hxa))
  have hU_cov : (⋃ F : Finset (Σ n, cell C n), U_set F) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hstar := isLocallyFinite_iff_finite_inter_closedCell.mp (inferInstance : IsLocallyFinite C)
    have hFx := finite_closedCell_mem_of_starFinite hstar x
    refine ⟨hFx.toFinset, fun hx_mem ↦ ?_⟩
    obtain ⟨b, hb_not, hxb⟩ := mem_iUnion₂.mp hx_mem
    exact hb_not (Finset.mem_coe.mpr (hFx.mem_toFinset.mpr hxb))
  -- Step 2: Each finite union `K_set F` is a proper continuous image of a finite disjoint union of
  -- compact balls, hence second-countable, and `U_set F ⊆ K_set F` inherits second-countability.
  have hK_sc (F : Finset (Σ n, cell C n)) : SecondCountableTopology (K_set F) := by
    let Dom := Σ a : F, closedBall (0 : Fin a.1.1 → ℝ) 1
    let q : Dom → K_set F := fun p ↦
      ⟨⟨map p.1.1.1 p.1.1.2 p.2.1,
        _root_.Topology.RelCWComplex.closedCell_subset_complex p.1.1.1 p.1.1.2
          ⟨p.2.1, p.2.2, rfl⟩⟩,
        mem_biUnion p.1.2 ⟨p.2.1, p.2.2, rfl⟩⟩
    have hq_cont : Continuous q := by
      refine (continuous_sigma fun a : F ↦ ?_).subtype_mk _
      exact (continuousOn a.1.1 a.1.2).domRestrict.subtype_mk _
    have hq_surj : Surjective q := by
      rintro ⟨⟨x, hxC⟩, hxK⟩
      obtain ⟨a, haF, y, hy, rfl⟩ := by
        simpa only [K_set, mem_iUnion, mem_preimage, closedCell, mem_image, exists_prop] using hxK
      exact ⟨⟨⟨a, haF⟩, ⟨y, hy⟩⟩, rfl⟩
    exact hq_cont.isProperMap.secondCountableTopology hq_surj
  have hU_sc (F : Finset (Σ n, cell C n)) : SecondCountableTopology (U_set F) :=
    have := hK_sc F
    (_root_.Topology.IsEmbedding.inclusion (hU_sub_K F)).secondCountableTopology
  exact secondCountableTopology_of_countable_cover hU_open hU_cov

/-- Every locally finite Hausdorff CW complex is metrizable (whether countable or uncountable). -/
theorem metrizableSpace_of_isLocallyFinite [IsLocallyFinite C] : MetrizableSpace C := by
  have hcomp_met (c : ConnectedComponents C) :
      MetrizableSpace (_root_.Topology.CWComplex.componentSubcomplex C c) := by
    let Ec : Set X := _root_.Topology.CWComplex.componentSubcomplex C c
    have hconn : IsConnected Ec := _root_.Topology.CWComplex.isConnected_componentSubcomplex c
    have hcnt : IsCountable Ec := isCountable_of_isLocallyFinite_of_isConnected hconn
    have hsc : SecondCountableTopology Ec :=
      secondCountableTopology_of_isLocallyFinite_of_isCountable
    exact TopologicalSpace.metrizableSpace_of_t3_secondCountable Ec
  let ms : ∀ c : ConnectedComponents C,
      MetricSpace (_root_.Topology.CWComplex.componentSubcomplex C c) :=
    fun c ↦ @TopologicalSpace.metrizableSpaceMetric _ _ (hcomp_met c)
  let msSigma : MetricSpace
      (Σ c : ConnectedComponents C, _root_.Topology.CWComplex.componentSubcomplex C c) :=
    @Metric.Sigma.metricSpace _ _ ms
  have hmetSigma : MetrizableSpace
      (Σ c : ConnectedComponents C, _root_.Topology.CWComplex.componentSubcomplex C c) :=
    @EMetricSpace.metrizableSpace _ msSigma.toEMetricSpace
  exact (_root_.Topology.CWComplex.sigmaComponentHomeomorph C).symm.isEmbedding.metrizableSpace

/-- **Every locally finite Hausdorff CW complex is paracompact** (including uncountable disconnected
complexes). -/
theorem paracompactSpace_of_isLocallyFinite [IsLocallyFinite C] : ParacompactSpace C := by
  have hmet : MetrizableSpace C := metrizableSpace_of_isLocallyFinite (C := C)
  let ms : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  exact @Metric.instParacompactSpace C ms.toPseudoEMetricSpace

/-- Whole-space specialization: any Hausdorff space `X` carrying a locally finite CW structure on
`univ` is paracompact. -/
theorem paracompactSpace_univ_of_isLocallyFinite [_root_.Topology.CWComplex (@univ X)]
    [IsLocallyFinite (@univ X)] : ParacompactSpace X :=
  (Homeomorph.Set.univ X).paracompactSpace_iff.mp
    (paracompactSpace_of_isLocallyFinite (C := (univ : Set X)))

variable (C) in
/-- **Six-way equivalence of local finiteness, star-finiteness, local compactness, metrizability,
and first-countability** on a Hausdorff CW complex `C`. -/
theorem isLocallyFinite_metrizableSpace_tfae :
    List.TFAE
      [IsLocallyFinite C,
        LocallyFinite fun a : Σ n, cell C n ↦ ((↑) : C → X) ⁻¹' openCell (C := C) a.1 a.2,
        ∀ a : Σ n, cell C n,
          {b : Σ n, cell C n |
            (closedCell (C := C) a.1 a.2 ∩ closedCell (C := C) b.1 b.2).Nonempty}.Finite,
        LocallyCompactSpace C,
        MetrizableSpace C,
        FirstCountableTopology C] := by
  tfae_have 1 ↔ 2 := isLocallyFinite_iff_locallyFinite_openCell
  tfae_have 1 ↔ 3 := isLocallyFinite_iff_finite_inter_closedCell
  tfae_have 1 → 4 := fun _ ↦ locallyCompactSpace_of_isLocallyFinite
  tfae_have 4 → 1 := fun _ ↦ isLocallyFinite_of_locallyCompactSpace
  tfae_have 1 → 5 := fun _ ↦ metrizableSpace_of_isLocallyFinite
  tfae_have 5 → 6 := fun _ ↦ inferInstance
  tfae_have 6 → 1 := fun _ ↦ isLocallyFinite_of_firstCountableTopology
  tfae_finish

/-- A Hausdorff CW complex `C` is locally finite if and only if `C` is locally compact. -/
theorem isLocallyFinite_iff_locallyCompactSpace :
    IsLocallyFinite C ↔ LocallyCompactSpace C :=
  (isLocallyFinite_metrizableSpace_tfae C).out 1 4

/-- A Hausdorff CW complex `C` is locally finite if and only if `C` is metrizable. -/
theorem isLocallyFinite_iff_metrizableSpace :
    IsLocallyFinite C ↔ MetrizableSpace C :=
  (isLocallyFinite_metrizableSpace_tfae C).out 1 5

/-- A Hausdorff CW complex `C` is locally finite if and only if `C` is first-countable. -/
theorem isLocallyFinite_iff_firstCountableTopology :
    IsLocallyFinite C ↔ FirstCountableTopology C :=
  (isLocallyFinite_metrizableSpace_tfae C).out 1 6

/-- Every Lindelöf Hausdorff CW complex is countable (picking one point per open cell produces a
closed discrete subset of the Lindelöf space `C`). -/
theorem isCountable_of_lindelofSpace [LindelofSpace C] : IsCountable C := by
  -- Step 1: Choose one representative point `pt a` in each open cell `a` and embed the cell set
  -- injectively into `C`.
  choose pt hpt using fun a : Σ n, cell C n ↦
    _root_.Topology.RelCWComplex.openCell_nonempty (C := C) a.1 a.2
  let f : (Σ n, cell C n) → C :=
    fun a ↦ ⟨pt a, _root_.Topology.RelCWComplex.openCell_subset_complex a.1 a.2 (hpt a)⟩
  have hfinj : Injective f := fun a b hab ↦ by
    have hpt_eq : pt a = pt b := congrArg Subtype.val hab
    exact _root_.Topology.RelCWComplex.eq_of_not_disjoint_openCell
      (not_disjoint_iff.mpr ⟨pt a, hpt a, hpt_eq.symm ▸ hpt b⟩)
  -- Step 2: By the weak topology criterion, `S = range pt` is closed and discrete in `X`.
  let S : Set X := range pt
  have hSC : S ⊆ C := range_subset_iff.mpr fun a ↦
    _root_.Topology.RelCWComplex.openCell_subset_complex a.1 a.2 (hpt a)
  have hS_fin : ∀ n (i : cell C n), (S ∩ openCell (C := C) n i).Finite :=
    finite_range_inter_openCell_of_injective injective_id hpt
  have hS_cl : IsClosed S :=
    TauCeti.isClosed_of_finite_inter_openCell (C := C) (D := ∅) hSC
      (by simp only [inter_empty, isClosed_empty]) hS_fin
  have hS_disc : IsDiscrete S :=
    TauCeti.isDiscrete_of_finite_inter_openCell (C := C) (D := ∅) hSC
      (by simpa using finite_empty.isDiscrete) hS_fin
  -- Step 3: Transfer closedness and discreteness to `range f ⊆ C`, then use Lindelöfness.
  have hrange_cl : IsClosed (range f) := by
    have heq : range f = ((↑) : C → X) ⁻¹' S := by
      ext ⟨x, hxC⟩
      simp only [mem_range, Subtype.ext_iff, mem_preimage, S, f]
    rw [heq]
    exact hS_cl.preimage continuous_subtype_val
  have hrange_disc : DiscreteTopology (range f) := by
    let g : range f → S := fun p ↦
      ⟨p.1.1, by rcases p.2 with ⟨a, ha⟩; exact ⟨a, congrArg Subtype.val ha⟩⟩
    have hcomp : ((↑) : S → X) ∘ g = ((↑) : C → X) ∘ ((↑) : range f → C) := rfl
    have hboth : _root_.Topology.IsInducing (((↑) : S → X) ∘ g) := by
      rw [hcomp]
      exact (_root_.Topology.IsInducing.subtypeVal (t := C)).comp
        (_root_.Topology.IsInducing.subtypeVal (t := range f))
    have hg_ind : _root_.Topology.IsInducing g :=
      (_root_.Topology.IsInducing.subtypeVal (t := S)).of_comp_iff.mp hboth
    have hg_inj : Injective g := fun p q hpq ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : S → X) hpq))
    have : DiscreteTopology S := hS_disc.to_subtype
    exact discreteTopology_iff_forall_isOpen.mpr fun U ↦
      hg_ind.isOpen_iff.mpr ⟨g '' U, isOpen_discrete _, hg_inj.preimage_image U⟩
  have hrange_lind : LindelofSpace (range f) :=
    hrange_cl.isClosedEmbedding_subtypeVal.LindelofSpace
  have hcnt_range : Countable (range f) := countable_of_Lindelof_of_discrete
  exact ⟨(rangeFactorization_injective.mpr hfinj).countable⟩

variable (C) in
/-- **Four-way characterization of second-countability** on a Hausdorff CW complex `C`. -/
theorem secondCountableTopology_tfae :
    List.TFAE
      [SecondCountableTopology C,
        IsLocallyFinite C ∧ IsCountable C,
        MetrizableSpace C ∧ SeparableSpace C,
        LocallyCompactSpace C ∧ LindelofSpace C] := by
  tfae_have 1 → 4 := fun _ ↦
    have : FirstCountableTopology C := inferInstance
    have : IsLocallyFinite C := isLocallyFinite_of_firstCountableTopology
    ⟨locallyCompactSpace_of_isLocallyFinite, inferInstance⟩
  tfae_have 4 → 2 := fun ⟨hlc, hlind⟩ ↦
    ⟨@isLocallyFinite_of_locallyCompactSpace _ _ _ _ _ hlc,
      @isCountable_of_lindelofSpace _ _ _ _ _ hlind⟩
  tfae_have 2 → 1 := fun ⟨hlf, hcnt⟩ ↦
    @secondCountableTopology_of_isLocallyFinite_of_isCountable _ _ _ _ _ hlf hcnt
  tfae_have 1 → 3 := fun _ ↦
    ⟨TopologicalSpace.metrizableSpace_of_t3_secondCountable C, inferInstance⟩
  tfae_have 3 → 1 := fun ⟨hmet, hsep⟩ ↦ by
    let _ := hmet
    let _ : SecondCountableTopology (univ : Set C) :=
      (isSeparable_univ_iff.mpr hsep).secondCountableTopology
    exact (Homeomorph.Set.univ C).symm.isEmbedding.secondCountableTopology
  tfae_finish

/-- A Hausdorff CW complex `C` is second-countable if and only if it is both locally finite and
countable. -/
theorem secondCountableTopology_iff_isLocallyFinite_and_isCountable :
    SecondCountableTopology C ↔ IsLocallyFinite C ∧ IsCountable C :=
  (secondCountableTopology_tfae C).out 1 2

/-- A Hausdorff CW complex `C` is second-countable if and only if it is both metrizable and
separable. -/
theorem secondCountableTopology_iff_metrizableSpace_and_separableSpace :
    SecondCountableTopology C ↔ MetrizableSpace C ∧ SeparableSpace C :=
  (secondCountableTopology_tfae C).out 1 3

/-- A Hausdorff CW complex `C` is second-countable if and only if it is both locally compact and
Lindelöf. -/
theorem secondCountableTopology_iff_locallyCompactSpace_and_lindelofSpace :
    SecondCountableTopology C ↔ LocallyCompactSpace C ∧ LindelofSpace C :=
  (secondCountableTopology_tfae C).out 1 4

end MetrizabilityAndSecondCountability

/-! ### 5. Sharpness Witnesses and Separating Counterexamples -/

section Counterexamples

/-- **Counterexample 1**: the countable wedge of circles
`W := TauCeti.WedgeSum (fun _ : ℕ ↦ (1 : Circle))` is a nontrivial, connected, $1$-dimensional,
countable, $\sigma$-compact, Lindelöf, separable, paracompact, $T_6$ CW complex that is neither
locally finite, nor first-countable, nor locally compact, nor metrizable, nor second-countable. -/
theorem wedgeSum_circle_nat_countable_not_isLocallyFinite :
    let W := TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)
    Nontrivial W ∧
      IsConnected (univ : Set W) ∧
      _root_.Topology.RelCWComplex.cellDim (univ : Set W) = 1 ∧
      IsCountable (univ : Set W) ∧
      SigmaCompactSpace W ∧
      LindelofSpace W ∧
      SeparableSpace W ∧
      ParacompactSpace W ∧
      T6Space W ∧
      ¬ IsLocallyFinite (univ : Set W) ∧
      ¬ FirstCountableTopology W ∧
      ¬ LocallyCompactSpace W ∧
      ¬ MetrizableSpace W ∧
      ¬ SecondCountableTopology W := by
  let W := TauCeti.WedgeSum fun _ : ℕ ↦ (1 : Circle)
  have hcnt : IsCountable (univ : Set W) := by
    rw [isCountable_iff_forall_countable_cell]
    intro n
    match n with
    | 0 => exact inferInstance
    | 1 => exact TauCeti.WedgeSum.circleCellOneEquiv.countable_iff.mpr inferInstance
    | m + 2 =>
      have := TauCeti.WedgeSum.isEmpty_cell_circleCWComplex (S := ℕ) (Nat.le_add_left 2 m)
      exact inferInstance
  have e : (univ : Set W) ≃ₜ W := Homeomorph.Set.univ W
  have hsig : SigmaCompactSpace W := by
    rw [← isSigmaCompact_univ_iff, ← e.range_coe]
    have : SigmaCompactSpace (univ : Set W) := sigmaCompactSpace_of_isCountable
    exact isSigmaCompact_range e.continuous
  have hlind : LindelofSpace W := inferInstance
  have hsep : SeparableSpace W := by
    rw [← isSeparable_univ_iff, ← e.surjective.range_eq]
    have : SeparableSpace (univ : Set W) := separableSpace_of_isCountable
    exact isSeparable_range e.continuous
  have hpara : ParacompactSpace W :=
    e.paracompactSpace_iff.mp (paracompactSpace_of_isCountable (C := (univ : Set W)))
  have hnfc_univ : ¬ FirstCountableTopology (univ : Set W) := fun _ ↦
    _root_.Topology.CWComplex.not_firstCountableTopology_wedgeSum_circle_nat
      e.symm.isEmbedding.firstCountableTopology
  have hnlf : ¬ IsLocallyFinite (univ : Set W) :=
    mt isLocallyFinite_iff_firstCountableTopology.mp hnfc_univ
  have hnlc : ¬ LocallyCompactSpace W := fun hlc ↦
    hnlf (isLocallyFinite_iff_locallyCompactSpace.mpr (e.locallyCompactSpace_iff.mpr hlc))
  have hnsc : ¬ SecondCountableTopology W := fun _ ↦
    _root_.Topology.CWComplex.not_firstCountableTopology_wedgeSum_circle_nat inferInstance
  exact ⟨_root_.Topology.CWComplex.nontrivial_wedgeSum_circle_nat, isConnected_univ,
    _root_.Topology.CWComplex.cellDim_wedgeCircles_of_nonempty, hcnt,
    hsig, hlind, hsep, hpara, inferInstance, hnlf,
    _root_.Topology.CWComplex.not_firstCountableTopology_wedgeSum_circle_nat,
    hnlc, _root_.Topology.CWComplex.not_metrizableSpace_wedgeSum_circle_nat, hnsc⟩

/-- **Counterexample 2**: discrete `ℤ` is a nontrivial, $0$-dimensional, countable, locally finite,
second-countable, locally compact, metrizable CW complex that is not compact. -/
theorem int_univ_isLocallyFinite_secondCountable_not_compact :
    Nontrivial ℤ ∧
      _root_.Topology.RelCWComplex.cellDim (univ : Set ℤ) = 0 ∧
      IsCountable (univ : Set ℤ) ∧
      IsLocallyFinite (univ : Set ℤ) ∧
      SecondCountableTopology ℤ ∧
      LocallyCompactSpace ℤ ∧
      MetrizableSpace ℤ ∧
      ¬ CompactSpace ℤ := by
  have hlf : IsLocallyFinite (univ : Set ℤ) :=
    isLocallyFinite_iff_metrizableSpace.mpr inferInstance
  have hcnt : IsCountable (univ : Set ℤ) := isCountable_of_lindelofSpace
  have hncpt : ¬ CompactSpace ℤ := fun _ ↦
    _root_.Topology.CWComplex.int_univ_not_finite_and_not_isCompact.2.2 isCompact_univ
  exact ⟨inferInstance, _root_.Topology.CWComplex.cellDim_univ_of_discreteTopology, hcnt, hlf,
    inferInstance, inferInstance, inferInstance, hncpt⟩

/-- **Counterexample 3**: the discrete real line (`ℝ` endowed with `⊥ : TopologicalSpace ℝ`) is a
nontrivial, $0$-dimensional, locally finite, locally compact, metrizable, paracompact CW complex
that is neither countable, nor separable, nor Lindelöf, nor second-countable. -/
theorem real_discrete_isLocallyFinite_not_isCountable :
    let t : TopologicalSpace ℝ := ⊥
    let instCW : @_root_.Topology.CWComplex ℝ t (univ : Set ℝ) :=
      @_root_.Topology.CWComplex.ofDiscreteTopology ℝ t ⟨rfl⟩
    let instRel : @_root_.Topology.RelCWComplex ℝ t (univ : Set ℝ) ∅ :=
      @_root_.Topology.CWComplex.instRelCWComplex ℝ t _ instCW
    Nontrivial ℝ ∧
      @_root_.Topology.RelCWComplex.cellDim ℝ t (univ : Set ℝ) ∅ instRel = 0 ∧
      @RelCWComplex.IsLocallyFinite ℝ t (univ : Set ℝ) ∅ instRel ∧
      @LocallyCompactSpace ℝ t ∧
      @MetrizableSpace ℝ t ∧
      @ParacompactSpace ℝ t ∧
      ¬ @RelCWComplex.IsCountable ℝ t (univ : Set ℝ) ∅ instRel ∧
      ¬ @SeparableSpace ℝ t ∧
      ¬ @LindelofSpace ℝ t ∧
      ¬ @SecondCountableTopology ℝ t := by
  let t : TopologicalSpace ℝ := ⊥
  let _ : TopologicalSpace ℝ := t
  have : DiscreteTopology ℝ := ⟨rfl⟩
  have hlf : IsLocallyFinite (univ : Set ℝ) :=
    isLocallyFinite_iff_metrizableSpace.mpr inferInstance
  have hpara : ParacompactSpace ℝ := paracompactSpace_univ_of_isLocallyFinite
  have huncount_R : ¬ Countable ℝ := by
    intro hcnt
    rw [← countable_univ_iff] at hcnt
    exact Cardinal.not_countable_real hcnt
  have hncnt : ¬ IsCountable (univ : Set ℝ) := by
    intro _
    have : Countable (cell (univ : Set ℝ) 0) := countable_cell (univ : Set ℝ) 0
    have hinj : Injective (fun r : ℝ ↦ (⟨r, mem_univ r⟩ : cell (univ : Set ℝ) 0)) :=
      fun _ _ h ↦ congrArg Subtype.val h
    exact huncount_R hinj.countable
  have hnlind : ¬ LindelofSpace ℝ := fun _ ↦ huncount_R countable_of_Lindelof_of_discrete
  have hnsc : ¬ SecondCountableTopology ℝ := fun _ ↦ hnlind inferInstance
  have hnsep : ¬ SeparableSpace ℝ := fun hsep ↦ by
    have : SecondCountableTopology (univ : Set ℝ) :=
      (isSeparable_univ_iff.mpr hsep).secondCountableTopology
    exact hnsc ((Homeomorph.Set.univ ℝ).symm.isEmbedding.secondCountableTopology)
  exact ⟨inferInstance, _root_.Topology.CWComplex.cellDim_univ_of_discreteTopology, hlf,
    inferInstance, inferInstance, hpara, hncnt, hnsep, hnlind, hnsc⟩

end Counterexamples

end CWComplex

end PaperLib.Topology
