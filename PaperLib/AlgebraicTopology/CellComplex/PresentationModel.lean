module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import PaperLib.AlgebraicTopology.CellComplex.D2Complex.PresentationBridge
import PaperLib.AlgebraicTopology.Cellular.Twisted
import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
import PaperLib.Topology.CWComplex.Connectedness
import PaperLib.Topology.CWComplex.SubcomplexCollapse
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
import TauCeti.Topology.CWComplex.Classical.RelativeCWComplex
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Skeleton.CellMap
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Homotopy.Extension.Pushout
import TauCeti.Topology.UnitInterval.OpenSquare

/-!
# Presentation-Complex Reduction for Twisted $H_2$-Nonvanishing on Finite $2$-Complexes

This module reduces twisted second singular homology nonvanishing over $\mathbb{C}$ on an
arbitrary finite path-connected Hausdorff $2$-dimensional CW complex `Z` to a finite presentation
$2$-complex `TauCeti.PresentationComplex R` without changing the fundamental group or rank-one
character local systems:

1. **Finite connected $1$-complexes are homotopy equivalent to wedges of circles**
   (`AlgebraicTopology.exists_homotopyEquiv_wedgeCircles_of_finite_oneComplex`): iterating edge
   collapses along `1`-cells with distinct endpoints reduces any finite connected Hausdorff
   $1$-dimensional CW complex to a single-vertex finite $1$-complex, which is homeomorphic to a
   finite wedge of circles `WedgeSum fun _ : S ↦ (1 : Circle)`.
2. **Finite path-connected $2$-complexes are homotopy equivalent to loop-attached $2$-complexes**
   (`AlgebraicTopology.exists_homotopyEquiv_twoCellAttachment_of_finite_twoComplex`): replacing the
   $1$-skeleton `skeletonLT (@univ Z) 2` by a finite wedge of circles and homotoping each $2$-cell
   attaching map $\partial \mathbb{D}^2 \to W$ to a based loop representing an element $r_i$ of
   the free group `FreeGroup S` yields a homotopy equivalence
   $Z \simeq_h \mathrm{TwoCellAttachment}(\gamma_{r_i})$.
3. **Presentation-complex reduction for twisted $H_2$-nonvanishing**
   (`AlgebraicTopology.exists_finite_presentationComplex_twistedH2_reduction`): passing from the
   indexed $2$-cell attachment $Y$ to `Y₀ := TauCeti.PresentationComplex (Set.range r)` preserves
   $\pi_1$ (hence $H_0$ and $H_1$ with local coefficients) while removing only duplicate relator
   $2$-cells, giving $\chi(Y_0) \le \chi(Y)$ and hence
   $\dim_{\mathbb{C}} H_2(Y_0; \mathbb{C}_{\rho \circ e^{-1}}) \le
   \dim_{\mathbb{C}} H_2(Z; \mathbb{C}_\rho)$.

## Main declarations

* `AlgebraicTopology.exists_homotopyEquiv_wedgeCircles_of_finite_oneComplex`: every finite
  connected Hausdorff $1$-dimensional CW complex is homotopy equivalent to a finite wedge of
  circles.
* `AlgebraicTopology.exists_homotopyEquiv_twoCellAttachment_of_finite_twoComplex`: every finite
  path-connected Hausdorff $2$-dimensional CW complex is homotopy equivalent to a `2`-cell
  attachment on a finite wedge of circles along `PresentationComplex.attachingLoop` words.
* `AlgebraicTopology.exists_finite_presentationComplex_twistedH2_reduction`: reduction of twisted
  $H_2$-nonvanishing over $\mathbb{C}$ from arbitrary finite path-connected Hausdorff $2$-complexes
  to finite presentation $2$-complexes.
* `AlgebraicTopology.exists_nontrivial_sphereOne_homotopyEquiv_wedgeCircles`,
  `AlgebraicTopology.exists_nontrivial_twoComplex_twistedH2_nonvanishing_witness`: concrete
  `[Nontrivial]` witnesses on the $1$-sphere and the $1$-vertex $2$-complex model of $S^2$.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex unitInterval
open PaperLib (SubspaceCollapse)
open scoped ContinuousMap

universe u

namespace AlgebraicTopology

/-! ### 1. Finite Connected 1-Complexes as Wedges of Circles -/

section OneComplexReduction

private lemma norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  rw [Pi.norm_def]; simp

private def closedCellOneSubcomplex {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (e : cell C 1) {x y : cell C 0}
    (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y) :
    CWComplex.Subcomplex C := by
  let I_E : ∀ n, Set (cell C n) | 0 => {x, y} | 1 => {e} | _ + 2 => ∅
  have hclosed : CWComplex.IsCellularClosed C I_E := CWComplex.isCellularClosed_iff.2 fun
    | 0, _, _ => by
      rintro z ⟨w, hw, rfl⟩
      rw [Subsingleton.elim w 0, mem_sphere_zero_iff_norm, norm_zero] at hw
      exact absurd hw zero_ne_one
    | 1, i, hi => by
      rw [mem_singleton_iff.1 hi, hxy]
      have hpt (v : cell C 0) (hv : v ∈ I_E 0) :
          closedCell (C := C) 0 v ⊆ ⋃ m < 1, ⋃ j ∈ I_E m, openCell (C := C) m j := by
        rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
        exact subset_iUnion₂_of_subset 0 zero_lt_one (subset_iUnion₂_of_subset v hv subset_rfl)
      exact union_subset (hpt x (by simp [I_E])) (hpt y (by simp [I_E]))
    | _ + 2, _, hi => hi.elim
  exact CWComplex.Subcomplex.ofIsCellularClosed hclosed

private lemma closedCellOneSubcomplex_I_zero {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (e : cell C 1) {x y : cell C 0}
    (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y) :
    (closedCellOneSubcomplex e hxy).I 0 = {x, y} := rfl

private lemma coe_closedCellOneSubcomplex {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (e : cell C 1) {x y : cell C 0}
    (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y) :
    (closedCellOneSubcomplex e hxy : Set X) = closedCell (C := C) 1 e := by
  dsimp only [closedCellOneSubcomplex]; rw [CWComplex.Subcomplex.coe_ofIsCellularClosed]
  refine subset_antisymm (iUnion₂_subset fun n j ↦ ?_) ?_
  · match n with
    | 0 =>
      rcases j.2 with hj | hj <;>
        rw [hj, openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton]
      · exact (subset_union_left.trans hxy.symm.le).trans (cellFrontier_subset_closedCell 1 e)
      · exact (subset_union_right.trans hxy.symm.le).trans (cellFrontier_subset_closedCell 1 e)
    | 1 => rw [mem_singleton_iff.1 j.2]; exact openCell_subset_closedCell 1 e
    | _ + 2 => exact j.2.elim
  · rw [← cellFrontier_union_openCell_eq_closedCell 1 e, hxy]
    let I_E : ∀ n, Set (cell C n) | 0 => {x, y} | 1 => {e} | _ + 2 => ∅
    have h0 (v : cell C 0) (hv : v ∈ I_E 0) :
        closedCell (C := C) 0 v ⊆ ⋃ n, ⋃ j : I_E n, openCell (C := C) n j := by
      rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
      exact subset_iUnion_of_subset 0 (subset_iUnion_of_subset ⟨v, hv⟩ subset_rfl)
    exact union_subset (union_subset (h0 x (by simp [I_E])) (h0 y (by simp [I_E])))
      (subset_iUnion_of_subset 1 (subset_iUnion_of_subset ⟨e, by simp⟩ subset_rfl))

private lemma contractibleSpace_closedCell_one_of_ne {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (e : cell C 1) {x y : cell C 0}
    (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y)
    (hne : x ≠ y) : ContractibleSpace (closedCell (C := C) 1 e) := by
  let f : closedBall (0 : Fin 1 → ℝ) 1 → closedCell (C := C) 1 e :=
    fun t ↦ ⟨map 1 e t, ⟨t, t.2, rfl⟩⟩
  have hf_cont : Continuous f := ((RelCWComplex.continuousOn 1 e).domRestrict).subtype_mk _
  have hf_surj : Function.Surjective f := fun ⟨_, t, ht, rfl⟩ ↦ ⟨⟨t, ht⟩, rfl⟩
  have hsphere (t : Fin 1 → ℝ) (ht : t ∈ sphere (0 : Fin 1 → ℝ) 1) :
      t = (fun _ ↦ (1 : ℝ)) ∨ t = (fun _ ↦ (-1 : ℝ)) := by
    rw [mem_sphere_zero_iff_norm, norm_fin_one] at ht
    exact ((abs_eq zero_le_one).1 ht).imp (fun h1 ↦ funext fun i ↦ (Fin.eq_zero i).symm ▸ h1)
      fun hm1 ↦ funext fun i ↦ (Fin.eq_zero i).symm ▸ hm1
  have hne_pts : map 1 e (fun _ ↦ (1 : ℝ)) ≠ map 1 e (fun _ ↦ (-1 : ℝ)) := fun heq ↦ by
    have hit (z : cell C 0) (hz : map 0 z ![] ∈ cellFrontier (C := C) 1 e) :
        map 0 z ![] = map 1 e (fun _ ↦ 1) := by
      obtain ⟨t, hts, ht⟩ := hz; rw [← ht]
      rcases hsphere t hts with rfl | rfl <;> [rfl; exact heq.symm]
    exact hne ((RelCWComplex.map_zero_eq_self_iff C).1
      ((hit x (hxy ▸ Or.inl (by simp [closedCell_zero_eq_singleton]))).trans
        (hit y (hxy ▸ Or.inr (by simp [closedCell_zero_eq_singleton]))).symm))
  have hdisj : Disjoint (openCell (C := C) 1 e) (cellFrontier (C := C) 1 e) := by
    rw [hxy, disjoint_union_right, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton,
      ← openCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
    exact ⟨disjoint_openCell_of_ne (by simp), disjoint_openCell_of_ne (by simp)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : map 1 e a.1 = map 1 e b.1 := congrArg Subtype.val hab
    have hsp (c : closedBall (0 : Fin 1 → ℝ) 1) :
        c.1 ∈ ball (0 : Fin 1 → ℝ) 1 ∨ c.1 ∈ sphere (0 : Fin 1 → ℝ) 1 :=
      (lt_or_eq_of_le (mem_closedBall_zero_iff.1 c.2)).imp mem_ball_zero_iff.2
        mem_sphere_zero_iff_norm.2
    rcases hsp a with ha | ha <;> rcases hsp b with hb | hb
    · exact Subtype.ext ((map 1 e).injOn (by rwa [source_eq]) (by rwa [source_eq]) hval)
    · exact False.elim (hdisj.notMem_of_mem_left ⟨a.1, ha, rfl⟩ ⟨b.1, hb, hval.symm⟩)
    · exact False.elim (hdisj.notMem_of_mem_left ⟨b.1, hb, rfl⟩ ⟨a.1, ha, hval⟩)
    · rcases hsphere a.1 ha with ha1 | ham1 <;> rcases hsphere b.1 hb with hb1 | hbm1
      · exact Subtype.ext (ha1.trans hb1.symm)
      · exact False.elim (hne_pts (by rw [← ha1, ← hbm1, hval]))
      · exact False.elim (hne_pts (by rw [← hb1, ← ham1, hval]))
      · exact Subtype.ext (ham1.trans hbm1.symm)
  let h : closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ closedCell (C := C) 1 e :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  have _ := Metric.contractibleSpace_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1) zero_le_one
  exact h.contractibleSpace_iff.1 inferInstance

private lemma exists_oneCell_ne_endpoints {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] [ConnectedSpace C] {u v : cell C 0} (huv : u ≠ v) :
    ∃ (e : cell C 1) (x y : cell C 0), x ≠ y ∧
      cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y := by
  have hconn : (CWComplex.OneSkeletonGraph C).toSimpleGraph.Connected :=
    CWComplex.isConnected_iff_oneSkeletonGraph_connected.1
      (isConnected_iff_connectedSpace.2 inferInstance)
  obtain ⟨w⟩ := hconn ⟨u, trivial⟩ ⟨v, trivial⟩
  cases w with
  | nil => exact False.elim (huv rfl)
  | cons hadj _ =>
    rename_i y _
    obtain ⟨hne, e, he⟩ := Graph.toSimpleGraph_adj .. ▸ hadj
    exact ⟨e, u, y.1, fun h ↦ hne (Subtype.ext h), he⟩

private theorem exists_finite_cwComplex_unique_zeroCell_of_dim_le_one
    {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
    [RelCWComplex.Finite C] [ConnectedSpace C]
    (hdim : ∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell C n)) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)),
      Nonempty (Unique (cell (univ : Set W) 0)) ∧
      (∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell (univ : Set W) n)) ∧ Nonempty (C ≃ₕ W) := by
  suffices h : ∀ (k : ℕ) (Y : Type u) [TopologicalSpace Y] [T2Space Y] (D : Set Y)
      [CWComplex D] [RelCWComplex.Finite D] [ConnectedSpace D],
      (∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell D n)) → Nat.card (cell D 0) = k →
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
        (_ : RelCWComplex.Finite (univ : Set W)),
        Nonempty (Unique (cell (univ : Set W) 0)) ∧
        (∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell (univ : Set W) n)) ∧ Nonempty (D ≃ₕ W) from
    h (Nat.card (cell C 0)) X C hdim rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Y _ _ D _ _ _ hdimD hk
    have : _root_.Finite (cell D 0) := RelCWComplex.FiniteType.finite_cell 0
    have hconn : (CWComplex.OneSkeletonGraph D).toSimpleGraph.Connected :=
      CWComplex.isConnected_iff_oneSkeletonGraph_connected.1
        (isConnected_iff_connectedSpace.2 inferInstance)
    have hnonempty0 : Nonempty (cell D 0) := ⟨hconn.nonempty.some.1⟩
    have hk_pos : 0 < k := hk ▸ Nat.card_pos
    by_cases hk1 : k = 1
    · obtain ⟨hsub0, _⟩ := Nat.card_eq_one_iff_unique.1 (hk.trans hk1)
      obtain ⟨v₀⟩ := hnonempty0
      let I_E : ∀ n, Set (cell D n) | 0 => {v₀} | _ + 1 => ∅
      have hclosed : CWComplex.IsCellularClosed D I_E := CWComplex.isCellularClosed_iff.2 fun
        | 0, _, _ => by
          rintro z ⟨w, hw, rfl⟩
          rw [Subsingleton.elim w 0, mem_sphere_zero_iff_norm, norm_zero] at hw
          exact absurd hw zero_ne_one
        | _ + 1, _, hi => hi.elim
      let E : CWComplex.Subcomplex D := CWComplex.Subcomplex.ofIsCellularClosed hclosed
      have hE_eq : (E : Set Y) = {map 0 v₀ ![]} := by
        dsimp only [E]; rw [CWComplex.Subcomplex.coe_ofIsCellularClosed]
        refine subset_antisymm (iUnion₂_subset fun n j ↦ ?_)
          (subset_iUnion₂_of_subset 0 ⟨v₀, rfl⟩ (by rw [openCell_zero_eq_singleton]))
        cases n with
        | zero => rw [mem_singleton_iff.1 j.2, openCell_zero_eq_singleton]
        | succ _ => exact j.2.elim
      have hE_ne : (E : Set Y).Nonempty := hE_eq ▸ singleton_nonempty _
      have hE_sub : (Subtype.val ⁻¹' (E : Set Y) : Set D).Subsingleton := fun a ha b hb ↦
        Subtype.ext ((by simpa [hE_eq] using ha : a.1 = _).trans
          (by simpa [hE_eq] using hb : b.1 = _).symm)
      let := CWComplex.Subcomplex.t2Space_collapse E hE_ne
      let := CWComplex.Subcomplex.cwComplexCollapse E hE_ne
      let := CWComplex.Subcomplex.finite_collapse E hE_ne
      have : IsEmpty ↥(E.I 0)ᶜ := ⟨fun ⟨w, hw⟩ ↦ hw (hsub0.elim w v₀ ▸ mem_singleton v₀)⟩
      let e0 := (CWComplex.Subcomplex.collapseCellZeroEquiv E hE_ne).trans
        (Equiv.sumEmpty PUnit.{u + 1} ↥(E.I 0)ᶜ)
      have hdimQ : ∀ ⦃n : ℕ⦄, 2 ≤ n →
          IsEmpty (cell (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set Y) : Set D))) n) :=
        fun n hn ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
          have := hdimD (by omega : 2 ≤ m + 2)
          exact (CWComplex.Subcomplex.collapseCellSuccEquiv E hE_ne (m + 1)).isEmpty
      exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, ⟨e0.unique⟩, hdimQ,
        ⟨(SubspaceCollapse.subsingletonHomeomorph hE_sub).toHomotopyEquiv⟩⟩
    · have _ : Nontrivial (cell D 0) :=
        Finite.one_lt_card_iff_nontrivial.1 (hk ▸ lt_of_le_of_ne hk_pos (Ne.symm hk1))
      obtain ⟨u, v, huv⟩ := exists_pair_ne (cell D 0)
      obtain ⟨e, x, y, hxy_ne, hxy⟩ := exists_oneCell_ne_endpoints (C := D) huv
      let E : CWComplex.Subcomplex D := closedCellOneSubcomplex e hxy
      have hE_coe : (E : Set Y) = closedCell (C := D) 1 e := coe_closedCellOneSubcomplex e hxy
      have hE_ne : (E : Set Y).Nonempty := hE_coe ▸ ⟨map 1 e 0, map_zero_mem_closedCell 1 e⟩
      have _ : ContractibleSpace (E : Set Y) := (Homeomorph.setCongr hE_coe).contractibleSpace_iff.2
        (contractibleSpace_closedCell_one_of_ne e hxy hxy_ne)
      let Q := SubspaceCollapse (Subtype.val ⁻¹' (E : Set Y) : Set D)
      let : T2Space Q := CWComplex.Subcomplex.t2Space_collapse E hE_ne
      let : CWComplex (univ : Set Q) := CWComplex.Subcomplex.cwComplexCollapse E hE_ne
      let : RelCWComplex.Finite (univ : Set Q) := CWComplex.Subcomplex.finite_collapse E hE_ne
      have _ : ConnectedSpace Q := by
        rw [connectedSpace_iff_univ,
          ← (SubspaceCollapse.mk_surjective (Subtype.val ⁻¹' (E : Set Y) : Set D)).range_eq]
        exact isConnected_range (SubspaceCollapse.continuous_mk _)
      have _ : ConnectedSpace (univ : Set Q) :=
        (Homeomorph.Set.univ Q).symm.connectedSpace_iff.1 inferInstance
      have hdimQ : ∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell (univ : Set Q) n) := fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have := hdimD (by omega : 2 ≤ m + 2)
        exact (CWComplex.Subcomplex.collapseCellSuccEquiv E hE_ne (m + 1)).isEmpty
      have hcard_Q : Nat.card (cell (univ : Set Q) 0) < k := by
        classical
        have hsum : 2 + Nat.card ↥(E.I 0)ᶜ = k := by
          rw [← Set.ncard_pair hxy_ne, ← closedCellOneSubcomplex_I_zero e hxy,
            ← Nat.card_coe_set_eq (E.I 0), ← hk, ← Nat.card_sum,
            Nat.card_congr (Equiv.Set.sumCompl (E.I 0))]
        rw [Nat.card_congr (CWComplex.Subcomplex.collapseCellZeroEquiv E hE_ne), Nat.card_sum,
          Nat.card_unique]; omega
      obtain ⟨W, htop, ht2, hcw, hfin, huniqW, hdimW, ⟨heqW⟩⟩ :=
        ih (Nat.card (cell (univ : Set Q) 0)) hcard_Q Q (univ : Set Q) hdimQ rfl
      exact ⟨W, htop, ht2, hcw, hfin, huniqW, hdimW,
        ⟨(CWComplex.Subcomplex.collapseHomotopyEquiv E).trans
          ((Homeomorph.Set.univ Q).symm.toHomotopyEquiv.trans heqW)⟩⟩

private def wedgeHomeomorphOfUniqueZeroCellOfDimLeOne
    {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (@univ W)]
    [RelCWComplex.Finite (@univ W)] [Unique (cell (univ : Set W) 0)]
    (hdim : ∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell (univ : Set W) n)) :
    (WedgeSum fun _ : cell (univ : Set W) 1 ↦ (1 : Circle)) ≃ₜ W := by
  let S := cell (univ : Set W) 1
  let w₀ : W := map (C := (univ : Set W)) 0 default ![]
  have hskel1 : (skeletonLT (univ : Set W) 1 : Set W) = {w₀} := by
    rw [skeletonLT_one_eq_insert, insert_empty_eq]
    congr 1; exact congrArg (map 0 default) (Subsingleton.elim 0 ![])
  have hbd (j : S) {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
      map (C := (univ : Set W)) 1 j x = w₀ := by
    have hmem : map (C := (univ : Set W)) 1 j x ∈ (skeletonLT (univ : Set W) 1 : Set W) :=
      cellFrontier_subset_skeletonLT 1 j ⟨x, hx, rfl⟩
    rwa [hskel1, mem_singleton_iff] at hmem
  have hpm (c : ℝ) (hc : |c| = 1) : (fun _ : Fin 1 ↦ c) ∈ sphere (0 : Fin 1 → ℝ) 1 :=
    mem_sphere_zero_iff_norm.2 (by rw [norm_fin_one, hc])
  let seg : C(I, closedBall (0 : Fin 1 → ℝ) 1) :=
    ⟨fun t ↦ ⟨fun _ ↦ 2 * (t : ℝ) - 1, mem_closedBall_zero_iff.2 (by
      rw [norm_fin_one, abs_le]; exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩,
      Continuous.subtype_mk (continuous_pi fun _ ↦ by fun_prop) _⟩
  let γ (j : S) : Path w₀ w₀ :=
    { toContinuousMap := (⟨fun y : closedBall (0 : Fin 1 → ℝ) 1 ↦ map 1 j y,
          continuous_map_closedBall j⟩ : C(_, W)).comp seg
      source' := by
        change map 1 j (fun _ ↦ 2 * (0 : ℝ) - 1) = w₀
        norm_num; exact hbd j (hpm _ (by norm_num))
      target' := by
        change map 1 j (fun _ ↦ 2 * (1 : ℝ) - 1) = w₀
        norm_num; exact hbd j (hpm _ (by norm_num)) }
  let g : C(WedgeSum fun _ : S ↦ (1 : Circle), W) :=
    WedgeSum.lift (fun j ↦ (γ j).toCircle) w₀ (fun j ↦ (γ j).toCircle_one)
  have hg_cell (j : S) (x : Fin 1 → ℝ) (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
      g (WedgeSum.circleCellMap S j x) = map 1 j x := by
    dsimp only [g]; rw [WedgeSum.circleCellMap_apply, WedgeSum.lift_incl]
    have hx' : -1 ≤ x 0 ∧ x 0 ≤ 1 := by
      simpa [norm_fin_one, abs_le] using mem_closedBall_zero_iff.1 hx
    let t : I := ⟨(x 0 + 1) / 2, by linarith, by linarith⟩
    have hexp : Circle.exp (Real.pi * x 0 + Real.pi) = Circle.exp (2 * Real.pi * t) := by
      congr 1; dsimp only [t]; ring
    rw [hexp, (γ j).toCircle_exp t]
    change map 1 j (fun _ ↦ 2 * ((x 0 + 1) / 2) - 1) = map 1 j x
    congr 1; ext i; rw [Subsingleton.elim i 0]; ring
  have hg_surj : Function.Surjective g := fun y ↦ by
    have hy : y ∈ ⋃ (n : ℕ) (j : cell (univ : Set W) n), openCell (C := (univ : Set W)) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ y
    obtain ⟨n, j, x, hx, rfl⟩ := mem_iUnion₂.1 hy
    match n with
    | 0 =>
      rw [Subsingleton.elim j default, Subsingleton.elim x ![]]
      exact ⟨_, WedgeSum.lift_base _ _ _⟩
    | 1 => exact ⟨WedgeSum.circleCellMap S j x, hg_cell j x (ball_subset_closedBall hx)⟩
    | n + 2 => exact (hdim (by omega : 2 ≤ n + 2)).elim j
  have hrep (w : WedgeSum fun _ : S ↦ (1 : Circle)) :
      w = WedgeSum.base _ ∨
        ∃ (j : S) (x : Fin 1 → ℝ), x ∈ ball 0 1 ∧ w = WedgeSum.circleCellMap S j x := by
    induction w using WedgeSum.ind with
    | base => exact Or.inl rfl
    | incl j z =>
      by_cases hz : z = 1
      · exact Or.inl (hz ▸ WedgeSum.incl_apply_self j)
      · have hmem : WedgeSum.incl (fun _ : S ↦ (1 : Circle)) j z ∈
            WedgeSum.circleCellMap S j '' ball 0 1 := by
          rw [WedgeSum.image_circleCellMap_ball]
          exact ⟨⟨z, rfl⟩, fun h ↦ hz (by rwa [mem_singleton_iff, WedgeSum.incl_eq_base_iff] at h)⟩
        obtain ⟨x, hx, hxz⟩ := hmem
        exact Or.inr ⟨j, x, hx, hxz.symm⟩
  have hne_base (j : S) (x : Fin 1 → ℝ) (hx : x ∈ ball 0 1) :
      g (WedgeSum.base _) ≠ g (WedgeSum.circleCellMap S j x) := fun hval ↦ by
    have hdisj : Disjoint (openCell (C := (univ : Set W)) 0 default)
        (openCell (C := (univ : Set W)) 1 j) := disjoint_openCell_of_ne (by simp)
    rw [WedgeSum.lift_base, hg_cell j x (ball_subset_closedBall hx)] at hval
    exact hdisj.notMem_of_mem_left (by rw [openCell_zero_eq_singleton]; rfl) ⟨x, hx, hval.symm⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases hrep a with rfl | ⟨j₁, x₁, hx₁, rfl⟩ <;> rcases hrep b with rfl | ⟨j₂, x₂, hx₂, rfl⟩
    · rfl
    · exact False.elim (hne_base j₂ x₂ hx₂ hab)
    · exact False.elim (hne_base j₁ x₁ hx₁ hab.symm)
    · have hval : map 1 j₁ x₁ = map 1 j₂ x₂ :=
        (hg_cell j₁ x₁ (ball_subset_closedBall hx₁)).symm.trans
          (hab.trans (hg_cell j₂ x₂ (ball_subset_closedBall hx₂)))
      obtain ⟨rfl, rfl⟩ :=
        (map_eq_map_iff (mem_ball_zero_iff.1 hx₁) (mem_ball_zero_iff.1 hx₂)).1 hval
      rfl
  let _ : _root_.Finite S := RelCWComplex.FiniteType.finite_cell 1
  let _ : CompactSpace (WedgeSum fun _ : S ↦ (1 : Circle)) :=
    (WedgeSum.isQuotientMap_sumElim (x := fun _ : S ↦ (1 : Circle))).surjective.compactSpace
      WedgeSum.isQuotientMap_sumElim.continuous
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩) g.continuous

/-- **Wedge-of-circles model for finite connected $1$-dimensional CW complexes**: every finite
connected Hausdorff $1$-dimensional CW complex `C` in an ambient space `X : Type u` is homotopy
equivalent to `WedgeSum fun _ : S ↦ (1 : Circle)` for a finite type `S : Type u`. -/
theorem exists_homotopyEquiv_wedgeCircles_of_finite_oneComplex
    {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
    [RelCWComplex.Finite C] [ConnectedSpace C]
    (hdim : ∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell C n)) :
    ∃ (S : Type u) (_ : Finite S),
      Nonempty (C ≃ₕ WedgeSum fun _ : S ↦ (1 : Circle)) := by
  obtain ⟨W, _, _, _, _, ⟨huniqW⟩, hdimW, ⟨heqW⟩⟩ :=
    exists_finite_cwComplex_unique_zeroCell_of_dim_le_one C hdim
  let _ : Unique (cell (univ : Set W) 0) := huniqW
  let S := cell (univ : Set W) 1
  have hfinS : _root_.Finite S := RelCWComplex.FiniteType.finite_cell 1
  exact ⟨S, hfinS, ⟨heqW.trans
    (wedgeHomeomorphOfUniqueZeroCellOfDimLeOne hdimW).symm.toHomotopyEquiv⟩⟩

end OneComplexReduction

/-! ### 2. Reducing Finite 2-Complexes to Loop-Attached 2-Cell Models -/

section TwoComplexAttachment

private def universalBoundaryToCircle : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of Circle :=
  TwoCellAttachment.attachingMap (fun _ : PUnit.{1} ↦ Circle.expLoop) PUnit.unit

private theorem twoCellAttachment_attachingMap_apply {X : Type} [TopologicalSpace X] {x : X}
    {ι : Type} (γ : ι → Path x x) (i : ι) (z : TopCat.diskBoundary.{0} 2) :
    let q : I × I := Homeomorph.piFinTwo (fun _ ↦ I)
      (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z))
    TwoCellAttachment.attachingMap γ i z = if q.1 = 0 then γ i q.2 else x := by
  intro q; apply TwoCellAttachment.incl_injective (γ := γ)
  rw [TwoCellAttachment.incl_attachingMap_apply, TwoCellAttachment.diskCell_apply]
  rw [show (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
    diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = q from rfl]
  have hmem : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 :=
    (piFinTwo_diskHomeomorphCube_notMem_iff _).2 ⟨z, rfl⟩
  split_ifs with h0
  · rcases q with ⟨q1, q2⟩; dsimp only at h0; subst h0; exact TwoCellAttachment.cell_apply_zero i q2
  · rcases q with ⟨q1, q2⟩; dsimp only at h0
    rcases unitInterval.notMem_Ioo_prod_Ioo_iff.1 hmem with hq10 | hq11 | hq20 | hq21
    · exact absurd hq10 h0
    · dsimp only at hq11; subst hq11; exact TwoCellAttachment.cell_apply_one i q2
    · dsimp only at hq20; subst hq20; exact TwoCellAttachment.cell_source i q1
    · dsimp only at hq21; subst hq21; exact TwoCellAttachment.cell_target i q1

private theorem universalBoundaryToCircle_eq (z : TopCat.diskBoundary.{0} 2) :
    let q : I × I := Homeomorph.piFinTwo (fun _ ↦ I)
      (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z))
    universalBoundaryToCircle z = if q.1 = 0 then unitToCircle q.2 else 1 := by
  intro q; rw [universalBoundaryToCircle, twoCellAttachment_attachingMap_apply]
  split_ifs with h0
  · exact (Circle.expLoop_apply q.2).trans (unitToCircle_apply q.2).symm
  · rfl

private theorem twoCellAttachment_attachingMap_eq
    {X : Type} [TopologicalSpace X] {x : X} {ι : Type} (γ : ι → Path x x) (i : ι) :
    TwoCellAttachment.attachingMap γ i =
      universalBoundaryToCircle ≫ TopCat.ofHom (γ i).toCircle := by
  ext z
  rw [twoCellAttachment_attachingMap_apply, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    universalBoundaryToCircle_eq]
  split_ifs with h0
  · exact ((γ i).toCircle_unitToCircle _).symm
  · exact (γ i).toCircle_one.symm

private lemma universalBoundaryToCircle_comp_homotopic_inv :
    let e : TopCat.diskBoundary.{0} 2 ≃ₜ Circle :=
      Homeomorph.ulift.trans EuclideanSpace.sphereHomeomorphCircle
    let u : C(Circle, Circle) := universalBoundaryToCircle.hom.comp (e.symm : C(Circle, _))
    let invC : C(Circle, Circle) := ⟨(·⁻¹), continuous_inv⟩
    u.Homotopic invC := by
  intro e u invC
  have hne : ∀ z : Circle, u z ≠ -(z⁻¹) := by
    intro z hEq
    obtain ⟨t, rfl⟩ := unitToCircle_surjective z
    let s : TopCat.diskBoundary.{0} 2 := e.symm (unitToCircle t)
    let w : Fin 2 → ℝ :=
      (diskHomeomorphClosedBall 2 (TopCat.diskBoundaryInclusion 2 s) : Fin 2 → ℝ)
    let q : I × I :=
      Homeomorph.piFinTwo (fun _ ↦ I) (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 s))
    have hs_down : (s.down : EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
      dsimp only [s]; rw [unitToCircle_apply]
      exact EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp (2 * Real.pi * t)
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let r : ℝ := gauge (L '' closedBall 0 1) (L s.down.1) / gauge (closedBall 0 1) (L s.down.1)
    have hr_nonneg : 0 ≤ r := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
    have hw_eq : w = r • (L s.down.1) := by
      dsimp only [w]
      rw [coe_diskHomeomorphClosedBall_apply, ContinuousLinearEquiv.unitBallHomeomorph_apply]; rfl
    have hw_norm : ‖w‖ = 1 :=
      (norm_diskHomeomorphClosedBall_eq_one_iff (TopCat.diskBoundaryInclusion 2 s)).2 ⟨s, rfl⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg fun hr0 ↦ by
      rw [hw_eq, ← hr0, zero_smul, norm_zero] at hw_norm; exact zero_ne_one hw_norm
    have hw0 : w 0 = r * Real.cos (2 * Real.pi * t) := by
      rw [hw_eq, Pi.smul_apply, smul_eq_mul]
      change r * (s.down : EuclideanSpace ℝ (Fin 2)) 0 = _; rw [hs_down]; rfl
    have hw1 : w 1 = r * Real.sin (2 * Real.pi * t) := by
      rw [hw_eq, Pi.smul_apply, smul_eq_mul]
      change r * (s.down : EuclideanSpace ℝ (Fin 2)) 1 = _; rw [hs_down]; rfl
    have hw1_abs : |w 1| ≤ 1 := by
      have := norm_le_pi_norm w 1; rwa [hw_norm, Real.norm_eq_abs] at this
    have hq_eq (i : Fin 2) :
        (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 s) i : ℝ) = (w i + 1) / 2 := by
      rw [diskHomeomorphCube_apply]; exact coe_cubeHomeomorphClosedBall_symm_apply (N := Fin 2) _ i
    have hq1 : (q.1 : ℝ) = (w 0 + 1) / 2 := hq_eq 0
    have hq2 : (q.2 : ℝ) = (w 1 + 1) / 2 := hq_eq 1
    have hu : u (unitToCircle t) = if q.1 = 0 then unitToCircle q.2 else 1 :=
      universalBoundaryToCircle_eq s
    rw [hu] at hEq
    have hinv_re : ((-(unitToCircle t)⁻¹ : Circle) : ℂ).re = -Real.cos (2 * Real.pi * t) := by
      rw [unitToCircle_apply]
      change -(((Circle.exp (2 * Real.pi * t) : Circle)⁻¹ : Circle) : ℂ).re = _
      rw [← Circle.exp_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hinv_im : ((-(unitToCircle t)⁻¹ : Circle) : ℂ).im = Real.sin (2 * Real.pi * t) := by
      rw [unitToCircle_apply]
      change -(((Circle.exp (2 * Real.pi * t) : Circle)⁻¹ : Circle) : ℂ).im = _
      rw [← Circle.exp_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
    split_ifs at hEq with h0
    · have hEqC : ((unitToCircle q.2 : Circle) : ℂ) = ((-(unitToCircle t)⁻¹ : Circle) : ℂ) :=
        congrArg Subtype.val hEq
      have hw0_neg1 : w 0 = -1 := by have : (q.1 : ℝ) = 0 := congrArg Subtype.val h0; linarith
      have hangle : 2 * Real.pi * (q.2 : ℝ) = Real.pi * w 1 + Real.pi := by rw [hq2]; ring
      have him := congrArg Complex.im hEqC
      rw [unitToCircle_apply, hangle, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi,
        hinv_im] at him
      have hre := congrArg Complex.re hEqC
      rw [unitToCircle_apply, hangle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi,
        hinv_re] at hre
      rcases lt_trichotomy (Real.sin (2 * Real.pi * t)) 0 with hsin | hsin | hsin
      · have hw1_neg : w 1 < 0 := hw1 ▸ mul_neg_of_pos_of_neg hr_pos hsin
        have : -1 ≤ w 1 := (abs_le.1 hw1_abs).1
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos] : 0 ≤ -(Real.pi * w 1)) (by nlinarith [Real.pi_pos])
        rw [Real.sin_neg] at hsin_nn; linarith
      · have hw1_zero : w 1 = 0 := by rw [hw1, hsin, mul_zero]
        rw [hw1_zero, mul_zero, Real.cos_zero] at hre
        have hcos_sq : Real.cos (2 * Real.pi * t) ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq (2 * Real.pi * t); rw [hsin] at this; linarith
        rcases sq_eq_one_iff.1 hcos_sq with h1 | hm1
        · have : Real.cos (2 * Real.pi * t) < 0 := by nlinarith
          linarith
        · rw [hm1] at hre; norm_num at hre
      · have hw1_pos : 0 < w 1 := hw1 ▸ mul_pos hr_pos hsin
        have : w 1 ≤ 1 := (abs_le.1 hw1_abs).2
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity : 0 ≤ Real.pi * w 1) (by nlinarith [Real.pi_pos])
        linarith
    · have hre := congrArg Complex.re (congrArg Subtype.val hEq)
      rw [Circle.coe_one, Complex.one_re, hinv_re] at hre
      have hcos : Real.cos (2 * Real.pi * t) = -1 := by linarith
      have hsin : Real.sin (2 * Real.pi * t) = 0 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * t); rw [hcos] at this
        nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t))]
      have hw0' : w 0 = -r := by rw [hw0, hcos, mul_neg_one]
      have hw1' : w 1 = 0 := by rw [hw1, hsin, mul_zero]
      have hr_le : r ≤ 1 := by
        have := norm_le_pi_norm w 0
        rwa [hw_norm, hw0', Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos] at this
      have h1_le : 1 ≤ r := by
        rw [← hw_norm, pi_norm_le_iff_of_nonneg hr_nonneg]
        intro i; fin_cases i <;> simp [hw0', hw1', abs_of_pos hr_pos, hr_nonneg]
      apply h0; ext; rw [hq1, hw0', le_antisymm hr_le h1_le]; norm_num
  let raw : I × Circle → ℂ := fun p ↦
    (1 - (p.1 : ℝ) : ℂ) * (u p.2 : ℂ) + (p.1 : ℝ) * ((p.2⁻¹ : Circle) : ℂ)
  have hraw_ne : ∀ p : I × Circle, raw p ≠ 0 := fun ⟨s, z⟩ hzero ↦ by
    have heq : (1 - (s : ℝ) : ℂ) * (u z : ℂ) = -((s : ℝ) : ℂ) * ((z⁻¹ : Circle) : ℂ) := by
      dsimp only [raw] at hzero; linear_combination hzero
    have hnorm := congrArg norm heq
    have hns : ‖(1 - (s : ℝ) : ℂ)‖ = 1 - (s : ℝ) := by
      have : (1 - (s : ℝ) : ℂ) = ((1 - (s : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
    have hns' : ‖-((s : ℝ) : ℂ)‖ = (s : ℝ) := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    rw [norm_mul, norm_mul, hns, hns', Circle.norm_coe, Circle.norm_coe, mul_one, mul_one] at hnorm
    have hs_half : (s : ℝ) = 1 / 2 := by linarith
    rw [hs_half] at heq; norm_num at heq
    exact hne z (Subtype.ext (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
      (by simpa [neg_mul] using heq)))
  have hraw_cont : Continuous raw := by dsimp only [raw]; fun_prop
  refine ⟨{
    toFun := fun p ↦ ⟨raw p / ‖raw p‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.2 (hraw_ne p)), div_self (norm_pos_iff.2 (hraw_ne p)).ne'])⟩
    continuous_toFun := Continuous.subtype_mk
      (hraw_cont.div (Complex.continuous_ofReal.comp (continuous_norm.comp hraw_cont))
        fun p ↦ Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hraw_ne p)).ne') _
    map_zero_left := fun z ↦ by ext; simp [raw]
    map_one_left := fun z ↦ by ext; simp [raw, invC] }⟩

private lemma exists_homotopyEquiv_twoCellAttachment_attaching {S : Type}
    (a' : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of (WedgeSum fun _ : S ↦ (1 : Circle))) :
    ∃ r : FreeGroup S,
      a'.hom.Homotopic
        (TwoCellAttachment.attachingMap (fun _ : PUnit.{1} ↦
          PresentationComplex.attachingLoop r) PUnit.unit).hom := by
  let e : TopCat.diskBoundary.{0} 2 ≃ₜ Circle :=
    Homeomorph.ulift.trans EuclideanSpace.sphereHomeomorphCircle
  let eC : C(TopCat.diskBoundary.{0} 2, Circle) := e
  let eC' : C(Circle, TopCat.diskBoundary.{0} 2) := e.symm
  let invC : C(Circle, Circle) := ⟨(·⁻¹), continuous_inv⟩
  let v₀ : C(Circle, TopCat.diskBoundary.{0} 2) := eC'.comp invC
  have hid2 : eC'.comp eC = ContinuousMap.id (TopCat.diskBoundary.{0} 2) :=
    ContinuousMap.ext e.symm_apply_apply
  have hiv : (invC.comp universalBoundaryToCircle.hom).Homotopic eC := by
    have h1 : ((invC.comp (universalBoundaryToCircle.hom.comp eC')).comp eC).Homotopic
        ((invC.comp invC).comp eC) :=
      ((ContinuousMap.Homotopic.refl invC).comp
        universalBoundaryToCircle_comp_homotopic_inv).comp (.refl eC)
    rw [show invC.comp invC = ContinuousMap.id Circle from ContinuousMap.ext inv_inv,
      ContinuousMap.id_comp] at h1
    simpa only [ContinuousMap.comp_assoc, hid2, ContinuousMap.comp_id] using h1
  have hv₀ : (v₀.comp universalBoundaryToCircle.hom).Homotopic
      (ContinuousMap.id (TopCat.diskBoundary.{0} 2)) := by
    have h := (ContinuousMap.Homotopic.refl eC').comp hiv; rwa [hid2] at h
  let W' := WedgeSum fun _ : S ↦ (1 : Circle)
  let baseW' : W' := WedgeSum.base _
  have ha'_step : a'.hom.Homotopic ((a'.hom.comp v₀).comp universalBoundaryToCircle.hom) := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using
      ((ContinuousMap.Homotopic.refl a'.hom).comp hv₀).symm
  let g₀ : C(Circle, W') := a'.hom.comp v₀
  let e' := EuclideanSpace.sphereHomeomorphCircle
  let e'C : C(Sphere1, Circle) := e'
  let e'C' : C(Circle, Sphere1) := e'.symm
  obtain ⟨⟨p⟩, hp⟩ := HomotopyGroup.surjective_toFreeSphere (n := 1) baseW'
    (ContinuousMap.FreeHomotopySet.mk (g₀.comp e'C))
  let f₁ : C(Circle, W') := (GenLoop.toSphere p).comp e'C'
  have hf₁ : f₁.Homotopic g₀ := by
    have h := (ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.1 hp).comp (.refl e'C')
    have hid : e'C.comp e'C' = ContinuousMap.id Circle := ContinuousMap.ext e'.apply_symm_apply
    simpa only [f₁, ContinuousMap.comp_assoc, hid, ContinuousMap.comp_id] using h
  let c : Circle := e' (TauCeti.sphereNorthPole 1)
  let β : Path (1 : Circle) c := PathConnectedSpace.somePath 1 c
  let rotC : C(Circle, Circle) := ⟨fun z ↦ c * z, continuous_const.mul continuous_id⟩
  let f₂ : C(Circle, W') := f₁.comp rotC
  have hf₁₂ : f₁.Homotopic f₂ := ⟨{
    toFun := fun q ↦ f₁ (β q.1 * q.2)
    continuous_toFun := f₁.continuous.comp ((β.continuous.comp continuous_fst).mul continuous_snd)
    map_zero_left := fun z ↦ by simp [β]
    map_one_left := fun z ↦ by simp [β, f₂, rotC] }⟩
  have hf₂_one : f₂ 1 = baseW' := by
    dsimp only [f₂, rotC, f₁, e'C', c]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one, e'.symm_apply_apply]
    exact GenLoop.toSphere_sphereNorthPole p
  let γ : Path baseW' baseW' :=
    { toContinuousMap := f₂.comp unitToCircle
      source' := by simp [hf₂_one]
      target' := by simp [hf₂_one] }
  have hγ_circle : γ.toCircle = f₂ := ContinuousMap.ext fun z ↦ by
    obtain ⟨t, rfl⟩ := unitToCircle_surjective z; exact γ.toCircle_unitToCircle t
  let r : FreeGroup S := WedgeSum.circleFundamentalGroupMulEquiv S
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have hγ_att : γ.Homotopic (PresentationComplex.attachingLoop r) :=
    Path.Homotopic.Quotient.eq.mp <| congrArg FundamentalGroup.toPath <|
      (WedgeSum.circleFundamentalGroupMulEquiv S).injective
        (PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop r).symm
  obtain ⟨Hγ⟩ := hγ_att
  have hγ_toCircle : γ.toCircle.Homotopic (PresentationComplex.attachingLoop r).toCircle := by
    let tOf : Circle → I := fun z ↦ (unitToCircle_surjective z).choose
    have htOf (z : Circle) : unitToCircle (tOf z) = z := (unitToCircle_surjective z).choose_spec
    let qmap : C(I × I, I × Circle) := ContinuousMap.prodMap (ContinuousMap.id I) unitToCircle
    have hqmap_quot : IsQuotientMap qmap :=
      qmap.continuous.isClosedMap.isQuotientMap qmap.continuous
        (Function.surjective_id.prodMap unitToCircle_surjective)
    let G : I × Circle → W' := fun p ↦ Hγ (p.1, tOf p.2)
    have hG_comp : G ∘ qmap = Hγ := by
      ext ⟨s, t⟩; change Hγ (s, tOf (unitToCircle t)) = Hγ (s, t)
      rcases eq_or_of_unitToCircle_eq (htOf (unitToCircle t)) with h | ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h]
      · rw [h0, h1, Hγ.eq_fst s (Or.inl rfl), Hγ.eq_fst s (Or.inr rfl)]
        exact γ.source.trans γ.target.symm
      · rw [h1, h0, Hγ.eq_fst s (Or.inr rfl), Hγ.eq_fst s (Or.inl rfl)]
        exact γ.target.trans γ.source.symm
    refine ⟨⟨⟨G, hqmap_quot.continuous_iff.2 (hG_comp ▸ Hγ.continuous)⟩,
      fun z ↦ by
        dsimp only [G]; rw [Hγ.apply_zero, ← htOf z, Path.toCircle_unitToCircle, htOf z]; rfl,
      fun z ↦ by
        dsimp only [G]; rw [Hγ.apply_one, ← htOf z, Path.toCircle_unitToCircle, htOf z]; rfl⟩⟩
  refine ⟨r, ?_⟩
  have htot : a'.hom.Homotopic ((PresentationComplex.attachingLoop r).toCircle.comp
      universalBoundaryToCircle.hom) :=
    ha'_step.trans (((hf₁.symm.trans hf₁₂).trans (hγ_circle ▸ hγ_toCircle)).comp
      (.refl universalBoundaryToCircle.hom))
  have heq_att : (PresentationComplex.attachingLoop r).toCircle.comp
      universalBoundaryToCircle.hom = (TwoCellAttachment.attachingMap (fun _ : PUnit.{1} ↦
        PresentationComplex.attachingLoop r) PUnit.unit).hom :=
    (congrArg TopCat.Hom.hom (twoCellAttachment_attachingMap_eq
      (fun _ : PUnit.{1} ↦ PresentationComplex.attachingLoop r) PUnit.unit)).symm
  rwa [heq_att] at htot

/-- **Loop-attached $2$-complex model for finite path-connected $2$-complexes**: every finite
path-connected Hausdorff $2$-dimensional CW complex `Z` is homotopy equivalent to a `2`-cell
attachment `TwoCellAttachment (fun i : ι ↦ PresentationComplex.attachingLoop (r i))` on a finite
wedge of circles `WedgeSum fun _ : S ↦ (1 : Circle)`. -/
theorem exists_homotopyEquiv_twoCellAttachment_of_finite_twoComplex
    (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (@univ Z)]
    [RelCWComplex.Finite (@univ Z)] [PathConnectedSpace Z]
    (hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) :
    ∃ (S : Type) (_ : Finite S) (ι : Type) (_ : Finite ι) (r : ι → FreeGroup S),
      Nonempty (Z ≃ₕ TwoCellAttachment fun i ↦ PresentationComplex.attachingLoop (r i)) := by
  let X₁ : Set Z := (skeletonLT (@univ Z) 2 : Set Z)
  have _ : ConnectedSpace (@univ Z) :=
    (Homeomorph.Set.univ Z).symm.connectedSpace_iff.1 inferInstance
  have hconnSkel : IsConnected (skeleton (@univ Z) 1 : Set Z) :=
    (CWComplex.isConnected_iff_isConnected_skeleton_one (C := @univ Z)).1
      (isConnected_iff_connectedSpace.2 inferInstance)
  have _ : ConnectedSpace X₁ := isConnected_iff_connectedSpace.1
    ((show (skeleton (@univ Z) 1 : Set Z) = X₁ by dsimp only [X₁, skeleton]; norm_num) ▸ hconnSkel)
  have hdimX₁ : ∀ ⦃n : ℕ⦄, 2 ≤ n → IsEmpty (cell X₁ n) := fun n hn ↦ by
    rw [CWComplex.Subcomplex.cell_def]
    exact ⟨fun ⟨_, h⟩ ↦ by
      rw [skeletonLT_I] at h
      exact not_lt_of_ge (by exact_mod_cast hn : (2 : ℕ∞) ≤ n) h⟩
  obtain ⟨S, hfinS, ⟨h₁⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_finite_oneComplex X₁ hdimX₁
  let ι := cell (@univ Z) 2
  have hfinι : _root_.Finite ι := RelCWComplex.FiniteType.finite_cell 2
  let W := WedgeSum fun _ : S ↦ (1 : Circle)
  have h_att (j : ι) := exists_homotopyEquiv_twoCellAttachment_attaching
    (cellAttachingMap (C := @univ Z) (n := 2) j ≫ TopCat.ofHom h₁.toFun)
  choose r hr using h_att
  let γ : ι → Path (WedgeSum.base fun _ : S ↦ (1 : Circle))
      (WedgeSum.base fun _ : S ↦ (1 : Circle)) :=
    fun i ↦ PresentationComplex.attachingLoop (r i)
  have hr' : ∀ j : ι,
      (h₁.toFun.comp (cellAttachingMap (C := @univ Z) (n := 2) j).hom).Homotopic
        (TwoCellAttachment.attachingMap γ j).hom := fun j ↦ by
    have heq : TwoCellAttachment.attachingMap (fun _ : PUnit.{1} ↦ γ j) PUnit.unit =
        TwoCellAttachment.attachingMap γ j :=
      (twoCellAttachment_attachingMap_eq _ PUnit.unit).trans
        (twoCellAttachment_attachingMap_eq γ j).symm
    rw [← heq]; exact hr j
  have hskel3 : (skeletonLT (@univ Z) (3 : ℕ∞) : Set Z) = @univ Z :=
    skeletonLT_eq_complex_of_isEmpty_cell (@univ Z) 3 fun m hm ↦ hdimZ hm
  let hZ3 : Z ≃ₜ skeletonObj (@univ Z) 3 :=
    (Homeomorph.Set.univ Z).symm.trans (Homeomorph.setCongr hskel3.symm)
  let _ := sigmaDiskRelCWComplex (fun _ : ι ↦ 2)
  let C_disk := univ.sigma fun _ : ι ↦ (univ : Set (TopCat.disk.{0} 2))
  let i₀ := relCWBaseInclusion C_disk
  let aZ : ∀ i : ι, TopCat.diskBoundary.{0} 2 ⟶ skeletonObj (@univ Z) 2 :=
    cellAttachingMap (C := @univ Z) (n := 2)
  let ab := TopCat.ofHom (sigmaDiskAttachingMap fun i : ι ↦ (aZ i).hom)
  let aY := TopCat.ofHom
    (sigmaDiskAttachingMap fun i : ι ↦ (TwoCellAttachment.attachingMap γ i).hom)
  let f : skeletonObj (@univ Z) 2 ⟶ TopCat.of W := TopCat.ofHom h₁.toFun
  have hi : IsEmbedding i₀ := isEmbedding_relCWBaseInclusion C_disk
  have hA : HasHomotopyExtensionProperty (range i₀) :=
    hasHomotopyExtensionProperty_range_relCWBaseInclusion C_disk
  let hP := IsPushout.of_hasPushout i₀ ab
  let hP' := IsPushout.of_hasPushout i₀ (ab ≫ f)
  have hw : i₀ ≫ pushout.inl i₀ (ab ≫ f) = ab ≫ f ≫ pushout.inr i₀ (ab ≫ f) := by
    rw [← Category.assoc]; exact pushout.condition
  let F : pushout i₀ ab ⟶ pushout i₀ (ab ≫ f) :=
    hP.desc (pushout.inl i₀ (ab ≫ f)) (f ≫ pushout.inr i₀ (ab ≫ f)) hw
  obtain ⟨G, -, hFG, hGF⟩ := hP.exists_homotopic_id_of_homotopic_id hP' hi hA
    (g := TopCat.ofHom h₁.invFun) rfl h₁.left_inv h₁.right_inv (hP.inl_desc _ _ hw)
    (hP.inr_desc _ _ hw)
  have hK : (ab ≫ f).hom.Homotopic aY.hom := by
    rw [TopCat.hom_comp, TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom,
      ← ContinuousMap.sigmaDiskAttachingMap_comp]
    exact homotopic_sigmaDiskAttachingMap hr'
  obtain ⟨φ, ψ, -, -, hφψ, hψφ⟩ := hP'.exists_homotopicRel_id_of_homotopy
    (IsPushout.of_hasPushout i₀ aY) hi hA hK.some
  let isoZ_push : skeletonObj (@univ Z) 3 ≅ pushout i₀ ab :=
    (isPushout_skeletonObj (@univ Z) 2).isoPushout ≪≫ (sigmaDiskAdjunctionIsoPushout aZ).symm
  let isoY_push : pushout i₀ aY ≅ TopCat.of (TwoCellAttachment γ) :=
    sigmaDiskAdjunctionIsoPushout (TwoCellAttachment.attachingMap γ) ≪≫
      TwoCellAttachment.isoCellAttachment γ
  exact ⟨S, hfinS, ι, hfinι, r, ⟨(hZ3.trans (TopCat.homeoOfIso isoZ_push)).toHomotopyEquiv.trans
    ((⟨F.hom, G.hom, hFG, hGF⟩ : (pushout i₀ ab : TopCat.{0}) ≃ₕ _).trans
      ((⟨φ.hom, ψ.hom, hφψ.homotopic, hψφ.homotopic⟩ : (pushout i₀ (ab ≫ f) : TopCat.{0}) ≃ₕ
        (pushout i₀ aY : TopCat.{0})).trans (TopCat.homeoOfIso isoY_push).toHomotopyEquiv))⟩⟩

end TwoComplexAttachment

/-! ### 3. Presentation-Complex Reduction for Twisted H₂-Nonvanishing -/

section PresentationReduction

private def twoCellAttachmentFundamentalGroupHom {S ι : Type} (r : ι → FreeGroup S) :
    PresentedGroup (Set.range r) →*
      FundamentalGroup (TwoCellAttachment fun i ↦ PresentationComplex.attachingLoop (r i))
        (TwoCellAttachment.incl (fun i ↦ PresentationComplex.attachingLoop (r i))
          (WedgeSum.base _)) :=
  PresentedGroup.toGroup
    (f := fun s ↦ FundamentalGroup.map (TwoCellAttachment.incl _) _
      ((WedgeSum.circleFundamentalGroupMulEquiv S).symm (FreeGroup.of s)))
    fun w ⟨i, hi⟩ ↦ by
      subst hi; let γ := fun j : ι ↦ PresentationComplex.attachingLoop (r j)
      have h : FreeGroup.lift (fun s ↦ FundamentalGroup.map (TwoCellAttachment.incl γ) _
          ((WedgeSum.circleFundamentalGroupMulEquiv S).symm (FreeGroup.of s))) =
          (FundamentalGroup.map (TwoCellAttachment.incl γ) _).comp
            (WedgeSum.circleFundamentalGroupMulEquiv S).symm.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun _ ↦ by simp
      rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (MulEquiv.symm_apply_eq _).2
        (PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop (r i)).symm]
      exact TwoCellAttachment.map_incl_fromPath (γ := γ) i

private lemma twoCellAttachmentFundamentalGroupHom_mk {S ι : Type} (r : ι → FreeGroup S)
    (w : FreeGroup S) :
    twoCellAttachmentFundamentalGroupHom r (PresentedGroup.mk (Set.range r) w) =
      FundamentalGroup.map (TwoCellAttachment.incl _) _
        ((WedgeSum.circleFundamentalGroupMulEquiv S).symm w) := by
  induction w using FreeGroup.induction_on with
  | one => simp | of s => exact PresentedGroup.toGroup.of _
  | inv_of s h => simp only [map_inv, h] | mul w₁ w₂ h₁ h₂ => simp only [map_mul, h₁, h₂]

private def twoCellAttachmentFundamentalGroupMulEquiv {S ι : Type} (r : ι → FreeGroup S) :
    FundamentalGroup (TwoCellAttachment fun i ↦ PresentationComplex.attachingLoop (r i))
        (TwoCellAttachment.incl (fun i ↦ PresentationComplex.attachingLoop (r i))
          (WedgeSum.base _)) ≃*
      PresentedGroup (Set.range r) := by
  let γ := fun i : ι ↦ PresentationComplex.attachingLoop (r i)
  let R := Set.range r; let G := PresentedGroup R
  have hinj : Function.Injective (twoCellAttachmentFundamentalGroupHom r) := by
    let ψ : G →* FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G) :=
      (classifyingSpaceFundamentalGroupMulEquiv G).symm.toMonoidHom
    let δ (s : S) : Path (classifyingSpaceBasepoint G) (classifyingSpaceBasepoint G) :=
      Quotient.out (FundamentalGroup.toPath (ψ (PresentedGroup.mk R (FreeGroup.of s))))
    have hδ (s : S) : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ s)) =
        ψ (PresentedGroup.mk R (FreeGroup.of s)) := FundamentalGroup.fromPath_mk_out _
    let f₀ := WedgeSum.lift (fun s ↦ (δ s).toCircle) (classifyingSpaceBasepoint G)
      fun s ↦ (δ s).toCircle_one
    have hf₀ : f₀ (WedgeSum.base _) = classifyingSpaceBasepoint G := WedgeSum.lift_base _ _ _
    have key (w : FreeGroup S) : FundamentalGroup.mapOfEq f₀ hf₀
        ((WedgeSum.circleFundamentalGroupMulEquiv S).symm w) = ψ (PresentedGroup.mk R w) := by
      refine DFunLike.congr_fun (FreeGroup.ext_hom ((FundamentalGroup.mapOfEq f₀ hf₀).comp
        (WedgeSum.circleFundamentalGroupMulEquiv S).symm.toMonoidHom)
        (ψ.comp (PresentedGroup.mk R)) fun s ↦ ?_) w
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        (MulEquiv.symm_apply_eq _).2 (WedgeSum.circleFundamentalGroupMulEquiv_expLoop s).symm,
        FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_congr (f₂ := (δ s).toCircle)
          (ContinuousMap.ext fun _ ↦ WedgeSum.lift_incl _ _ _ s _) _ (δ s).toCircle_one,
        Circle.mapOfEq_toCircle_expLoop, hδ]
    obtain ⟨f, hf⟩ := (TwoCellAttachment.exists_comp_incl_eq_iff (γ := γ) f₀).2 fun i ↦
      (FundamentalGroup.mapOfEq_fromPath_eq_one_iff f₀ hf₀ _).1 <| by
        rw [← (MulEquiv.symm_apply_eq _).2
            (PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop (r i)).symm,
          key, PresentedGroup.one_of_mem (⟨i, rfl⟩ : r i ∈ R), map_one]
    have hfb : f (TwoCellAttachment.incl γ (WedgeSum.base _)) = classifyingSpaceBasepoint G := by
      rw [← ContinuousMap.comp_apply, hf, hf₀]
    have hcomp : (FundamentalGroup.mapOfEq f hfb).comp (twoCellAttachmentFundamentalGroupHom r) =
        ψ := MonoidHom.ext fun g ↦ by
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R g
      rw [MonoidHom.comp_apply, twoCellAttachmentFundamentalGroupHom_mk,
        ← FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_comp,
        FundamentalGroup.mapOfEq_congr hf _ hf₀, key]
    refine Function.Injective.of_comp (f := FundamentalGroup.mapOfEq f hfb) ?_
    rw [← MonoidHom.coe_comp, hcomp]
    exact (classifyingSpaceFundamentalGroupMulEquiv G).symm.injective
  have hsurj : Function.Surjective (twoCellAttachmentFundamentalGroupHom r) := fun g ↦ by
    obtain ⟨h, rfl⟩ := TwoCellAttachment.surjective_map_incl g
    exact ⟨PresentedGroup.mk R (WedgeSum.circleFundamentalGroupMulEquiv S h), by
      rw [twoCellAttachmentFundamentalGroupHom_mk, MulEquiv.symm_apply_apply]⟩
  exact (MulEquiv.ofBijective (twoCellAttachmentFundamentalGroupHom r) ⟨hinj, hsurj⟩).symm

private lemma finrank_twistedHomology_twoComplex_univ
    (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
    [RelCWComplex.Finite (@univ X)] [PathConnectedSpace X] (x₀ : X)
    (hdim : ∀ n, 3 ≤ n → IsEmpty (cell (univ : Set X) n))
    (L : LocalCoefficientSystem.{0, 0, 0} ℂ (TopCat.of X))
    (hrank : Module.finrank ℂ (L.obj (FundamentalGroupoid.mk x₀)) = 1) :
    (Module.finrank ℂ (L.twistedHomology 0 : ModuleCat ℂ) : ℤ) -
        Module.finrank ℂ (L.twistedHomology 1 : ModuleCat ℂ) +
        Module.finrank ℂ (L.twistedHomology 2 : ModuleCat ℂ) = cwEulerChar (univ : Set X) := by
  let hU : (univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  let eU : TopCat.of (univ : Set X) ≅ TopCat.of X := TopCat.isoOfHomeo hU
  let L_U := (LocalCoefficientSystem.pullback eU.hom.hom).obj L
  let x₀' : (univ : Set X) := ⟨x₀, mem_univ x₀⟩
  have _ : PathConnectedSpace (univ : Set X) := hU.symm.pathConnectedSpace
  have hrankU : Module.finrank ℂ (L_U.obj (FundamentalGroupoid.mk x₀')) = 1 := hrank
  have _ : Module.Finite ℂ (L_U.obj (FundamentalGroupoid.mk x₀')) :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ _)
  have hfinrank_eq (k : ℕ) : Module.finrank ℂ (L_U.twistedHomology k : ModuleCat ℂ) =
      Module.finrank ℂ (L.twistedHomology k : ModuleCat ℂ) := by
    have _ : IsIso (LocalCoefficientSystem.twistedHomologyMap eU.hom L k) :=
      hU.toHomotopyEquiv.isIso_twistedHomologyMap L k
    exact (asIso (LocalCoefficientSystem.twistedHomologyMap eU.hom L k)).toLinearEquiv.finrank_eq
  have hEP := finrank_twistedHomology_twoComplex (univ : Set X) L_U x₀' hdim
  rwa [hrankU, hfinrank_eq 0, hfinrank_eq 1, hfinrank_eq 2, Nat.cast_one, one_mul] at hEP

private lemma finite_twistedHomology_two_univ
    (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
    [RelCWComplex.Finite (@univ X)] [PathConnectedSpace X] (x₀ : X)
    (L : LocalCoefficientSystem.{0, 0, 0} ℂ (TopCat.of X))
    (hrank : Module.finrank ℂ (L.obj (FundamentalGroupoid.mk x₀)) = 1) :
    Module.Finite ℂ (L.twistedHomology 2 : ModuleCat ℂ) := by
  let hU : (univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  let eU : TopCat.of (univ : Set X) ≅ TopCat.of X := TopCat.isoOfHomeo hU
  let L_U := (LocalCoefficientSystem.pullback eU.hom.hom).obj L
  let x₀' : (univ : Set X) := ⟨x₀, mem_univ x₀⟩
  have _ : PathConnectedSpace (univ : Set X) := hU.symm.pathConnectedSpace
  have _ : Module.Finite ℂ (L_U.obj (FundamentalGroupoid.mk x₀')) :=
    Module.finite_of_finrank_pos (hrank ▸ one_pos : 0 < Module.finrank ℂ _)
  have _ := RelCWComplex.FiniteType.finite_cell (C := (univ : Set X)) (D := ∅) 2
  have _ : Module.Finite ℂ ((twistedCellularChainComplex (univ : Set X) L_U).sc 2).X₂ := by
    rw [HomologicalComplex.shortComplexFunctor_obj_X₂, twistedCellularChainComplex_X]
    exact finite_twistedCellularChainGroup (univ : Set X) L_U x₀' 2
  have _ : Module.Finite ℂ ((twistedCellularChainComplex (univ : Set X) L_U).homology 2) :=
    ((twistedCellularChainComplex (univ : Set X) L_U).sc 2).finite_homology
  exact Module.Finite.equiv (twistedCellularSingularHomologyIsoUniv L 2).toLinearEquiv

private lemma cwEulerChar_twoCellAttachment {S ι : Type} (r : ι → FreeGroup S) :
    let γ := fun i ↦ PresentationComplex.attachingLoop (r i)
    let _ := TwoCellAttachment.cwComplex γ fun _ ↦ WedgeSum.isEmpty_cell_circleCWComplex
    cwEulerChar (univ : Set (TwoCellAttachment γ)) = 1 - (Nat.card S : ℤ) + (Nat.card ι : ℤ) := by
  intro γ _
  have h2 : ∀ n, 3 ≤ n → IsEmpty (cell (univ : Set (TwoCellAttachment γ)) n) := fun n hn ↦ by
    have _ := WedgeSum.isEmpty_cell_circleCWComplex (S := S) (by omega : 2 ≤ n)
    exact (TwoCellAttachment.cwComplexCellEquiv γ _ (by omega)).isEmpty
  rw [cwEulerChar_eq_sum_range (univ : Set (TwoCellAttachment γ)) (N := 3) h2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    (Nat.card_congr (TwoCellAttachment.cwComplexCellEquiv γ _ (by decide : 0 ≠ 2))).trans
      Nat.card_unique,
    (Nat.card_congr (TwoCellAttachment.cwComplexCellEquiv γ _ (by decide : 1 ≠ 2))).trans
      (Nat.card_congr WedgeSum.circleCellOneEquiv),
    Nat.card_congr (TwoCellAttachment.cwComplexCellTwoEquiv γ _)]; ring

private lemma isZero_twistedHomology_two_of_homotopyEquiv
    {Z Y : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
    [TopologicalSpace Y] [PathConnectedSpace Y]
    (eZ : Z ≃ₕ Y) (z₀ : Z) (y₀ : Y) (ρ : FundamentalGroup Z z₀ →* ℂˣ) :
    let q : FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk (eZ.toFun z₀) :=
      LocalCoefficientSystem.pathFromBase (X := TopCat.of Y) y₀
        (FundamentalGroupoid.mk (eZ.toFun z₀))
    let p : Path (eZ.toFun z₀) y₀ := Quotient.out (inv q)
    let eZY : FundamentalGroup Z z₀ ≃* FundamentalGroup Y y₀ :=
      (MulEquiv.ofBijective (FundamentalGroup.map eZ.toFun z₀)
        (eZ.fundamentalGroup_map_bijective z₀)).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p)
    let LY := LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y) y₀
      (Representation.ofLinearCharacter (ρ.comp eZY.symm.toMonoidHom))
    let LZ := LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
      (Representation.ofLinearCharacter ρ)
    ¬ IsZero (LY.twistedHomology 2) → ¬ IsZero (LZ.twistedHomology 2) := by
  intro q p eZY LY LZ hnzY hzeroZ
  let M := (LocalCoefficientSystem.pullback (X := TopCat.of Z) (Y := TopCat.of Y) eZ.toFun).obj LY
  let fIso : ModuleCat.of ℂ ℂ ≅ M.obj (FundamentalGroupoid.mk z₀) := Iso.refl (ModuleCat.of ℂ ℂ)
  have hp_inv : Path.Homotopic.Quotient.mk p = inv q := Quotient.out_eq _
  have hmono (g : FundamentalGroup Z z₀) (c : ℂ) :
      fIso.inv.hom ((M.monodromyRepresentation z₀ g) (fIso.hom.hom c)) =
        Representation.ofLinearCharacter ρ g c := by
    rw [LocalCoefficientSystem.monodromyRepresentation_apply]
    erw [LocalCoefficientSystem.pullback_obj_map]; dsimp only [LY]
    change (ConcreteCategory.hom ((LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y) y₀
      (Representation.ofLinearCharacter (ρ.comp eZY.symm.toMonoidHom))).map
        (FundamentalGroup.map eZ.toFun z₀ g).asHom)) c = _
    rw [LocalCoefficientSystem.ofRepresentation_map_apply]
    have hloop : FundamentalGroup.fromArrow
        (q ≫ (FundamentalGroup.map eZ.toFun z₀ g).asHom ≫ inv q) = eZY g := by
      dsimp only [eZY]
      rw [MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
      ext1
      change q ≫ (FundamentalGroup.map eZ.toFun z₀ g).asHom ≫ inv q =
        (Path.Homotopic.Quotient.mk p).symm ≫
          (FundamentalGroup.map eZ.toFun z₀ g).asHom ≫ Path.Homotopic.Quotient.mk p
      rw [show (Path.Homotopic.Quotient.mk p).symm = q by
        change Groupoid.inv (Path.Homotopic.Quotient.mk p :
          FundamentalGroupoid.mk (eZ.toFun z₀) ⟶ FundamentalGroupoid.mk y₀) = q
        rw [Groupoid.inv_eq_inv, hp_inv, IsIso.inv_inv], hp_inv]
    rw [hloop]; simp [Representation.ofLinearCharacter_apply]; rfl
  let isoRep : LZ ≅ LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
      (M.monodromyRepresentation z₀) :=
    NatIso.ofComponents (fun _ ↦ fIso) fun {u v} s ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun (c : ℂ) ↦ ?_)
      change fIso.hom.hom ((LZ.map s).hom c) =
        ((LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
          (M.monodromyRepresentation z₀)).map s).hom (fIso.hom.hom c)
      rw [LocalCoefficientSystem.ofRepresentation_map_apply,
        LocalCoefficientSystem.ofRepresentation_map_apply]
      apply (ModuleCat.mono_iff_injective fIso.inv).mp inferInstance
      let γs : FundamentalGroup Z z₀ := FundamentalGroup.fromArrow
        (LocalCoefficientSystem.pathFromBase (X := TopCat.of Z) z₀ u ≫ s ≫
          inv (LocalCoefficientSystem.pathFromBase (X := TopCat.of Z) z₀ v))
      exact (congrArg (fun m : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ ↦
          m.hom (Representation.ofLinearCharacter ρ γs c))
        fIso.hom_inv_id).trans (hmono γs c).symm
  have _ : IsIso (LocalCoefficientSystem.twistedHomologyMap (TopCat.ofHom eZ.toFun) LY 2) :=
    eZ.isIso_twistedHomologyMap LY 2
  exact hnzY (hzeroZ.of_iso (asIso (LocalCoefficientSystem.twistedHomologyCoefficientMap
    (isoRep ≪≫ LocalCoefficientSystem.ofRepresentationMonodromyIso (X := TopCat.of Z) z₀ M).hom
    2) ≪≫
    asIso (LocalCoefficientSystem.twistedHomologyMap (TopCat.ofHom eZ.toFun) LY 2)).symm)

/-- **Presentation-complex reduction for twisted $H_2$-nonvanishing**:
For every finite path-connected Hausdorff $2$-dimensional CW complex `Z` with basepoint `z₀`,
there exist a finite generating type `S`, a finite relator set `R : Set (FreeGroup S)`, and a
fundamental-group isomorphism
`e : FundamentalGroup Z z₀ ≃* FundamentalGroup (TauCeti.PresentationComplex R)
  (TauCeti.PresentationComplex.basepoint R)`
such that for every complex character `ρ : FundamentalGroup Z z₀ →* ℂˣ`, nonvanishing of
$H_2(\mathrm{PresentationComplex}\ R; \mathbb{C}_{\rho \circ e^{-1}})$ implies nonvanishing of
$H_2(Z; \mathbb{C}_\rho)$. -/
theorem exists_finite_presentationComplex_twistedH2_reduction
    (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (@univ Z)]
    [RelCWComplex.Finite (@univ Z)] [PathConnectedSpace Z] (z₀ : Z)
    (hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) :
    ∃ (S : Type) (_ : Finite S) (R : Set (FreeGroup S)) (_ : R.Finite)
      (e : FundamentalGroup Z z₀ ≃*
        FundamentalGroup (TauCeti.PresentationComplex R)
          (TauCeti.PresentationComplex.basepoint R)),
      ∀ ρ : FundamentalGroup Z z₀ →* ℂˣ,
        ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation
            (X := TopCat.of (TauCeti.PresentationComplex R))
            (TauCeti.PresentationComplex.basepoint R)
            (Representation.ofLinearCharacter
              (ρ.comp e.symm.toMonoidHom))).twistedHomology 2) →
        ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation
            (X := TopCat.of Z) z₀
            (Representation.ofLinearCharacter ρ)).twistedHomology 2) := by
  obtain ⟨S, hfinS, ι, hfinι, r, ⟨eZ⟩⟩ :=
    exists_homotopyEquiv_twoCellAttachment_of_finite_twoComplex Z hdimZ
  let γ := fun i : ι ↦ PresentationComplex.attachingLoop (r i)
  let Y := TwoCellAttachment γ; let y₀ : Y := TwoCellAttachment.incl γ (WedgeSum.base _)
  let R : Set (FreeGroup S) := Set.range r; have hR : R.Finite := Set.finite_range r
  let Y₀ := PresentationComplex R; let y₀' : Y₀ := PresentationComplex.basepoint R
  let _ : T2Space Y := TwoCellAttachment.instT2Space γ
  let _ : CWComplex (univ : Set Y) :=
    TwoCellAttachment.cwComplex γ fun _ ↦ WedgeSum.isEmpty_cell_circleCWComplex
  have hdimY : ∀ n, 3 ≤ n → IsEmpty (cell (univ : Set Y) n) := fun n hn ↦ by
    have _ := WedgeSum.isEmpty_cell_circleCWComplex (S := S) (by omega : 2 ≤ n)
    exact (TwoCellAttachment.cwComplexCellEquiv γ _ (by omega)).isEmpty
  have _ : RelCWComplex.FiniteDimensional (univ : Set Y) := ⟨Filter.eventually_atTop.2 ⟨3, hdimY⟩⟩
  have _ : RelCWComplex.FiniteType (univ : Set Y) := ⟨fun n ↦ by
    rcases eq_or_ne n 2 with rfl | hn
    · exact Finite.of_equiv ι (TwoCellAttachment.cwComplexCellTwoEquiv γ _).symm
    · have _ : _root_.Finite (cell (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) n) :=
        RelCWComplex.FiniteType.finite_cell n
      exact Finite.of_equiv _ (TwoCellAttachment.cwComplexCellEquiv γ _ hn).symm⟩
  have _ : RelCWComplex.Finite (univ : Set Y) :=
    RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set Y)
  have _ : RelCWComplex.Finite (univ : Set Y₀) := finite_cwComplex_presentationComplex R hR
  let p : Path (eZ.toFun z₀) y₀ := Quotient.out (inv (LocalCoefficientSystem.pathFromBase
    (X := TopCat.of Y) y₀ (FundamentalGroupoid.mk (eZ.toFun z₀))))
  let eZY : FundamentalGroup Z z₀ ≃* FundamentalGroup Y y₀ :=
    (MulEquiv.ofBijective (FundamentalGroup.map eZ.toFun z₀)
      (eZ.fundamentalGroup_map_bijective z₀)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p)
  let eYY₀ : FundamentalGroup Y y₀ ≃* FundamentalGroup Y₀ y₀' :=
    (twoCellAttachmentFundamentalGroupMulEquiv r).trans
      (PresentationComplex.fundamentalGroupMulEquiv R).symm
  let e : FundamentalGroup Z z₀ ≃* FundamentalGroup Y₀ y₀' := eZY.trans eYY₀
  refine ⟨S, hfinS, R, hR, e, fun ρ hnz0 ↦ ?_⟩
  let ρ₀ : FundamentalGroup Y₀ y₀' →* ℂˣ := ρ.comp e.symm.toMonoidHom
  let ρY : FundamentalGroup Y y₀ →* ℂˣ := ρ.comp eZY.symm.toMonoidHom
  let LY₀ := LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y₀) y₀'
    (Representation.ofLinearCharacter ρ₀)
  let LY := LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y) y₀
    (Representation.ofLinearCharacter ρY)
  let A₀ : Rep.{0} ℂ (FundamentalGroup Y₀ y₀') := Rep.of (Representation.ofLinearCharacter ρ₀)
  have hrepY : A₀.ρ.comp eYY₀.toMonoidHom = Representation.ofLinearCharacter ρY := by
    rw [show ρY = ρ₀.comp eYY₀.toMonoidHom by ext g; simp [ρY, ρ₀, e]]
    exact Representation.ofLinearCharacter_comp ρ₀ eYY₀.toMonoidHom
  have hfr0 : Module.finrank ℂ (LY.twistedHomology 0 : ModuleCat ℂ) =
      Module.finrank ℂ (LY₀.twistedHomology 0 : ModuleCat ℂ) :=
    (eqToIso (congrArg (fun ρ' ↦ (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y)
          y₀ ρ').twistedHomology 0) hrepY.symm) ≪≫
        twistedHomologyZeroIsoGroupHomology y₀ eYY₀ A₀ ≪≫
        (twistedHomologyZeroIsoGroupHomology y₀'
          (MulEquiv.refl _) A₀).symm).toLinearEquiv.finrank_eq
  have hfr1 : Module.finrank ℂ (LY.twistedHomology 1 : ModuleCat ℂ) =
      Module.finrank ℂ (LY₀.twistedHomology 1 : ModuleCat ℂ) :=
    (eqToIso (congrArg (fun ρ' ↦ (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y)
          y₀ ρ').twistedHomology 1) hrepY.symm) ≪≫
        twistedHomologyOneIsoGroupHomology y₀ eYY₀ A₀ ≪≫
        (twistedHomologyOneIsoGroupHomology y₀'
          (MulEquiv.refl _) A₀).symm).toLinearEquiv.finrank_eq
  have hEP_Y := finrank_twistedHomology_twoComplex_univ Y y₀ hdimY LY (Module.finrank_self ℂ)
  have hEP_Y₀ := finrank_twistedHomology_twoComplex_univ Y₀ y₀'
    (fun n hn ↦ PresentationComplex.isEmpty_cell R hn) LY₀ (Module.finrank_self ℂ)
  have hchi_le : cwEulerChar (univ : Set Y₀) ≤ cwEulerChar (univ : Set Y) := by
    rw [cwEulerChar_presentationComplex R hR, cwEulerChar_twoCellAttachment r]
    have _ : _root_.Finite R := hR.to_subtype
    have hncard_le : R.ncard ≤ Nat.card ι := by
      rw [← Nat.card_coe_set_eq R]
      exact Nat.card_le_card_of_surjective (fun i ↦ ⟨r i, i, rfl⟩) fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩
    linarith
  have _ : Module.Finite ℂ (LY₀.twistedHomology 2 : ModuleCat ℂ) :=
    finite_twistedHomology_two_univ Y₀ y₀' LY₀ (Module.finrank_self ℂ)
  have hpos0 : 0 < Module.finrank ℂ (LY₀.twistedHomology 2 : ModuleCat ℂ) := by
    by_contra hle
    have _ : Subsingleton (LY₀.twistedHomology 2 : ModuleCat ℂ) :=
      Module.finrank_zero_iff (R := ℂ).1 (by omega)
    exact hnz0 (ModuleCat.isZero_of_subsingleton _)
  have hnzY : ¬ IsZero (LY.twistedHomology 2) := fun hzero ↦ by
    have hfr := ModuleCat.finrank_eq_zero_of_isZero hzero; omega
  exact isZero_twistedHomology_two_of_homotopyEquiv eZ z₀ y₀ ρ hnzY

end PresentationReduction

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for
`AlgebraicTopology.exists_homotopyEquiv_wedgeCircles_of_finite_oneComplex`: the $1$-sphere
`Sphere1` equipped with `TauCeti.sphereCWComplex` is nontrivial and homotopy equivalent to a finite
wedge of circles indexed by a nonempty finite type `S`. -/
theorem exists_nontrivial_sphereOne_homotopyEquiv_wedgeCircles :
    ∃ (S : Type) (_ : Finite S), Nonempty S ∧ Nontrivial Sphere1 ∧
      let _ := sphereCWComplex (n := 1) (ι := Fin 2) (Fintype.card_fin 2)
      Nonempty (↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₕ
        WedgeSum fun _ : S ↦ (1 : Circle)) := by
  let _ := sphereCWComplex (n := 1) (ι := Fin 2) (Fintype.card_fin 2)
  let _ : RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    finite_sphereCWComplex (Fintype.card_fin 2)
  have _ : ConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨S, hfinS, ⟨hS⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_finite_oneComplex
    (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    fun _ hn ↦ isEmpty_cell_sphereCWComplex (Fintype.card_fin 2) hn
  have _ : Nontrivial Circle := ⟨⟨1, -1, mt (congrArg Subtype.val) (by norm_num)⟩⟩
  have hntS1 : Nontrivial Sphere1 := EuclideanSpace.sphereHomeomorphCircle.symm.injective.nontrivial
  have hneS : Nonempty S := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have _ : Subsingleton (WedgeSum fun _ : S ↦ (1 : Circle)) := ⟨fun a b ↦ by
      have hb (w : WedgeSum fun _ : S ↦ (1 : Circle)) : w = WedgeSum.base _ := by
        induction w using WedgeSum.ind with | base => rfl | incl s _ => exact (hempty.false s).elim
      exact (hb a).trans (hb b).symm⟩
    have _ : Subsingleton (FundamentalGroup Sphere1 Sphere1.east) :=
      (MulEquiv.ofBijective (FundamentalGroup.map hS.toFun Sphere1.east)
        (hS.fundamentalGroup_map_bijective Sphere1.east)).toEquiv.subsingleton
    let eC := EuclideanSpace.sphereHomeomorphCircle
    have _ := Circle.nontrivial_fundamentalGroup (eC Sphere1.east)
    have _ : Nontrivial (FundamentalGroup Sphere1 Sphere1.east) :=
      (FundamentalGroup.homeomorphMulEquiv eC Sphere1.east).symm.injective.nontrivial
    exact false_of_nontrivial_of_subsingleton (FundamentalGroup Sphere1 Sphere1.east)
  exact ⟨S, hfinS, hneS, hntS1, ⟨hS⟩⟩

/-- Concrete `[Nontrivial]` witness for
`AlgebraicTopology.exists_finite_presentationComplex_twistedH2_reduction`: the $1$-vertex
$2$-complex `Z := PresentationComplex ({1} : Set (FreeGroup Empty))` (the CW model of $S^2$ with
one $0$-cell, no $1$-cells, and one $2$-cell) is nontrivial and satisfies twisted $H_2$-nonvanishing
over $\mathbb{C}$ for every character $\rho : \pi_1(Z, z_0) \to \mathbb{C}^\times$. -/
theorem exists_nontrivial_twoComplex_twistedH2_nonvanishing_witness :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (@univ Z))
      (_ : RelCWComplex.Finite (@univ Z)) (_ : PathConnectedSpace Z) (z₀ : Z),
      Nontrivial Z ∧ (∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (@univ Z) n)) ∧
      ∃ (S : Type) (_ : Finite S) (R : Set (FreeGroup S)) (_ : R.Finite)
        (e : FundamentalGroup Z z₀ ≃*
          FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R)),
        R.Nonempty ∧ ∀ ρ : FundamentalGroup Z z₀ →* ℂˣ,
          ¬ IsZero ((LocalCoefficientSystem.ofRepresentation
              (X := TopCat.of (PresentationComplex R))
              (PresentationComplex.basepoint R)
              (Representation.ofLinearCharacter
                (ρ.comp e.symm.toMonoidHom))).twistedHomology 2) ∧
          ¬ IsZero ((LocalCoefficientSystem.ofRepresentation
              (X := TopCat.of Z) z₀
              (Representation.ofLinearCharacter ρ)).twistedHomology 2) := by
  let R₀ : Set (FreeGroup Empty) := {1}; have hR₀ : R₀.Finite := Set.finite_singleton 1
  let Z := PresentationComplex R₀; let z₀ : Z := PresentationComplex.basepoint R₀
  have _ : RelCWComplex.Finite (univ : Set Z) := finite_cwComplex_presentationComplex R₀ hR₀
  have hntZ : Nontrivial Z := ⟨⟨z₀, TwoCellAttachment.cell _ ⟨1, Set.mem_singleton 1⟩
      unitInterval.squareCentre,
    TwoCellAttachment.incl_ne_cell unitInterval.squareCentre_mem_Ioo_prod_Ioo (WedgeSum.base _)⟩⟩
  have hdimZ : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Z) n) :=
    fun _ hn ↦ PresentationComplex.isEmpty_cell R₀ hn
  have hsubFG : Subsingleton (FreeGroup Empty) := ⟨fun a b ↦ by
    have h1 (w : FreeGroup Empty) : w = 1 := by
      induction w using FreeGroup.induction_on with
      | one => rfl
      | of x | inv_of x _ => exact Empty.elim x
      | mul _ _ ha hb => rw [ha, hb, mul_one]
    exact (h1 a).trans (h1 b).symm⟩
  have hsubPi1 : Subsingleton (FundamentalGroup Z z₀) :=
    let _ : Subsingleton (PresentedGroup R₀) := ⟨fun a b ↦ by
      obtain ⟨wa, rfl⟩ := PresentedGroup.mk_surjective R₀ a
      obtain ⟨wb, rfl⟩ := PresentedGroup.mk_surjective R₀ b; rw [hsubFG.elim wa wb]⟩
    (PresentationComplex.fundamentalGroupMulEquiv R₀).toEquiv.subsingleton
  have hnz : ∀ ρ : FundamentalGroup Z z₀ →* ℂˣ,
      ¬ IsZero ((LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
        (Representation.ofLinearCharacter ρ)).twistedHomology 2) := fun ρ hzero ↦ by
    let L := LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
      (Representation.ofLinearCharacter ρ)
    let A : Rep.{0} ℂ (FundamentalGroup Z z₀) := Rep.of (Representation.ofLinearCharacter ρ)
    have _ : A.IsTrivial := ⟨fun g ↦ by rw [hsubPi1.elim g 1, map_one]; rfl⟩
    have hfr0 : Module.finrank ℂ (L.twistedHomology 0 : ModuleCat ℂ) = 1 :=
      (twistedHomologyZeroIsoGroupHomology z₀ (MulEquiv.refl _) A ≪≫
        groupHomology.H0IsoOfIsTrivial A).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
    have _ : IsEmpty (cell (univ : Set Z) 1) := (PresentationComplex.cellOneEquiv R₀).isEmpty
    let eU : TopCat.of (univ : Set Z) ≅ TopCat.of Z := TopCat.isoOfHomeo (Homeomorph.Set.univ Z)
    have _ : IsIso (LocalCoefficientSystem.twistedHomologyMap eU.hom L 1) :=
      (Homeomorph.Set.univ Z).toHomotopyEquiv.isIso_twistedHomologyMap L 1
    have hfr1 : Module.finrank ℂ (L.twistedHomology 1 : ModuleCat ℂ) = 0 :=
      ModuleCat.finrank_eq_zero_of_isZero ((isZero_twistedHomology_of_isEmpty_cell (univ : Set Z)
        ((LocalCoefficientSystem.pullback eU.hom.hom).obj L) 1).of_iso
        (asIso (LocalCoefficientSystem.twistedHomologyMap eU.hom L 1)).symm)
    have hEP := finrank_twistedHomology_twoComplex_univ Z z₀ (fun n hn ↦ hdimZ hn) L
      (Module.finrank_self ℂ)
    rw [hfr0, hfr1, ModuleCat.finrank_eq_zero_of_isZero hzero,
      cwEulerChar_presentationComplex R₀ hR₀, Nat.card_eq_fintype_card, Fintype.card_empty,
      Set.ncard_singleton] at hEP; norm_num at hEP
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, z₀,
    hntZ, hdimZ, Empty, inferInstance, R₀, hR₀, MulEquiv.refl _, ⟨1, rfl⟩,
    fun ρ ↦ ⟨hnz ρ, hnz ρ⟩⟩

end Witnesses

end AlgebraicTopology
